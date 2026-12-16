-- Prove2me | Definitions.hex_e4.hex_e9.Def_OAIQ841OZ004
-- name    : OAIQ841OZ004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T10:58:39.530006+00:00
-- url     : https://prove2.me/theorems/e4e9176d-0bb6-51ef-9b7c-a810d78b82c1
-- title:
--   Definitions bundle OAIQ841OZ004 of the split of OpenAI, Algebraic independence of odd zeta values
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1604 declarations of OpenAI's Lean: 1288 definitions, 47 inductive types or structures, 19 instances and 250 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Curves.Covering.fiberMap`, `OAI.NumberTheory.Transcendence.Curves.Covering.fiberOver`, `OAI.NumberTheory.Transcendence.Curves.Covering.total`, `OAI.NumberTheory.Transcendence.Curves.CurveComponents`, `OAI.NumberTheory.Transcendence.Curves.CurveCoord`, `OAI.NumberTheory.Transcendence.Curves.FinEt.asCover`, `OAI.NumberTheory.Transcendence.Curves.FinEt.coverMap`, `OAI.NumberTheory.Transcendence.Curves.FinEt.of`, `OAI.NumberTheory.Transcendence.Curves.FinEt.ofCover`, `OAI.NumberTheory.Transcendence.Curves.FinEt.tensor`, `OAI.NumberTheory.Transcendence.Curves.FinEt.trivial`, `OAI.NumberTheory.Transcendence.Curves.IsWordMatrix`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Extends`, `OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim`, `OAI.NumberTheory.Transcendence.Curves.Kernel.rebase`, `OAI.NumberTheory.Transcendence.Curves.Kernel.words`, `OAI.NumberTheory.Transcendence.Curves.Line.punctured`, `OAI.NumberTheory.Transcendence.Curves.OneForm.ofFun`, `OAI.NumberTheory.Transcendence.Curves.OneForm.pull`, `OAI.NumberTheory.Transcendence.Curves.PathBasis.ofFundamentalGroup`, `OAI.NumberTheory.Transcendence.Curves.PathBasis.toLoop`, `OAI.NumberTheory.Transcendence.Curves.PerfectCover`, `OAI.NumberTheory.Transcendence.Curves.PerfectProof.pull`, `OAI.NumberTheory.Transcendence.Curves.PerfectProof.pullEquiv`, `OAI.NumberTheory.Transcendence.Curves.Projection.Pair`, `OAI.NumberTheory.Transcendence.Curves.Projection.s`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.rankOf`, `OAI.NumberTheory.Transcendence.Curves.Series.HasCoeffDerivAt`, `OAI.NumberTheory.Transcendence.Curves.Series.IsLogGauge`, `OAI.NumberTheory.Transcendence.Curves.Series.antipode`, `OAI.NumberTheory.Transcendence.Curves.Series.cut`, `OAI.NumberTheory.Transcendence.Curves.Series.exp`, `OAI.NumberTheory.Transcendence.Curves.Series.expPoly`, `OAI.NumberTheory.Transcendence.Curves.Series.letters`, `OAI.NumberTheory.Transcendence.Curves.Series.pos`, `OAI.NumberTheory.Transcendence.Curves.Series.relabel`, `OAI.NumberTheory.Transcendence.Curves.Series.univariate`, `OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor`, `OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.ofLog`, `OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.ordinary` and 1295 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_AffineSol`, `Transcendence_Arith_Galois`, `Transcendence_Curves_ComparisonSpec`, `Transcendence_Curves_Cover_Defs`, `Transcendence_Curves_Cover_Tame`, `Transcendence_Curves_Integrals_Basic`, `Transcendence_Curves_Integrals_Comparison`, `Transcendence_Curves_Integrals_Holonomy`, `Transcendence_Curves_Integrals_OneForm`, `Transcendence_Curves_Integrals_PathDeriv`, `Transcendence_Curves_Integrals_PathMatrix`, `Transcendence_Curves_Integrals_Piecewise`, `Transcendence_Curves_Integrals_PoleGauge`, `Transcendence_Curves_Integrals_WordDeriv`, `Transcendence_Curves_Integrals_Words`, `Transcendence_Curves_Localization_CarrierSpec`, `Transcendence_Curves_Localization_Defs`, `Transcendence_Curves_Patching`, `Transcendence_Curves_Paths_Covering`, `Transcendence_Curves_Paths_GalExists`, `Transcendence_Curves_Paths_GalRel`, `Transcendence_Curves_Paths_PathBasis`, `Transcendence_Curves_Paths_Riemann`, `Transcendence_Curves_Paths_TWordsBasis`, `Transcendence_Curves_Paths_TWordsCore`, `Transcendence_Curves_Paths_TWordsExp`, `Transcendence_Curves_Paths_TWordsTopology`, `Transcendence_Curves_Perfect`, `Transcendence_Curves_RCost_Height`, `Transcendence_Curves_Scheme_ComponentSpec`, `Transcendence_Curves_ShrinkSpec`, `Transcendence_Curves_SolMaps`, `Transcendence_Deep_Gauss_Laurent`, `Transcendence_Drive_Algebra`, `Transcendence_Drive_Closure`, `Transcendence_Drive_Defs`, `Transcendence_Drive_Deploy`, `Transcendence_Drive_Engine`, `Transcendence_Drive_Erase`, `Transcendence_Drive_Fixed`, `Transcendence_Drive_Operations`, `Transcendence_Drive_RSys`, `Transcendence_Drive_Step`, `Transcendence_Exponential_Transport_LoopDress`, `Transcendence_Groups_RSys_Block`, `Transcendence_Groups_RSys_Reindex`, `Transcendence_MatrixApprox_Basic`, `Transcendence_MixedTate_Actor_Series`, `Transcendence_MixedTate_Actor_Transfer`, `Transcendence_MixedTate_Hoffman_Action`, `Transcendence_MixedTate_Hoffman_Actor`, `Transcendence_MixedTate_Hoffman_Confluence`, `Transcendence_MixedTate_Hoffman_Defs`, `Transcendence_MixedTate_Hoffman_Independence`, `Transcendence_MixedTate_Hoffman_KZ`, `Transcendence_MixedTate_Hoffman_Lead`, `Transcendence_MixedTate_Hoffman_Orbit`, `Transcendence_MixedTate_Hoffman_Spanning`, `Transcendence_MixedTate_Kalman`, `Transcendence_MixedTate_Kalman_Game`, `Transcendence_MixedTate_LoopD_Drive`, `Transcendence_MixedTate_LoopD_Engine`, `Transcendence_MixedTate_LoopD_Lower`, `Transcendence_MixedTate_LoopD_Qual`, `Transcendence_MixedTate_LoopD_Rep`, `Transcendence_MixedTate_LoopD_Transfer`, `Transcendence_MixedTate_LoopD_World`, `Transcendence_MixedTate_LoopD_WorldProof`, `Transcendence_MixedTate_TMatrix_Defs`, `Transcendence_Mobile_Algebra`, `Transcendence_Mobile_Basic`, `Transcendence_Mobile_Carry`, `Transcendence_Mobile_Clock`, `Transcendence_Mobile_Costs`, `Transcendence_Mobile_Endpoint`, `Transcendence_Mobile_Graph`, `Transcendence_Mobile_Ideal`, `Transcendence_Mobile_Machine`, `Transcendence_Mobile_Scales`, `Transcendence_Mobile_Spec`, `Transcendence_MumfordTate_L_Cusp`, `Transcendence_PadicLogarithms_LogData`, `Transcendence_Shared_AGL_Tile`, `Transcendence_Shared_Logs`, `Transcendence_Shared_Matrix_Shift`, `Transcendence_Shared_ModCyc`, `Transcendence_Shared_PolyAction_Basic`.
--
--   **Imports.** It imports the published bundle `Def_HoffmanBasis`; the bundles `OAIQ841OZ000` and `OAIQ841OZ001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ841OZ008`, `OAIQ841OZ009`, `OAIQ841OZ010` and `OAIQ841OZ011`; the statements `OAI_NumberTheory_Transcendence_Drive_Closure_assembled`, `OAI.NumberTheory.Transcendence.Drive.Closure.assembled_s841`, `OAI_NumberTheory_Transcendence_LoopD_DQual_assembled`, `OAI.NumberTheory.Transcendence.LoopD.DQual.assembled_s841`, `OAI_NumberTheory_Transcendence_LoopD_DQual_assemblyStep`, `OAI.NumberTheory.Transcendence.LoopD.DQual.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_LoopD_Engine_EngineScales_assembled`, `OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assembled_s841`, `OAI_NumberTheory_Transcendence_LoopD_WorldScales_assembled`, `OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Fast_slab` and `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Slab_Small_mono`; the proofs of `OAI_NumberTheory_Transcendence_Curves_CurveTopo_assembled`, `OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled_s841`, `OAI_NumberTheory_Transcendence_LoopD_DQual_assemblyStep`, `OAI.NumberTheory.Transcendence.LoopD.DQual.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_posting`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Slab_Small_mono`, `OAI_NumberTheory_Transcendence_Tensor_Sensor_SensorCore_assemblyStep` and `OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assemblyStep_s841`.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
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
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Filter.Basic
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
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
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
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructible
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Pi
import Definitions.hex_8d.hex_bb.Def_HoffmanBasis
import Definitions.hex_9f.hex_c1.Def_OAIQ841OZ000
import Definitions.hex_b1.hex_db.Def_OAIQ841OZ001

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_AffineSol
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.eval_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine points for varying embeddings

A point of Spec(A) in L above a fixed base map ι:R → L. It is helpful to
keep ι separate instead of making L an R-algebra when multiple embeddings
are in play. The topology, whenever L has one, is pointwise convergence.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {R S L M : Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]

namespace Sol

variable {ι : R →+* L} {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

open TensorProduct

section Tensor

variable [Algebra R S] {σ : S →+* L}

noncomputable def tensorHomeomorph [TopologicalSpace L] [IsTopologicalRing L] :
    Sol σ (S ⊗[R] A) ≃ₜ Sol (σ.comp (algebraMap R S)) A where
  toEquiv := tensorEquiv
  continuous_toFun := (continuous_iff _).mpr fun _ => continuous_apply _
  continuous_invFun := by
    change Continuous extendTensor
    refine (continuous_iff _).mpr fun v => ?_
    induction v with
    | zero => simpa using continuous_const
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | tmul => simp only [extendTensor_tmul]; exact continuous_const.mul (continuous_apply _)

end Tensor

end Sol
end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem galRes_mem_GK {g : Gal(ℂ/ℚ)} :
    galRes g ∈ GK K ↔ ∀ x ∈ K, g x = x := by
  simp_rw [mem_GK_iff_incl, Subtype.ext_iff, coe_galRes, coe_inclQbar]
  exact Subtype.forall

end Finite

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_OneForm
attribute [-instance] _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

open Set Topology Filter Analytic

variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D] [Plots C] [Plots D]
  {p q : ℂ → C} {z : ℂ}

namespace OneForm

variable (ω η : OneForm C)

section

variable (f : C → ℂ) (hf : ∀ x, HolAt f x)

/-- `f dg`. -/
def ofFun (f g : C → ℂ) (hf : ∀ x, HolAt f x) (hg : ∀ x, HolAt g x) : OneForm C :=
  mul f hf (d g hg)

end

/-- Pullback by holomorphic map. -/
def pull (f : C → D) (hf : ∀ x, HolAt f x) (ω : OneForm D) : OneForm C :=
  ofLaws (fun p => ω.eval (f ∘ p)) {
    analytic := fun hp => ω.analytic ((hf _).comp hp)
    congr := fun hp e => ω.congr ((hf _).comp hp) (e.fun_comp _)
    comp := fun hp hg => ω.comp ((hf _).comp hp) hg
  }

theorem pull_eval (f : C → D) (hf : ∀ x, HolAt f x) (ω : OneForm D) (hp : HolAt p z) :
    (pull f hf ω).eval p z = ω.eval (f ∘ p) z :=
  ofLaws_eval _ _ hp

end OneForm

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_PathDeriv
attribute [-instance] _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem map [Plots D] {f : C(C, D)} {F : PathFn (f x) ℂ} {ω : (ℂ → D) → ℂ → ℂ}
    (h : HasPathDerivAt F (γ.map f) ω) (hf : HolAt f y) :
    HasPathDerivAt (fun _ p => F (p.map f)) γ (fun p => ω (f ∘ p)) := by
  obtain ⟨g, ⟨U, hU, c⟩, d⟩ := h
  refine ⟨g ∘ f, ⟨_, hf.continuousAt hU, fun _ p hp => ?_⟩, ?_⟩
  · beta_reduce
    have eq : (γ.trans (.mk p)).map f =
        (γ.map f).trans (.mk (p.map f.continuous)) := by
      clear c
      induction γ using Path.Homotopic.Quotient.ind with
      | _ _ =>
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
          Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map]
    rw [eq]
    exact c _ hp
  · rintro p t rfl hp
    exact d (p := f ∘ p) rfl (hf.comp hp)

end HasPathDerivAt
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.holGerm_rep _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.rep_self _root_.OAI.NumberTheory.Transcendence.Analytic.holGerm_const _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.direct_refl _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.segPath_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_id _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_of_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_trans_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.trans_symm_trans
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated integrals on complex curves

Via analytic continuation and the initial value problem for iterated integrals.
Reverse chronological convention: the leading letter is integrated **last**.
We only need the definition on spaces with complex curve charts; to keep the
chart existence proof out of types, we specify arbitrary values elsewhere.

* `iteratedIntegral`: a complex number attached to a path class and a list of
  holomorphic 1-forms.
* `iteratedIntegral_deriv`: the key characterization by differentiation.
-/

section
noncomputable section

open Set Topology Filter

namespace OAI.NumberTheory.Transcendence.Curves
open Analytic

variable {C : Type*} [TopologicalSpace C] [Plots C]

instance instIsAnalyticCurveComplex : IsAnalyticCurve ℂ := ⟨fun _ => ⟨RegChart.refl .., mem_univ _⟩⟩

theorem isAnalyticCurve_iff : IsAnalyticCurve C ↔ PureDim C 1 := by
  constructor
  · intro h x
    obtain ⟨e, hx⟩ := h.charts x
    exact (e.hasDim_iff hx).mp (pureDim_complex _)
  · intro h
    constructor
    intro x
    obtain ⟨e, hx⟩ := h x
    obtain ⟨L : Cn 1 ≃L[ℂ] ℂ⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (𝕜 := ℂ) (E := Cn 1) (F := ℂ) (by simp [Cn])
    refine ⟨e.trans (Chart.ofCLE L), ?_⟩
    simpa using hx

namespace IsAnalyticCurve

theorem of_isOpen [h : IsAnalyticCurve C] {U : Set C} (hU : IsOpen U) :
    IsAnalyticCurve U :=
  isAnalyticCurve_iff.mpr ((isAnalyticCurve_iff.mp h).subtype hU)

end IsAnalyticCurve

open Iterated
variable {x y : C}

variable [IsAnalyticCurve C]

section Map

variable {D : Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]

/-- Holomorphic functoriality. -/
theorem iteratedIntegral_map (γ : πpath x y) (f : C(C, D)) (hf : ∀ x, HolAt f x)
    (l : List (OneForm D)) :
    iteratedIntegral (γ.map f) l = iteratedIntegral γ (l.map (OneForm.pull f hf)) := by
  induction l generalizing y with
  | nil => simp
  | cons ω l ih =>
    simp only [List.map_cons]
    revert y
    apply PathFn.unique_all
    · have : (Path.Homotopic.Quotient.refl x).map f = .refl (f x) := rfl
      simp [this]
    · intro y γ
      refine ⟨_, (iteratedIntegral_deriv_cons ..).map (hf _),
        (iteratedIntegral_deriv_cons ..).congr ?_⟩
      intro p z _ hp
      rw [OneForm.pull_eval _ _ _ hp, ih]

end Map

/-! ## Single integrals -/

/-- Vanishing on loops gives a global holomorphic primitive.
We assume connectedness to test loops at one point only. -/
theorem exists_primitive [ConnectedSpace C] (x : C) (ω : OneForm C)
    (h : ∀ γ : πpath x x, iteratedIntegral γ [ω] = 0) :
    ∃ f, ∃ hf, OneForm.d f hf = ω := by
  have : LocallyPathConnectedSpace C := IsAnalyticCurve.locally
  have hpc : PathConnectedSpace C := .of_locallyPathConnectedSpace
  let γ (y : C) : πpath x y := .mk (PathConnectedSpace.somePath x y)
  let f y := iteratedIntegral (γ y) [ω]
  have u {y} (δ : πpath x y) : iteratedIntegral δ [ω] = f y := by
    apply add_right_cancel (b := iteratedIntegral (γ y).symm [ω])
    simp only [f, ← single_trans, h]
  have der (p : ℂ → C) z (hp : HolAt p z) :
      HasDerivAt (fun t => f (p t)) (ω.eval p z) z :=
    (single_deriv (γ (p z)) ω).deriv ⟨_, univ_mem, fun _ _ _ => u _⟩ hp rfl
  have hf y : HolAt f y := by
    obtain ⟨e, hy⟩ := IsAnalyticCurve.charts y
    rw [← e.left_inv hy, ← e.symm.regAt_comp_iff le_rfl (e.map_source hy), holAt_iff]
    have hd : DifferentiableOn ℂ (f ∘ e.symm) e.target :=
      fun z hz => (der _ _ (e.symm_regAt hz)).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd e.open_target _ (e.map_source hy)
  refine ⟨f, hf, ?_⟩
  ext p z hp
  rw [OneForm.d_eval _ _ hp]
  exact (der p z hp).deriv

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {M : Type*} [CommRing M] (ι : k →+* M)

variable {ι}

/-- Puncture at a finite set. -/
def punctured (S : Finset k) : Line k :=
  ⟨∏ a ∈ S, (X - C a), Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _⟩

end Line

namespace Cover

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_SolMaps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Principal and finite maps on affine points

* Points of localizations and the corresponding open embedding
* Properness and finite fibres for finite algebra extensions
-/

section
noncomputable section

open Topology Filter

namespace OAI.NumberTheory.Transcendence.Sol

variable {R A B L : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

open Analytic

section AwayComplex
variable (B) {ι : R →+* ℂ} (s : A) [IsLocalization.Away s B]

theorem isOpen_away : IsOpen {x : Sol ι A | x s ≠ 0} :=
  isOpen_ne_fun (continuous_apply _) continuous_const

include s in
theorem isOpenEmbedding_restrict_away :
    IsOpenEmbedding (restrict A (ι := ι) (B := B)) :=
  (isOpen_away _).isOpenEmbedding_subtypeVal.comp (awayHomeo (ι := ι) B s).isOpenEmbedding

end AwayComplex

end OAI.NumberTheory.Transcendence.Sol
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_ShrinkSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shrinking an affine curve

For a smooth affine curve over a field of characteristic zero we need
cofinal charts by finite étale covers of punctured lines. We state the
projection and navigation specifications here:

* `Shrinking.projection`: a finite projection étale over 0, taking prescribed
  closed points to 0. Over a punctured line, this gives the desired cover.
* `Shrinking.inside`: basis of principal neighbourhoods of cover type.
* `CurveTopo`: charts, and lifting paths up to homotopy upon deleting finitely
  many points.
* `CurveConn`: comparison of geometric and analytic connectivity.

Also provides APIs for points, projection on complex points and so forth.
-/

section
noncomputable section

open Polynomial TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

namespace Projection

variable (P : Projection k A)

/-- Element to invert in `A`. -/
def s : A := aeval P.t P.L.d

instance instAwaySCarrierB : IsLocalization.Away P.s P.B := P.away

end Projection

open Analytic Topology

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_ComparisonSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- The cover case over ℂ. -/
class PerfectCover : Prop where
  bijective {L : Line ℂ} (B : Cover L)
      [IsAnalyticCurve (Sol (RingHom.id ℂ) B)]
      [ConnectedSpace (Sol (RingHom.id ℂ) B)]
      (x : Sol (RingHom.id ℂ) B) :
    Function.Bijective (HdR.integral x)


lemma cast_map_map_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Y ≃ₜ X) {x y : X} (γ : πpath x y) :
    ((γ.map ⟨_,e.symm.continuous⟩).map ⟨_,e.continuous⟩).cast
      (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm = γ := by
  obtain ⟨p⟩ := γ
  exact congrArg (fun q => Path.Homotopic.Quotient.mk q) (Path.ext <| funext fun t =>
    e.apply_symm_apply (p t))

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Covering
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Covering

variable {E D X Y : Type*}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {p : E → X} (hp : IsCoveringMap p) {x y : X}

section
variable {q : D → Y} (hq : IsCoveringMap q)

/-- Induced map on fibers in a square. -/
def fiberMap {f : X → Y} {g : E → D} (h : ∀ a, q (g a) = f (p a))
    (x : X) (a : Pfiber p x) : Pfiber q (f x) :=
  ⟨g a, (h _).trans (congrArg f a.property)⟩

/-- Family of fiber maps to total-space map. -/
def total {f : X → Y} (g : ∀ x, Pfiber p x → Pfiber q (f x)) (a : E) : D :=
  g (p a) ⟨a,rfl⟩

end

section
variable {q : D → X} (hq : IsCoveringMap q)

/-- Induced map on fibers over a fixed base. -/
def fiberOver {g : E → D} (h : ∀ a, q (g a) = p a)
    (x : X) : Pfiber p x → Pfiber q x :=
  fiberMap (f := id) h x

end

end Covering

/-! ## Profinite lifting through finite covers -/

universe u

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Tame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace OAI.NumberTheory.Transcendence.Sol

open scoped NNReal

theorem norm_le_restrict {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (ι : R →+* ℂ) {b : B} (hb : IsIntegral A b) :
    ∃ (s : Finset A), ∀ p : Sol ι B, ‖p b‖ ≤ (∑ a ∈ s, ‖p.restrict A a‖) + 1 := by
  classical
  obtain ⟨q, hq, hb⟩ := hb
  refine ⟨(Finset.range q.natDegree).image q.coeff, fun p => ?_⟩
  have h := (isRoot_restrict hb p).norm_lt_cauchyBound (hq.map _).ne_zero
  simp only [cauchyBound, (hq.map _).leadingCoeff, nnnorm_one, div_one, hq.natDegree_map,
    coeff_map, coe_toRingHom] at h
  rw [← coe_nnnorm, ← NNReal.coe_one,
    show (fun a => ‖p.restrict A a‖) = (fun a => (‖p.restrict A a‖₊ : ℝ)) from rfl,
    ← NNReal.coe_sum, ← NNReal.coe_add, NNReal.coe_le_coe]
  exact h.le.trans (add_le_add_left (Finset.sup_le fun i hi =>
    Finset.single_le_sum (f := fun a => ‖p.restrict A a‖₊) (fun _ _ => bot_le)
      (Finset.mem_image_of_mem _ hi)) 1)

end OAI.NumberTheory.Transcendence.Sol
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TWordsCore
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.OrderGE.zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_subst _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_equivFun _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_repr _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_principal_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.constr_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.mem_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_succ_iff _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.tail_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

instance instInhabitedBWord : Inhabited (BWord α b) := ⟨⟨[], b.allows_zero⟩⟩

/-- Noncommutative power series. -/
abbrev Words (R : Type*) (α : Type*) := Series R α .top

namespace Series

variable {l : List α}

/-! ## Additive structure -/

instance instInhabitedOfZero [Zero R] : Inhabited (Series R α b) := ⟨0⟩

instance instIsScalarTower [SMul S T] [SMul S R] [SMul T R] [IsScalarTower S T R] :
    IsScalarTower S T (Series R α b) where
  smul_assoc s t f := coeff_injective <| smul_assoc s t f.coeff

/-! ## Splittings of words -/

/-! ## Multiplication -/

section
variable [Semiring R]

instance instNontrivial [Nontrivial R] : Nontrivial (Series R α b) :=
  ⟨0, 1, fun he => by simpa using congrArg (fun f => f []) he⟩

end

/-! ## Mapping coefficients -/

/-! ## Truncation -/

variable [CommSemiring R]

/-- Truncate a power series after length `n`. -/
abbrev cut (n : ℕ) : Words R α →ₐ[R] TWords R α n := trunc (Bound.le_top _)

end Series

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Holonomy
attribute [-instance] _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.holGerm_rep _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.rep_self _root_.OAI.NumberTheory.Transcendence.Analytic.holGerm_const _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.direct_refl _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.segPath_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_id _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_of_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_trans_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.trans_symm_trans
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

theorem iteratedDeriv_multi (γ : πpath x y)
    (ω : OneForm C) (l : List (List (OneForm C))) :
    HasPathDerivAt
      (fun _ δ => (l.map fun w => iteratedIntegral δ (ω :: w)).sum) γ
      (fun p z => ω.eval p z * (l.map (iteratedIntegral γ)).sum) := by
  induction l with
  | nil => simp; exact .const ..
  | cons w l ih =>
    simpa only [List.map_cons, List.sum_cons, mul_add] using (iteratedIntegral_deriv_cons γ ω w).add ih

theorem iteratedIntegral_shuffle (γ : πpath x y) :
    IsShuffle (iteratedIntegral γ) := by
  refine ⟨iteratedIntegral_nil γ, ?_⟩
  intro u v
  induction u, v using shuffles_induction generalizing y with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v ih₁ ih₂ =>
    rw [shuffleSum_cons_cons]
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, (iteratedIntegral_deriv_cons ..).mul (iteratedIntegral_deriv_cons ..)⟩
    refine ((iteratedDeriv_multi ..).add (iteratedDeriv_multi ..)).congr ?_
    intro p t _ _
    have h₁ := ih₁ γ
    have h₂ := ih₂ γ
    unfold shuffleSum at h₁ h₂
    rw [h₁, h₂]
    ring

theorem holonomy_shuffle (ω : α → OneForm C) (γ : πpath x y) :
    IsShuffle (holonomy .top ω γ) := by
  rw [show ⇑(holonomy .top ω γ) = fun w => iteratedIntegral γ (w.map ω) from
    funext (fun _ => holonomy_apply _ _ trivial)]
  exact (iteratedIntegral_shuffle γ).pull _

variable {b : Bound} (ω : α → OneForm C)

/-! ## Concatenation -/

theorem holonomy_map {D : Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]
    (b : Bound) (ω : α → OneForm D)
    (γ : πpath x y) (f : C(C, D)) (hf : ∀ x, HolAt f x) :
    holonomy b ω (γ.map f) = holonomy b (fun i => OneForm.pull f hf (ω i)) γ := by
  ext _ hl
  rw [holonomy_apply _ _ hl, iteratedIntegral_map _ _ hf,
    List.map_map, holonomy_apply _ _ hl]
  rfl

/-! ## Integration by parts -/

open OneForm (d mul)

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TWordsBasis
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

namespace Series

section
variable (S) [Semiring S] [AddCommMonoid R] [Module S R]

instance instFiniteTWordsOfFinite [Finite α] [Module.Finite S R] : Module.Finite S (TWords R α n) :=
  Module.Finite.equiv (coeffEquivₗ S).symm

end

section
variable [Semiring R] [Finite α]

instance instFreeTWords : Module.Free R (TWords R α n) := Module.Free.of_basis (basis R α n)

variable {M : Type*} [AddCommMonoid M] [Module R M]

theorem linear_ext {f g : TWords R α n →ₗ[R] M}
    (h : ∀ (l : List α), l.length ≤ n → f (W l) = g (W l)) : f = g :=
  (basis R α n).ext fun w => by rw [basis_apply]; exact h _ w.isLe

theorem constr_apply (x : Word α n → M) (f : TWords R α n) :
    constr x f = ∑ w : Word α n, f w • x w := by
  simp [constr]

end

section
variable [CommSemiring R] [Finite α] [Semiring S] [Algebra R S]

theorem alg_ext {f g : TWords R α n →ₐ[R] S}
    (h : ∀ a, f (X a) = g (X a)) : f = g := by
  apply AlgHom.toLinearMap_injective
  refine linear_ext fun l hl => ?_
  clear hl
  change f (W l) = g (W l)
  induction l with
  | nil => simp
  | cons a l ih => rw [W_cons, map_mul, map_mul, h, ih]

variable (x : α → S) (hx : ∀ (l : List α), n < l.length → (l.map x).prod = 0)
include hx

theorem eval_apply (f : TWords R α n) :
    eval x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := constr_apply _ _

end

/-! ## Filtration by word length -/

namespace OrderGE

variable {f g : Series R α b}

theorem smul [Zero R] [SMulZeroClass S R] (hf : f.OrderGE n) (s : S) :
    (s • f).OrderGE n := fun l hl => by rw [smul_apply, hf _ hl, smul_zero]

end OrderGE

/-! ## Splitting off a first letter -/

/-! ## Automatic continuity and extensionality -/

/-! ## Substitution -/

section
variable [CommSemiring R] [Finite α]
variable (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
include hx

theorem trunc_subst (h : c ≤ b) (f : Series R α b) :
    trunc h (subst x hx f) =
      subst (fun i => trunc h (x i)) (by simp [hx]) (trunc h f) := by
  simp only [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]

end

section
variable [CommSemiring R] [Finite α]

theorem subst_fin (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0) :
    subst x hx = eval x (prod_eq_zero hx) := alg_ext (by simp)

theorem subst_fin_apply (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (f : TWords R α n) :
    subst x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := by
  rw [subst_fin, eval_apply]

theorem subst_apply (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) (l : List β) :
    subst x hx f l = ∑ w : Word α l.length, f w • (w.val.map x).prod l := by
  by_cases hl : b.Allows l.length
  · have h := Bound.fin_le.mpr hl
    have h' : (Bound.fin l.length).Allows l.length := le_rfl
    rw [← trunc_apply h _ h', trunc_subst, subst_fin_apply, sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_apply, trunc_apply _ _ w.isLe, ← trunc_apply h (w.val.map x).prod h',
        map_list_prod, List.map_map, Function.comp_def]
  · simp [apply_long _ hl]

end

/-! ## Units -/

end Series

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_PathBasis
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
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

variable {C D α β R S : Type*} [TopologicalSpace C] [TopologicalSpace D]
variable {a x y z : C} {n : ℕ}

namespace PathBasis

variable (b : PathBasis C α)

def toLoop (path : ∀ x : C, πpath a x) (x y : C) :
    πpath x y ≃ FundamentalGroup C a :=
  show πpath x y ≃ πpath a a from
  { toFun := fun p => (path x).trans (p.trans (path y).symm)
    invFun := fun q => (path x).symm.trans (q.trans (path y))
    left_inv := by intro; simp
    right_inv := by intro; simp }

section
variable (path : ∀ x : C, πpath a x) (e : FundamentalGroup C a ≃* FreeGroup α)

/-- Build a basis from paths and loops. Choose `path a` to be the constant
loop to keep the basis at `a` as given by `e`. -/
def ofFundamentalGroup : PathBasis C α where
  equiv := (toLoop path _ _).trans e.toEquiv
  equiv_trans {x y z} p q := by
    change e ((path x).trans ((p.trans q).trans (path z).symm)) =
      e ((path y).trans (q.trans (path z).symm)) *
        e ((path x).trans (p.trans (path y).symm))
    rw [← map_mul, FundamentalGroup.mul_def]
    simp

end

end PathBasis

/-! ## Multiplicative series indexed by paths -/

/-! ## Magnus expansion and Betti paths -/

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Comparison
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace IsFormBasis

variable {ω : α → Ω[A⁄k]}

theorem of_basis (b : Basis α k (HdR k A)) (h : ∀ i, b i = classOf k A (ω i)) : IsFormBasis ω :=
  ⟨by simpa only [funext h] using b.linearIndependent,
    by simpa only [funext h] using b.span_eq⟩

theorem baseChange {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    (h : IsFormBasis ω) (f : A →ₐ[k] B) (hf : IsBaseChange K (HdR.mapTo K f)) :
    IsFormBasis (fun i => omegaMapTo K f (ω i)) :=
  of_basis ((h.basis.baseChange K).map hf.equiv) (by intro; simp; rfl)

theorem tensor (K : Type) [Field K] [Algebra k K] (h : IsFormBasis ω) :
    IsFormBasis (fun i => omegaMapTo K (Algebra.TensorProduct.includeRight : A →ₐ[k] TensorProduct k K A) (ω i)) :=
  h.baseChange _ (HdR.isBaseChange_tensor ..)

end IsFormBasis

end

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Matrix_Shift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrices on ℤ-graded groups

`ShiftGE d e k M` means supported in shifts ≥ k from columns of degree `e` to rows
of degree `d`; square at k=0 is Mathlib BlockTriangular (degree order dual).
`ShiftHomog` means supported in shift exactly k.
`shiftPart` projects to this shift. `TriDeg d x M` is used in mixed Tate theory:
shift ≥ 0 with diagonal action by x^degree.
-/

section

open Matrix

namespace OAI.NumberTheory.Transcendence

variable {m n l R S : Type*} {d : m → ℤ} {e : n → ℤ} {f : l → ℤ} {a b : ℤ}
variable {M : Matrix m n R} {N : Matrix n l R}

theorem shiftHomog_shiftPart [Zero R] :
    ShiftHomog d e a (shiftPart d e a M) := by
  intro i j hij
  rw [shiftPart_apply, ite_eq_right hij]

theorem ShiftGE.of_part_zero [Zero R] (h : ShiftGE d e a M)
    (hz : shiftPart d e a M = 0) : ShiftGE d e (a+1) M := by
  intro i j hij
  rcases (Int.lt_add_one_iff.mp hij).eq_or_lt with eq|lt'
  · simpa only [shiftPart_apply, ite_eq_left eq, Matrix.zero_apply] using congr($hz i j)
  · exact h lt'

theorem ShiftGE.sub_part [AddGroup R] (h : ShiftGE d e a M) :
    ShiftGE d e (a+1) (M - shiftPart d e a M) :=
  (h.sub shiftHomog_shiftPart.ge).of_part_zero <| by
    ext i j
    simp only [shiftPart_apply, Matrix.sub_apply, Matrix.zero_apply]
    split <;> simp


theorem ShiftGE.part_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    shiftPart d f (a+b) (M*N) = shiftPart d e a M * shiftPart e f b N := by
  ext i j
  rw [shiftPart_apply]
  split
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [shiftPart_apply, shiftPart_apply]
    rcases lt_trichotomy (d i - e k) a with hlt|heq|hgt
    · rw [ite_eq_right hlt.ne, h hlt, zero_mul, zero_mul]
    · rw [ite_eq_left heq, ite_eq_left (by omega)]
    · rw [ite_eq_right hgt.ne', h' (i := k) (j := j) (by omega), mul_zero, zero_mul]
  · exact ((shiftHomog_shiftPart.mul shiftHomog_shiftPart) ‹_›).symm

namespace TriDeg

variable [DecidableEq m] [Field R] {A B : Matrix m m R} {x y : R}

theorem ge (h : TriDeg d x A) : ShiftGE d d 0 A := by
  intro i j hij
  rw [h i j (by omega), ite_eq_right]
  rintro rfl
  omega

theorem part (h : TriDeg d x A) :
    shiftPart d d 0 A = _root_.Matrix.diagonal (fun i => x ^ d i) := by
  ext i j
  rw [shiftPart_apply, diagonal_apply]
  split
  · exact h i j (by omega)
  · rw [ite_eq_right]; rintro rfl; omega

theorem mk (h : ShiftGE d d 0 A)
    (p : shiftPart d d 0 A = _root_.Matrix.diagonal (fun i => x ^ d i)) : TriDeg d x A := by
  intro i j hij
  rcases hij.eq_or_lt with hij|hij
  · simpa only [shiftPart_apply, ite_eq_left (sub_eq_zero.mpr hij), diagonal_apply] using
      congr($p i j)
  · rw [ite_eq_right (ne_of_apply_ne _ hij.ne)]
    exact h (sub_neg.mpr hij)

theorem sub_one (h : TriDeg d 1 A) : ShiftGE d d 1 (A - 1) := by
  simpa [h.part] using h.ge.sub_part

variable [Fintype m]

theorem mul (h : TriDeg d x A) (h' : TriDeg d y B) : TriDeg d (x*y) (A*B) := by
  refine mk (h.ge.mul_zero h'.ge) ?_
  have hp := h.ge.part_mul h'.ge
  rw [add_zero] at hp
  rw [hp, h.part, h'.part, diagonal_mul_diagonal]
  simp [mul_zpow]

theorem isNilpotent_sub_one (h : TriDeg d 1 A) : IsNilpotent (A - 1) :=
  h.sub_one.isNilpotent

theorem isUnit (h : TriDeg d x A) (hx : x ≠ 0) : IsUnit A := by
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A at h
  have hm := (grade u⁻¹).mul h
  rw [Units.inv_mul] at hm
  have hunit := hm.isNilpotent_sub_one.isUnit_one_add
  rw [add_sub_cancel] at hunit
  simpa using (gradeUnit d u⁻¹)⁻¹.isUnit.mul hunit

end TriDeg

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_TMatrix_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tate triangular comparison matrices

Degree convention: Tate ℚ(1) has degree 1. Weight = −2 degree.
No geometric or rationality hypothesis on a `TMatrix`; the *shape* of its matrix encodes
compatibility with the weight filtration and frames on gradeds. The de Rham basis
is understood Hodge-split. This gives an `HSys` (developed separately).
-/

section
noncomputable section

open Matrix
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate

namespace TMatrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Construct without providing the inverse. -/
def ofMatrix (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) : TMatrix n :=
  ⟨d, (h.isUnit tatePeriod_ne_zero).unit, h⟩

@[simp]
lemma ofMatrix_deg (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) :
    (ofMatrix d M h).deg = d := rfl

@[simp]
lemma ofMatrix_val (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) :
    (ofMatrix d M h).P.val = M := rfl

variable (p : TMatrix n)

/-- Tate twist by k: add k to all degrees. -/
def twist (k : ℤ) : TMatrix n :=
  ofMatrix (fun i => p.deg i + k) ((tatePeriod ^ k) • p.P.val) <| by
    intro i j hij
    rw [Matrix.smul_apply, p.triangular i j (by dsimp at hij; omega)]
    split
    · rw [smul_eq_mul, mul_comm, zpow_add₀ tatePeriod_ne_zero]
    · rw [smul_zero]

@[simp]
lemma twist_deg (k : ℤ) (i : n) : (p.twist k).deg i = p.deg i + k := rfl

@[simp]
lemma twist_val (k : ℤ) : (p.twist k).P.val = (tatePeriod ^ k) • p.P.val := rfl

/-- Extension of ℚ(0) by ℚ(d+1), period z. Coordinate 0 is ℚ(d+1). -/
def step (d : ℕ) (z : ℂ) : TMatrix (Fin 2) :=
  ofMatrix ![(d:ℤ)+1, 0] !![tatePeriod ^ (d+1), z; 0, 1] <| by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_zero,
      cons_val_one] at hij
    · simp [zpow_add₀ tatePeriod_ne_zero, pow_succ]
    · omega
    · rfl
    · simp

end TMatrix
end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_PathMatrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison matrices for paths on a punctured line

Take finitely many distinct punctures, with one form `dz/(z-p)` per
puncture. We define an ordinary (non-tangential) comparison matrix in
this de Rham basis by prescribing the rational structure its columns
span, the rational span of path holonomies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Set

variable {α : Type} (p : α ↪ ℂ)

/-- Domain of the line punctured at the image of `p`. -/
def poleDomain : Set ℂ := (Set.range p)ᶜ

theorem mem_poleDomain (z : ℂ) :
    z ∈ poleDomain p ↔ ∀ a, z ≠ p a := by
  simp [poleDomain, eq_comm]

theorem ne_pole (z : poleDomain p) (a) : (z : ℂ) ≠ p a :=
  (mem_poleDomain ..).mp z.prop a

theorem poleDomain_open [Finite α] : IsOpen (poleDomain p) :=
  (Set.finite_range _).isClosed.isOpen_compl

instance instIsAnalyticCurveElemComplexPoleDomainOfFinite [Finite α] : IsAnalyticCurve (poleDomain p) :=
  .of_isOpen (poleDomain_open p)

instance instPathConnectedSpaceElemComplexPoleDomainOfFinite [Finite α] : PathConnectedSpace (poleDomain p) := by
  let S := (Set.finite_range p).toFinset
  have : poleDomain p = U S := by simp [poleDomain, U, S]
  rw [this]
  infer_instance

/-- The alphabet `dz/(z-p)`. -/
def poleForm (a : α) : OneForm (poleDomain p) :=
  OneForm.ofFun (fun z => ((z : ℂ) - p a)⁻¹) Subtype.val
    (fun _ => (regAt_subtype_val.sub regAt_const).inv (sub_ne_zero.mpr (ne_pole _ _ _)))
    (fun _ => regAt_subtype_val)

theorem poleForm_eval (a : α) {f : ℂ → poleDomain p} {z}
    (hf : HolAt f z) :
    (poleForm p a).eval f z =
      deriv (fun t => (f t : ℂ)) z / ((f z : ℂ) - p a) := by
  rw [poleForm, OneForm.ofFun, OneForm.mul_eval, OneForm.d_eval _ _ hf,
    div_eq_inv_mul]
  rfl

/-- Punctured-line path holonomy. -/
abbrev poleHolonomy {x y : poleDomain p} (b : Bound) (γ : πpath x y) : Series ℂ α b :=
  holonomy b (poleForm p) γ

section

open MixedTate Matrix

variable [DecidableEq α] [Finite α] {n : ℕ}

/-- Column viewed as a word vector. -/
def wordColumn (P : TMatrix (Word α n)) (j : Word α n) : TWords ℂ α n :=
  ⟨fun w => P.P w j⟩

/-- Condition on a comparison matrix in terms of its degrees and columns. -/
structure IsWordMatrix (V : Submodule ℚ (TWords ℂ α n)) (P : TMatrix (Word α n)) : Prop where
  deg (w : Word α n) : P.deg w = w.val.length
  span : Submodule.span ℚ (Set.range (wordColumn P)) = V

end

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Piecewise
attribute [-instance] _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instIsAnalyticCurveElemComplexPoleDomainOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.direct_refl _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.segPath_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_id _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_of_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_trans_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.trans_symm_trans
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison with nested integrals

Smooth path representatives, and the identification with nested ordinary integrals
along piecewise-C¹ paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic Set Filter Topology


variable {X : Type*} [TopologicalSpace X] {x y z : X}

open Path.Homotopic in
/-- Induction by paths in a neighborhood of each point. -/
@[elab_as_elim] theorem path_class_induction {P : ∀ {x y : X}, πpath x y → Prop}
    (small : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ ⦃y z : X⦄ (p : Path y z),
      (∀ t, p t ∈ U) → P (.mk p))
    (trans : ∀ ⦃x y z⦄ (γ : πpath x y) (δ : πpath y z), P γ → P δ → P (γ.trans δ))
    (γ : πpath x y) : P γ := by
  have eq : P γ = P (.refl x) := by
    refine PathFn.constant (F := fun _ δ => P δ) fun z δ => ?_
    obtain ⟨U, hU, h⟩ := small z
    refine ⟨U, hU, fun _ p hp => propext ⟨?_, fun t => trans _ _ t (h p hp)⟩⟩
    intro t
    simpa using trans _ _ t (h p.symm (fun _ => hp _))
  rw [eq]
  obtain ⟨_, hU, h⟩ := small x
  exact h (Path.refl x) (fun _ => mem_of_mem_nhds hU)

variable [Plots X]

open scoped unitInterval

open Real


/-! ### Differentiating branches along a real parameter -/

variable {T : Type*} [TopologicalSpace T]

omit [Plots X] in
/-- Clipped initial segment of a path as path class on the whole real line. -/
@[expose] def segmentTo (p : Path x y) (t : ℝ) : πpath (p 0) (p.extend t) :=
  .mk (p.subpath 0 (projIcc (0:ℝ) 1 zero_le_one t))

/-! ### Specialization to regular forms -/

/-- The geometric input: charts given by regular functions. -/
class CurveCoord : Prop where
  coordinate {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {ι : k →+* ℂ} (x : Sol ι A) :
    ∃ e : Chart (Sol ι A) ℂ, x ∈ e.source ∧ ∃ a : A, ∀ y ∈ e.source, e y = y a

open KaehlerDifferential

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TWordsExp
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Antipode and exponential/logarithm

The antipode used here is the one with letters *primitive*: signed reversal
of words. The exp function applies to series with augmentation zero, log
to those with augmentation one. We extend each to all series by adjusting
the constant term first.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α β R S : Type*} {b c : Bound} {m n : ℕ}
variable [CommRing R] [CommRing S]

/-! ## Antipode -/

/-- Signed reversal. -/
def antipode : Series R α b →ₗ[R] Series R α b where
  toFun f := of (fun l => (-1)^l.length * f l.reverse)
  map_add' _ _ := by ext _ hl; simp [hl, mul_add]
  map_smul' _ _ := by ext _ hl; simp [hl, mul_left_comm]

@[simp] theorem antipode_apply (f : Series R α b) (l : List α) :
    antipode f l = (-1)^l.length * f l.reverse := by
  by_cases hl : b.Allows l.length
  · exact of_apply (fun l => (-1)^l.length * f l.reverse) hl
  · rw [apply_long _ hl, apply_long _ (by simpa), mul_zero]

@[simp] theorem aug_antipode (f : Series R α b) :
    aug (antipode f) = aug f := by simp [aug_apply]

@[simp] theorem antipode_one : antipode (1 : Series R α b) = 1 := by
  ext l; cases l <;> simp

@[simp] theorem antipode_const (r : R) :
    antipode (const r : Series R α b) = const r := by
  ext l; cases l <;> simp [const_apply]

@[simp] theorem antipode_antipode (f : Series R α b) :
    antipode (antipode f) = f := by
  ext; simp [← mul_assoc, ← mul_pow]

@[simp] theorem antipode_W (l : List α) :
    antipode (W l : Series R α b) = ((-1 : R)^l.length) • W l.reverse := by
  classical
  ext q hq
  by_cases h : l = q.reverse
  · subst l; simp [hq]
  · have : l.reverse ≠ q := by rintro rfl; simp at h
    simp [h, this]

@[simp] theorem antipode_X (a : α) :
    antipode (X a : Series R α b) = - X a := by simp [X]

omit [CommRing R] in
theorem sum_splits_reverse [AddCommMonoid R] (l : List α)
    (f : List α × List α → R) :
    ∑ p ∈ splits l.reverse, f p = ∑ p ∈ splits l, f (p.2.reverse, p.1.reverse) := by
  symm
  let g : List α × List α → List α × List α := fun p => (p.2.reverse, p.1.reverse)
  refine Finset.sum_nbij' g g ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp; simp [g, ← List.reverse_append, mem_splits.mp hp]
  · intro p hp; simp [g, ← List.reverse_append, mem_splits.mp hp]
  · simp [g]
  · simp [g]

@[simp] theorem antipode_mul (f g : Series R α b) :
    antipode (f*g) = antipode g * antipode f := by
  ext l hl
  have hr : b.Allows l.reverse.length := by simpa
  rw [antipode_apply, mul_apply _ _ hr, mul_apply _ _ hl, sum_splits_reverse, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [antipode_apply, antipode_apply, ← split_lengths hp, pow_add]
  dsimp
  ac_rfl

@[simp] theorem antipode_pow (f : Series R α b) (n : ℕ) :
    antipode (f^n) = antipode f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, antipode_mul, ih, pow_succ']

@[simp] theorem trunc_antipode (h : c ≤ b) (f : Series R α b) :
    trunc h (antipode f) = antipode (trunc h f) := by
  ext _ hl; simp [hl]

@[simp] theorem map_antipode (φ : R →+* S) (f : Series R α b) :
    map φ (antipode f) = antipode (map φ f) := by ext; simp

/-! ## Single-variable series in a series -/

/-- Drop the constant term. -/
def pos : Series R α b →ₗ[R] Series R α b :=
  LinearMap.id - (Algebra.linearMap R (Series R α b)).comp aug.toLinearMap

theorem pos_eq (f : Series R α b) : pos f = f - const (aug f) := rfl

@[simp] theorem aug_pos (f : Series R α b) : aug (pos f) = 0 := by
  simp [aug_apply, pos_eq]

@[simp] theorem pos_of_aug_zero {f : Series R α b} (hf : aug f = 0) : pos f = f := by
  simp [pos_eq, hf]

@[simp] theorem pos_one : pos (1 : Series R α b) = 0 := by simp [pos_eq]

@[simp] theorem trunc_pos (h : c ≤ b) (f : Series R α b) :
    trunc h (pos f) = pos (trunc h f) := by simp [pos_eq]

@[simp] theorem map_pos (φ : R →+* S) (f : Series R α b) :
    map φ (pos f) = pos (map φ f) := by simp [pos_eq]

@[simp] theorem subst_pos [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) :
    subst x hx (pos f) = pos (subst x hx f) := by simp [pos_eq]

@[simp] theorem antipode_pos (f : Series R α b) :
    antipode (pos f) = pos (antipode f) := by simp [pos_eq]

/-- Apply a single-variable power series to the positive-length part. -/
def univariate (a : ℕ → R) (f : Series R α b) : Series R α b :=
  of (fun l => (∑ i ∈ Finset.range (l.length+1), a i • (pos f)^i : Series R α b) l)

theorem univariate_apply (a : ℕ → R) (f : Series R α b) (l : List α) :
    univariate a f l =
      (∑ i ∈ Finset.range (l.length+1), a i • (pos f)^i : Series R α b) l := by
  by_cases hl : b.Allows l.length
  · rw [univariate, of_apply _ hl]
  · rw [apply_long _ hl, apply_long _ hl]

theorem univariate_fin (a : ℕ → R) (f : TWords R α n) :
    univariate a f = ∑ i ∈ Finset.range (n+1), a i • (pos f)^i := by
  ext l hl
  rw [univariate_apply, sum_apply, sum_apply]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl)) fun i _ hi => ?_
  exact (orderGE_pow (aug_pos f) i).smul (a i) l (by simpa [Nat.lt_succ_iff] using hi)

@[simp] theorem aug_univariate (a : ℕ → R) (f : Series R α b) :
    aug (univariate a f) = a 0 := by simp [aug_apply, univariate_apply]

@[simp] theorem trunc_univariate (h : c ≤ b) (a : ℕ → R) (f : Series R α b) :
    trunc h (univariate a f) = univariate a (trunc h f) := by
  ext l hl
  rw [trunc_apply _ _ hl, univariate_apply, univariate_apply, ← trunc_apply h _ hl]
  simp only [map_sum, map_smul, map_pow, trunc_pos]

theorem map_univariate (φ : R →+* S) (a : ℕ → R) (f : Series R α b) :
    map φ (univariate a f) = univariate (fun i => φ (a i)) (map φ f) := by
  apply trunc_ext
  intro n h
  simp [univariate_fin, map_smul_coeff]

@[simp] theorem antipode_univariate (a : ℕ → R) (f : Series R α b) :
    antipode (univariate a f) = univariate a (antipode f) := by
  apply trunc_ext
  intro n h
  simp [univariate_fin]

@[simp] theorem subst_univariate [Finite α] (x : α → Series R β b)
    (hx : ∀ i, aug (x i) = 0) (a : ℕ → R) (f : Series R α b) :
    subst x hx (univariate a f) = univariate a (subst x hx f) := by
  apply trunc_ext
  intro n h
  simp [trunc_subst, univariate_fin]

/-! ## Exponential and logarithm -/

variable [Algebra ℚ R] [Algebra ℚ S]

def exp (f : Series R α b) : Series R α b :=
  univariate (fun i => algebraMap ℚ R (i.factorial : ℚ)⁻¹) f

@[simp] theorem aug_exp (f : Series R α b) : aug (exp f) = 1 := by simp [exp]

@[simp] theorem trunc_exp (h : c ≤ b) (f : Series R α b) :
    trunc h (exp f) = exp (trunc h f) := trunc_univariate ..

@[simp] theorem subst_exp [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) : subst x hx (exp f) = exp (subst x hx f) := subst_univariate ..

@[simp] theorem antipode_exp (f : Series R α b) :
    antipode (exp f) = exp (antipode f) := antipode_univariate ..

@[simp] theorem map_exp (φ : R →+* S) (f : Series R α b) :
    map φ (exp f) = exp (map φ f) := by
  simp [exp, map_univariate, RingHom.map_rat_algebraMap]

theorem exp_fin (f : TWords R α n) :
    exp f = ∑ i ∈ Finset.range (n+1), (i.factorial : ℚ)⁻¹ • (pos f)^i := by
  simp [exp, univariate_fin]

omit [Algebra ℚ R] in
theorem nilpotent_pos (f : TWords R α n) : IsNilpotent (pos f) :=
  ⟨_, pow_eq_zero (aug_pos f)⟩

theorem exp_eq_nilpotent_exp_pos (f : TWords R α n) :
    exp f = IsNilpotent.exp (pos f) := by
  rw [exp_fin, IsNilpotent.exp_eq_sum (pow_eq_zero (aug_pos f))]

theorem exp_eq_nilpotent_exp {f : TWords R α n} (hf : aug f = 0) :
    exp f = IsNilpotent.exp f := by rw [exp_eq_nilpotent_exp_pos, pos_of_aug_zero hf]

@[simp] theorem exp_zero : exp (0 : Series R α b) = 1 := by
  refine trunc_ext fun _ _ => ?_
  rw [trunc_exp, map_zero, map_one, exp_eq_nilpotent_exp (map_zero _), IsNilpotent.exp_zero]

omit [Algebra ℚ R] in
theorem commute_pos {f g : Series R α b} (h : Commute f g) :
    Commute f (pos g) := h.sub_right (Algebra.commutes (aug g) _).symm

theorem exp_add {f g : Series R α b} (h : Commute f g) :
    exp (f+g) = exp f * exp g := by
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, trunc_exp, trunc_exp, trunc_exp, map_add,
      exp_eq_nilpotent_exp_pos, exp_eq_nilpotent_exp_pos,
      exp_eq_nilpotent_exp_pos, map_add]
  exact IsNilpotent.exp_add_of_commute
    (commute_pos (commute_pos (h.symm.map (trunc hn))).symm)
    (nilpotent_pos _) (nilpotent_pos _)

@[simp] theorem inverse_exp (f : Series R α b) :
    Ring.inverse (exp f) = exp (-f) := by
  refine left_inv_eq_right_inv
    (Ring.inverse_mul_cancel _ (isUnit_of_aug_one (aug_exp f))) ?_
  rw [← exp_add (Commute.refl f).neg_right, add_neg_cancel, exp_zero]

@[simp] theorem exp_apply_singleton (f : Series R α b) (i : α) :
    exp f [i] = f [i] := by
  rw [exp, univariate_apply]
  simp [Finset.sum_range_succ, pos_eq]

omit [Algebra ℚ R] in
theorem X_pow (i : α) (n : ℕ) :
    (X i : Series R α b)^n = W (List.replicate n i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ih, List.replicate_succ, W_cons]

omit [Algebra ℚ R] in
theorem univariate_smul_X_apply [DecidableEq α]
    (a : ℕ → R) (r : R) (i : α) (l : List α) :
    univariate a (r • X i : Series R α b) l =
      if List.replicate l.length i = l ∧ b.Allows l.length then
        a l.length * r^l.length
      else 0 := by
  rw [univariate_apply, pos_of_aug_zero (by simp), sum_apply,
      Finset.sum_eq_single_of_mem l.length (by simp)]
  · simp [smul_pow, X_pow]
  · intro j _ hj
    have : List.replicate j i ≠ l := by rintro rfl; simp at hj
    simp [smul_pow, X_pow, this]

end OAI.NumberTheory.Transcendence.Curves.Series
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Words
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Letter operations on series

Restriction (`Series.relabel`) to an alphabet mapping into the given one;
homogeneous series supported in degree one; cancellation computing
the inverse of a shuffle solution.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α β γ R S : Type*} {b c : Bound}

namespace Series

section Relabel

variable [CommSemiring R] (i : β → α)

theorem relabel_apply_aux (f : Series R α b) (l : List β) :
    (of (fun w => f (w.map i)) : Series R β b) l = f (l.map i) := by
  by_cases h : b.Allows l.length
  · rw [of_apply _ h]
  · rw [apply_long _ h, apply_long _ (by simpa)]

def relabel : Series R α b →ₐ[R] Series R β b where
  toFun f := of (fun w => f (w.map i))
  map_one' := by ext l h; simp [one_apply, h]
  map_zero' := by ext l h; simp [h]
  map_add' := by intros; ext l h; simp [h]
  map_mul' f g := by
    refine ext fun l hl => ?_
    rw [of_apply _ hl, mul_apply _ _ hl, mul_apply _ _ (by simpa)]
    simp only [sum_splits, List.length_map, relabel_apply_aux, List.map_take, List.map_drop]
  commutes' := by intro; ext l h; simp [h]

@[simp] theorem relabel_apply (f : Series R α b) (l : List β) :
    relabel i f l = f (l.map i) :=
  relabel_apply_aux ..

@[simp] theorem aug_relabel (f : Series R α b) :
    aug (relabel i f) = aug f :=
  relabel_apply _ _ []

@[simp] theorem relabel_id (f : Series R α b) :
    relabel id f = f := ext fun _ _ => by simp

@[simp] theorem trunc_relabel (h : c ≤ b) (f : Series R α b) :
    trunc h (relabel i f) = relabel i (trunc h f) :=
  ext fun _ hl => by simp [hl]

@[simp] theorem map_relabel [CommSemiring S] (φ : R →+* S) (f : Series R α b) :
    map φ (relabel i f) = relabel i (map φ f) :=
  ext fun _ _ => by simp

@[simp] theorem relabel_const (r : R) :
    relabel i (const r) = (const r : Series R β b) :=
  ext fun _ _ => by simp [const_apply]

end Relabel

section

variable [CommRing R] (i : β → α) (f : Series R α b)

@[simp] theorem relabel_antipode :
    relabel i (antipode f) = antipode (relabel i f) :=
  ext fun _ _ => by simp

@[simp] theorem relabel_pos :
    relabel i (pos f) = pos (relabel i f) := by simp [pos_eq]

@[simp] theorem relabel_univariate (a : ℕ → R) :
    relabel i (univariate a f) = univariate a (relabel i f) := by
  refine ext fun l hl => ?_
  rw [relabel_apply, univariate_apply, univariate_apply, ← relabel_apply]
  simp

@[simp] theorem relabel_exp [Algebra ℚ R] :
    relabel i (exp f) = exp (relabel i f) :=
  relabel_univariate ..

end

section

variable [CommSemiring R]

/-- Series supported on singletons. -/
def letters (a : α → R) : Series R α b :=
  of fun
  | [j] => a j
  | _ => 0

variable (a : α → R)

@[simp] theorem letters_nil :
    (letters a : Series R α b) [] = 0 := by simp [letters]

@[simp] theorem aug_letters :
    aug (letters a : Series R α b) = 0 := letters_nil a

@[simp] theorem letters_singleton (j : α) (h : b.Allows 1) :
    (letters a : Series R α b) [j] = a j :=
  of_apply _ h

theorem letters_eq_zero {l : List α} (hl : l.length ≠ 1) :
    (letters a : Series R α b) l = 0 := by
  by_cases h : b.Allows l.length
  · rw [letters, of_apply _ h]
    split
    · exact (hl rfl).elim
    · rfl
  · exact apply_long _ h

@[simp] theorem letters_cons_cons (i j : α) (l : List α) :
    (letters a : Series R α b) (i :: j :: l) = 0 :=
  letters_eq_zero a (by simp)

@[simp] theorem relabel_letters (i : β → α) :
    relabel i (letters a) = (letters (a ∘ i) : Series R β b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all

@[simp] theorem trunc_letters (h : c ≤ b) :
    trunc h (letters a) = (letters a : Series R α c) := trunc_of ..

@[simp] theorem map_letters [CommSemiring S] (φ : R →+* S) :
    map φ (letters a) = (letters (φ ∘ a) : Series S α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all

theorem letters_mul (f : Series R α b) (j : α) (l : List α)
    (hl : b.Allows (l.length+1)) :
    (letters a * f : Series R α b) (j :: l) = a j * f l := by
  have : b.Allows 1 := hl.mono (by omega)
  rw [mul_apply _ _ hl, sum_splits_cons]
  dsimp
  cases l with
  | nil => simp [this]
  | cons => rw [sum_splits_cons]; simp [this]

@[simp] theorem letters_zero :
    letters (fun _ => 0) = (0 : Series R α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all

theorem letters_smul (r : R) :
    letters (fun i => r * a i) = r • (letters a : Series R α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all

@[simp] theorem letters_pi_single [DecidableEq α] (j : α) :
    letters (Pi.single j 1) = (X j : Series R α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all [Pi.single_apply, X_apply, eq_comm]

theorem mul_singleton (f g : Series R α b) (j : α) :
    (f * g) [j] = aug f * g [j] + f [j] * aug g := by
  by_cases h : b.Allows [j].length
  · rw [mul_apply _ _ h, sum_splits_cons]; simp [aug_apply]
  · simp [apply_long _ h]

end

end Series

section

open Series

variable [CommRing R]

def shuffleAlternating (f : List α → R) (u l : List α) : R :=
  ∑ p ∈ splits l, (-1) ^ p.1.length * shuffleSum f (p.1.reverse ++ u) p.2

theorem alt_cons (f : List α → R) (u : List α) (b : α) (l : List α) :
    shuffleAlternating f u (b :: l) =
      shuffleSum f u (b :: l) - shuffleAlternating f (b :: u) l := by
  rw [shuffleAlternating, sum_splits_cons, shuffleAlternating]
  simp [pow_succ, sub_eq_add_neg]

theorem alt_left (f : List α → R) (a : α) (u l : List α) :
    shuffleAlternating f (a :: u) l = shuffleSum (fun v => f (a :: v)) u l := by
  induction l generalizing a u with
  | nil => simp [shuffleAlternating]
  | cons _ _ ih => rw [alt_cons, ih, shuffleSum_cons_cons, add_sub_cancel_right]

theorem alt_nil (f : List α → R) (a : α) (l : List α) :
    shuffleAlternating f [] (a :: l) = 0 := by
  rw [alt_cons, alt_left]
  simp

namespace IsShuffle

variable {f : Words R α} (h : IsShuffle f)
include h

theorem aug : Series.aug f = 1 := h.nil

theorem isUnit : IsUnit f := Series.isUnit_iff.mpr (by rw [h.aug]; exact isUnit_one)

theorem antipode_mul : antipode f * f = 1 := by
  refine ext fun l hl => ?_
  cases l with
  | nil => simp [h.nil]
  | cons a l =>
    rw [mul_apply _ _ hl]
    simpa [one_apply, shuffleAlternating, h.shuffle, mul_assoc] using alt_nil f a l

theorem inverse_eq_antipode : Ring.inverse f = antipode f :=
  h.isUnit.mul_right_cancel (by rw [h.antipode_mul, Ring.inverse_mul_cancel _ h.isUnit])

end IsShuffle

end

end OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α R : Type*} {b : Bound} [CommRing R] [Algebra ℚ R]

/-- The polynomial path `t ↦ exp (t • f)`. -/
def expPoly (f : Series R α b) : Series (Polynomial R) α b :=
  exp ((Polynomial.X : Polynomial R) • map Polynomial.C f)

omit [Algebra ℚ R] in
theorem eval_map_C (f : Series R α b) (t : R) :
    map (Polynomial.evalRingHom t) (map Polynomial.C f) = f :=
  ext fun _ _ => by simp

@[simp] theorem eval_expPoly (f : Series R α b) (t : R) :
    map (Polynomial.evalRingHom t) (expPoly f) = exp (t • f) := by
  rw [expPoly, map_exp, map_smul_coeff, eval_map_C]
  simp

theorem eval_expPoly_apply (f : Series R α b) (l : List α) (t : R) :
    (expPoly f l).eval t = exp (t • f) l := by
  rw [← eval_expPoly f t, map_apply]
  rfl

end OAI.NumberTheory.Transcendence.Curves.Series
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TWordsTopology
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

instance instContinuousConstSMul [SMul S R] [ContinuousConstSMul S R] :
    ContinuousConstSMul S (Series R α b) where
  continuous_const_smul s := continuous_induced_rng.mpr (continuous_coeff.const_smul s)

end

instance instUniformSpace [UniformSpace R] : UniformSpace (Series R α b) :=
  UniformSpace.comap coeff inferInstance

instance instCompleteSpace [UniformSpace R] [CompleteSpace R] : CompleteSpace (Series R α b) := by
  apply IsUniformInducing.completeSpace
    (f := (coeff : Series R α b → _)) ⟨rfl⟩
  change IsComplete (Set.range (coeffEquiv : Series R α b ≃ _))
  rw [Set.range_eq_univ.mpr coeffEquiv.surjective]
  exact isClosed_univ.isComplete

end OAI.NumberTheory.Transcendence.Curves.Series
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_WordDeriv
attribute [-instance] _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instIsAnalyticCurveElemComplexPoleDomainOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.direct_refl _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.segPath_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_id _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_of_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_trans_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.trans_symm_trans
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Differential equations for word series
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Series

open Topology Filter

variable {α β : Type*} {b c : Bound}

theorem tendsto_iff {R T : Type*} [Zero R] [TopologicalSpace R]
    {f : T → Series R α b} {g : Series R α b} {p : Filter T} :
    Tendsto f p (𝓝 g) ↔ ∀ l, Tendsto (fun t => f t l) p (𝓝 (g l)) := by
  refine ⟨fun h l => ((continuous_get l).tendsto g).comp h, fun h => ?_⟩
  rw [coeffHomeomorph.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro w
  change Tendsto (fun t => (f t).coeff w) _ (𝓝 (g.coeff w))
  simpa only [coeff_eq] using h (w : List α)

section

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]

def HasCoeffDerivAt (f : K → Series ℂ α b) (f' : Series ℂ α b) (x : K) : Prop :=
  ∀ l, HasDerivAt (fun t => f t l) (f' l) x

variable {f g : K → Series ℂ α b} {f' g' : Series ℂ α b} {x : K}
namespace HasCoeffDerivAt

protected theorem mk (h : ∀ l : List α, b.Allows l.length →
    HasDerivAt (fun t => f t l) (f' l) x) :
    HasCoeffDerivAt f f' x := by
  intro l
  by_cases hl : b.Allows l.length
  · exact h _ hl
  · simp only [apply_long _ hl]
    exact hasDerivAt_const ..

theorem const (q : Series ℂ α b) (x : K) :
    HasCoeffDerivAt (fun _ => q) 0 x :=
  fun _ => by rw [zero_apply]; exact hasDerivAt_const ..

theorem mul (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt g g' x) :
    HasCoeffDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  refine .mk fun l hl => ?_
  simp only [add_apply, mul_apply _ _ hl, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun p _ => (h p.1).mul (k p.2))

theorem mul_const (h : HasCoeffDerivAt f f' x) (q : Series ℂ α b) :
    HasCoeffDerivAt (fun t => f t * q) (f' * q) x := by
  simpa using h.mul (.const q x)

theorem comp {a : K → ℂ} {a' : ℂ} {F : ℂ → Series ℂ α b}
    (h : HasCoeffDerivAt F f' (a x)) (ha : HasDerivAt a a' x) :
    HasCoeffDerivAt (fun t => F (a t)) (a' • f') x := by
  intro l
  rw [smul_apply]
  exact (h l).scomp x ha

theorem relabel (i : β → α) (h : HasCoeffDerivAt f f' x) :
    HasCoeffDerivAt (fun t => Series.relabel i (f t)) (Series.relabel i f') x := by
  intro l
  simp only [relabel_apply]
  exact h _

end HasCoeffDerivAt

end

theorem exp_deriv_zero {q : Series ℂ α b} (hq : aug q = 0) :
    HasCoeffDerivAt (fun t : ℂ => exp (t • q)) q 0 := by
  intro l
  simp only [exp, univariate_apply, map_smul, pos_of_aug_zero hq, smul_pow,
    sum_apply, smul_apply, smul_eq_mul]
  suffices H : q l = ∑ i ∈ Finset.range (l.length+1),
      algebraMap ℚ ℂ (i.factorial : ℚ)⁻¹ * ((i * (0 : ℂ) ^ (i-1)) * (q ^ i) l) by
    exact H.symm ▸ HasDerivAt.fun_sum
      (fun i _ => ((hasDerivAt_pow i (0 : ℂ)).mul_const _).const_mul _)
  cases l with
  | nil => simp [← aug_apply, hq]
  | cons a l =>
    rw [Finset.sum_eq_single_of_mem 1 (by simp)]
    · simp
    · intro i _ hi
      by_cases h : i = 0
      · simp [h]
      · simp [zero_pow (show i-1 ≠ 0 by omega)]

theorem exp_add_smul (q : Series ℂ α b) (s t : ℂ) :
    exp ((s + t) • q) = exp (s • q) * exp (t • q) := by
  rw [add_smul]
  exact exp_add (((Commute.refl q).smul_left _).smul_right _)

theorem exp_deriv {q : Series ℂ α b} (hq : aug q = 0) (z : ℂ) :
    HasCoeffDerivAt (fun t => exp (t • q)) (q * exp (z • q)) z := by
  have h : HasCoeffDerivAt (fun t => exp (t • q)) q ((fun t => t - z) z) := by
    simpa using exp_deriv_zero hq
  simpa only [one_smul, ← exp_add_smul, sub_add_cancel] using
    (h.comp (a := fun t => t-z) ((hasDerivAt_id' z).sub_const z)).mul_const (exp (z • q))

section

variable {K : Type*} [RCLike K] [NormedAlgebra K ℂ]
  {f g : K → Series ℂ α b} {s : Set K} {x : K}

theorem coeff_unique
    (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s) (he : f x = g x)
    (h : ∀ l : List α, b.Allows l.length →
      (∀ z ∈ s, ∀ w : List α, w.length < l.length → f z w = g z w) →
      ∀ z ∈ s, ∃ d, HasDerivAt (fun t => f t l) d z ∧ HasDerivAt (fun t => g t l) d z) :
    s.EqOn f g := by
  suffices ∀ l : List α, b.Allows l.length → ∀ z ∈ s, f z l = g z l from
    fun _ hz => ext fun _ hl => this _ hl _ hz
  intro l
  induction l using WellFounded.induction (measure (fun l : List α => l.length)).wf with
  | h l ih =>
    intro hl
    specialize h l hl (fun z hz w hw => ih w hw (hl.mono hw.le) z hz)
    choose d hf hg using h
    exact fun _ hz => hs.eqOn_of_deriv_eq hc
      (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hf z hz).deriv.trans (hg z hz).deriv.symm) hx (by rw [he]) hz

end

section

variable {R : Type*} [CommSemiring R] {a u v : Series R α b} {l : List α}

theorem left_mul_congr_short (ha : aug a = 0) (hl : b.Allows l.length)
    (he : ∀ w : List α, w.length < l.length → u w = v w) :
    (a * u) l = (a * v) l := by
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ h
  simp only [mem_splits] at h
  subst l
  cases p with
  | nil => simp [← aug_apply, ha]
  | cons => dsimp; rw [he _ (by simp)]

theorem right_mul_congr_short (ha : aug a = 0) (hl : b.Allows l.length)
    (he : ∀ w : List α, w.length < l.length → u w = v w) :
    (u * a) l = (v * a) l := by
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ h
  simp only [mem_splits] at h
  subst l
  cases q with
  | nil => simp [← aug_apply, ha]
  | cons => dsimp; rw [he _ (by simp)]

end

theorem ode_unique {K : Type*} [RCLike K] [NormedAlgebra K ℂ]
    {f g : K → Series ℂ α b} {s : Set K} {x : K}
    (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s) (he : f x = g x)
    (a : K → Series ℂ α b) (ha : ∀ z ∈ s, aug (a z) = 0)
    (hf : ∀ z ∈ s, HasCoeffDerivAt f (a z * f z) z)
    (hg : ∀ z ∈ s, HasCoeffDerivAt g (a z * g z) z) :
    s.EqOn f g := by
  refine coeff_unique hs hc hx he fun l hl h z hz => ⟨_, hf z hz l, ?_⟩
  rw [left_mul_congr_short (ha z hz) hl (h z hz)]
  exact hg z hz l

end Series

open Series Analytic

section

variable {C α : Type*} [TopologicalSpace C] [Plots C] [IsAnalyticCurve C]
  {b : Bound} {s : Set ℂ}

-- A horizontal section on s gives a formula for holonomy along paths in s.

variable {p : ℂ → C} (hp : ∀ z ∈ s, HolAt p z)

def plotMap : C(s, C) :=
  ⟨fun z => p z, continuous_iff_continuousAt.mpr fun z =>
    (hp _ z.prop).continuousAt.comp continuous_subtype_val.continuousAt⟩

end

end OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Curves
namespace Series

open Analytic Topology Filter Set

theorem primitive {s : Set ℂ} (hs : IsOpen s) [SimplyConnectedSpace s]
    {x : ℂ} (hx : x ∈ s) (y : ℂ) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g s) :
    ∃ f : ℂ → ℂ, f x = y ∧ ∀ z ∈ s, HasDerivAt f (g z) z := by
  have := IsAnalyticCurve.of_isOpen hs
  have h : ∀ z : s, HolAt (fun w : s => g w) z :=
    fun z => (holAt_iff.mpr (hg z z.prop)).comp regAt_subtype_val
  let ω := OneForm.mul _ h (OneForm.d Subtype.val (fun _ => regAt_subtype_val))
  obtain ⟨f, hf, he⟩ := exists_primitive (⟨x, hx⟩ : s) ω (by
    intro γ; rw [Subsingleton.elim γ (.refl _)]; simp)
  classical
  let p (z : ℂ) : s := if h : z ∈ s then ⟨z, h⟩ else ⟨x, hx⟩
  refine ⟨fun z => f (p z) - f (p x) + y, by simp, fun z hz => ?_⟩
  have pe : Subtype.val ∘ p =ᶠ[𝓝 z] id := (hs.eventually_mem hz).mono (by
    intro t ht; simp [p, ht])

  have hp : HolAt p z := regAt_subtype.mpr (holAt_iff.mpr (analyticAt_id.congr pe.symm))
  have e : deriv (f ∘ p) z = g z := by
    rw [← OneForm.d_eval f hf hp, he]
    unfold ω
    rw [OneForm.mul_eval, OneForm.d_eval _ _ hp, pe.deriv_eq]
    simp [p, hz]
  rw [← e]
  exact ((((hf _).comp hp).analyticAt.differentiableAt.hasDerivAt).sub_const _).add_const _

theorem analytic_ext_except {s : Set ℂ} {x : ℂ} {f g : ℂ → ℂ}
    (hs : IsOpen s) (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s)
    (h : ∀ z ∈ s, z ≠ x → f z = g z) :
    ∀ z ∈ s, f z = g z := by
  intro z hz
  obtain rfl | hx := eq_or_ne z x
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (show f =ᶠ[𝓝[≠] z] g by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hz),
          self_mem_nhdsWithin] with w hw hne using h w hw hne)
  · exact h z hz hx

variable {α : Type*}

/-- Solve triangular constraints by recursion. `step i f` chooses `y`
which solves the constraint at step `i` given any sequence coinciding with
`f` in earlier steps. -/
theorem solve_triangular {ι : Type*} {r : ι → ι → Prop} (hr : WellFounded r)
    {M : ι → Type*} (init : ∀ i, M i)
    (P : (i : ι) → (∀ j, M j) → M i → Prop)
    (step : ∀ i (f : ∀ j, M j), ∃ y, ∀ g : ∀ j, M j, (∀ j, r j i → g j = f j) → P i g y) :
    ∃ f : ∀ i, M i, ∀ i, P i f (f i) := by
  classical
  choose ψ h using step
  let step' i (F : ∀ j, r j i → M j) := ψ i (fun j => if h : r j i then F j h else init j)
  refine ⟨hr.fix step', fun i => ?_⟩
  rw [hr.fix_eq step' i]
  exact h _ _ _ (fun _ hj => by rw [dite_eq_left hj])

structure IsLogGauge (s : Set ℂ) (x : ℂ) (A G : ℂ → Words ℂ α) : Prop where
  analytic (l) : AnalyticOnNhd ℂ (fun z => G z l) s
  center : G x = 1
  eqn (z : ℂ) (hz : z ∈ s) (hne : z ≠ x) :
    HasCoeffDerivAt G ((z-x)⁻¹ • (A z * G z - G z * A x)) z

theorem analytic_mul {s : Set ℂ} {f g : ℂ → Words ℂ α}
    (hf : ∀ l, AnalyticOnNhd ℂ (fun z => f z l) s)
    (hg : ∀ l, AnalyticOnNhd ℂ (fun z => g z l) s)
    (l : List α) : AnalyticOnNhd ℂ (fun z => (f z * g z) l) s := by
  simp_rw [mul_apply _ _ (show Bound.top.Allows l.length by simp)]
  exact Finset.analyticOnNhd_fun_sum _ (fun _ _ => (hf _).mul (hg _))

variable {s : Set ℂ} {x : ℂ} {A G H : ℂ → Words ℂ α}

theorem rhs_congr {F H A R : Words ℂ α} (ha : aug A = 0) (hr : aug R = 0)
    (d : ℂ) (l : List α) (he : ∀ w : List α, w.length < l.length → F w = H w) :
    (d • (A * F - F * R)) l = (d • (A * H - H * R)) l := by
  simp only [smul_apply, sub_apply]
  rw [left_mul_congr_short ha (by simp) he, right_mul_congr_short hr (by simp) he]

theorem IsLogGauge.unique (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s)
    (ha : ∀ z ∈ s, _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug (A z) = 0)
    (hG : IsLogGauge s x A G) (hH : IsLogGauge s x A H) : EqOn G H s := by
  refine coeff_unique hs hc hx (hG.center.trans hH.center.symm) ?_
  intro l _ hh z hz
  refine ⟨_, ((hG.analytic l) z hz).differentiableAt.hasDerivAt, ?_⟩
  have e := analytic_ext_except (x := x) hs (hG.analytic l).deriv (hH.analytic l).deriv
    (fun w hw hn => by
      rw [(hG.eqn w hw hn l).deriv, (hH.eqn w hw hn l).deriv]
      exact rhs_congr (ha w hw) (ha x hx) _ _ (hh w hw)) z hz
  rw [e]
  exact (hH.analytic l z hz).differentiableAt.hasDerivAt

theorem IsLogGauge.aug (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s)
    (ha : ∀ z ∈ s, Series.aug (A z) = 0)
    (hG : IsLogGauge s x A G) (z : ℂ) (hz : z ∈ s) :
    Series.aug (G z) = 1 := by
  have h : ∀ w ∈ s, deriv (fun u => G u []) w = 0 :=
    analytic_ext_except (x := x) hs (hG.analytic []).deriv analyticOnNhd_const
      (fun w hw hn => by rw [(hG.eqn w hw hn []).deriv]; simp [← aug_apply, ha w hw, ha x hx])
  simpa [hG.center, aug_apply] using hs.is_const_of_deriv_eq_zero hc
    (hG.analytic []).differentiableOn (fun _ => h _) hz hx

theorem exists_log_gauge (hs : IsOpen s) [SimplyConnectedSpace s] (hx : x ∈ s)
    (ha : ∀ z ∈ s, aug (A z) = 0)
    (hA : ∀ l, AnalyticOnNhd ℂ (fun z => A z l) s) :
    ∃ G, IsLogGauge s x A G := by
  let c (l : List α) := (1 : Words ℂ α) l
  let M l := { f : ℂ → ℂ // AnalyticOnNhd ℂ f s ∧ f x = c l }
  let G (f : ∀ l, M l) (z) : Words ℂ α := of (fun l => (f l).val z)
  have val f z l : G f z l = (f l).val z := of_apply _ (by simp)
  have center f : G f x = 1 := ext fun _ _ => (val ..).trans (f _).prop.2
  have an f l : AnalyticOnNhd ℂ (fun z => G f z l) s := by
    simp_rw [val]
    exact (f l).prop.1
  let P l (f : ∀ l, M l) (y : M l) : Prop :=
    ∀ z ∈ s, z ≠ x → HasDerivAt y.val
      (((z-x)⁻¹ • (A z * G f z - G f z * A x)) l) z
  suffices ∃ f, ∀ l, P l f (f l) by
    obtain ⟨f, hf⟩ := this
    refine ⟨G f, an f, center f, fun z hz hn l => ?_⟩
    simp_rw [val]
    exact hf l z hz hn
  refine solve_triangular (M := M) (measure List.length).wf
    (fun l => ⟨fun _ => c l, analyticOnNhd_const, rfl⟩) P ?_
  intro l f
  let N z := (A z * G f z - G f z * A x) l
  have anN : AnalyticOnNhd ℂ N s := by
    unfold N
    simp_rw [sub_apply]
    exact (analytic_mul hA (an f) l).sub
      (analytic_mul (an f) (g := fun _ => A x) (fun _ => analyticOnNhd_const) l)
  have N0 : N x = 0 := by simp [N, center]
  have anD : AnalyticOnNhd ℂ (dslope N x) s :=
    ((Complex.differentiableOn_dslope (hs.mem_nhds hx)).mpr anN.differentiableOn).analyticOnNhd hs
  obtain ⟨y, hy, dy⟩ := primitive hs hx (c l) anD
  have any : AnalyticOnNhd ℂ y s :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (dy z hz).differentiableAt.differentiableWithinAt) hs
  refine ⟨⟨y, any, hy⟩, fun g hg z hz hn => ?_⟩
  have he w (hw : w.length < l.length) : G g z w = G f z w := by
    rw [val, val, hg w hw]
  rw [rhs_congr (ha z hz) (ha x hx) _ _ he, smul_apply, smul_eq_mul]
  specialize dy z hz
  rw [dslope_of_ne _ hn, slope_def_field, N0, sub_zero, div_eq_inv_mul] at dy
  exact dy

section

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ] {b : Bound}

/-- Undo a logarithmic gauge transformation. -/
theorem HasCoeffDerivAt.frame {z : K} {G : K → Series ℂ α b} {w : K → ℂ} {d : ℂ}
    {Q R : Series ℂ α b} (hR : aug R = 0)
    (hw : HasDerivAt w d z)
    (h : HasCoeffDerivAt G (Q * G z - d • (G z * R)) z) :
    HasCoeffDerivAt (fun t => G t * exp (w t • R))
      (Q * (G z * exp (w z • R))) z := by
  simpa only [sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, sub_add_cancel]
    using h.mul ((exp_deriv hR (w z)).comp (a := w) hw)

end

end Series
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_PoleGauge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tangential holonomy on a punctured line, I: gauge solution at a finite endpoint

Alphabet: the finite poles `p i`; forms `dlog(z-p i)`. For `x` an arbitrary
center, take the star domain obtained by cutting the plane from every finite
pole (other than `x`) out along the ray away from `x`. On it take the holomorphic
gauge `G`, normalized to `1` at `x`, reducing the KZ system to `R dlog(z-x)`
with `R = X i` if `x = p i` and zero if `x` is ordinary. The resulting frame
`F(z, w) = G(z) * exp(w • R)` will describe transport from the endpoint
`(x, d)`, for `w` a logarithm of `(z-x)/d`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Tangent

open Set Series Topology Filter

variable {α : Type} (p : α ↪ ℂ)

variable (x : ℂ)

theorem ordinary_of_slit {z} (hz : z ∈ slit p x) (hne : z ≠ x) :
    z ∈ poleDomain p := by
  rintro ⟨i, rfl⟩
  exact sub_ne_zero_of_slit p x hz i hne.symm (by simp)

theorem slit_subset (hx : x ∈ poleDomain p) : slit p x ⊆ poleDomain p := by
  intro z hz
  obtain rfl | he := eq_or_ne z x
  · exact hx
  · exact ordinary_of_slit p x hz he

end OAI.NumberTheory.Transcendence.Curves.Tangent

namespace OAI.NumberTheory.Transcendence.Curves

namespace Tangent

open Set Series

variable {α : Type} (p : α ↪ ℂ) (x : Endpoint ℂ)

/-- An ordinary point of comparison with the endpoint, in the slit domain.
At a pole endpoint we use a logarithmic coordinate `w`. -/
structure Anchor where
  z : poleDomain p
  w : ℂ
  slit_mem : (z : ℂ) ∈ slit p x.1
  log_eq : x.1 ∈ poleDomain p ∨ (z : ℂ) - x.1 = Complex.exp w * x.2

def Anchor.ordinary (hx : x.1 ∈ poleDomain p) : Anchor p x :=
  ⟨⟨_, hx⟩, 0, mem_slit p x.1, .inl hx⟩

def Anchor.ofLog (z w : ℂ)
    (hz : z ∈ slit p x.1) (he : z - x.1 = Complex.exp w * x.2) :
    Anchor p x :=
  ⟨⟨z, ordinary_of_slit p x.1 hz (sub_ne_zero.mp (by rw [he]; simp))⟩, w, hz, .inr he⟩

def rayMap : C(logDomain p x, poleDomain p) where
  toFun w := ⟨ray x w, ordinary_of_slit p x.1 w.prop (ray_ne x w)⟩
  continuous_toFun := by fun_prop

variable [Finite α]

instance instNonemptyAnchor : Nonempty (Anchor p x) := by
  obtain ⟨w, hw⟩ := (connected_logDomain p x).nonempty
  exact ⟨Anchor.ofLog p x _ _ hw (ray_sub x w)⟩

end Tangent
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}

/-! ## Quantitative geometry -/

/-! ## Localization packet -/

section
variable {M : Type*}

/-- Auxiliary condition on varying norms `N` on a set `K`: ability to
extend any value by a polynomial with mild norm cost, despite
possible bad conditioning of the coordinates. For constant norms,
automatic with `B ≥ 1`. -/
structure Extends [AddCommGroup M] [Module ℂ M] (K : Set (U A))
    (N : U A → Seminorm ℂ M) (n : ℕ) (B : ℝ) : Prop where
  sep {y} : y ∈ K → ∀ m : M, N y m = 0 → m = 0
  poly {y} : y ∈ K → ∀ m : M, ∃ P : ℂ → M,
    Poly n P ∧ P y = m ∧ ∀ z ∈ K, N z (P z) ≤ B * N y m

end

/-- On a sheet local system one can separate points above a given
base point by holomorphic functions of polynomial growth (bounded
at the finite punctures). -/
def SeparatorClaim.{u} : Prop :=
  ∀ {A : Finset ℂ} {S : U A → Type u}
    (T : ∀ {x y}, πpath x y → S x ≃ S y),
    (∀ x, T (.refl x) = .refl _) →
    (∀ {x y z} (p : πpath x y) (q : πpath y z), T (p.trans q) = (T p).trans (T q)) →
    ∀ (x : U A) (s : S x), ∃ F : ∀ y, S y → ℂ,
      F x s = 1 ∧ (∀ i, i ≠ s → F x i = 0) ∧
      (∀ y i, AnalyticAt ℂ (fun z => F _ (T (direct y (toU A z)) i)) (y : ℂ)) ∧
      ∃ (d : ℕ) (B : ℝ), 0 < B ∧ ∀ y i, ‖F y i‖ ≤ B * (1 + ‖(y : ℂ)‖) ^ d

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_CarrierSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polygonal paths and carriers

`Link` presents polygonal paths (at the level of path classes) with
constraints on interior vertices and edges. One may also use
`polygon` applied to a vector of vertices.

`Carrier` is an alphabet of generators for the fundamental group
of a punctured line, with cardinality estimate, convex radius
property (every edge, using fixed spokes, closes up to an element
of the alphabet), and simple polygonal representatives.

`CarrierClaim` states existence; proof in `Localization.Carrier`.
Includes corollaries for short paths, finite and with cardinality bound.
-/

noncomputable section

open Set Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}
variable {x y z : U A} {p : πpath x y} {n m : ℕ}

/-! ## Words -/

section

variable {X : Type*} [TopologicalSpace X] {a : X}
variable {L : Finset (πpath a a)} {p q : πpath a a}

open Classical in
/-- Products of exactly n letters. -/
def words (L : Finset (πpath a a)) : ℕ → Finset (πpath a a)
| 0 => {refl a}
| n + 1 => (words L n ×ˢ L).image (fun t => t.1.trans t.2)

@[simp] lemma mem_words_zero : p ∈ words L 0 ↔ p = refl a := by simp [words]

end

/-! ## Rebasing -/

section

variable {X : Type*} [TopologicalSpace X] {b x y z : X}
variable (j : ∀ x, πpath b x)

/-- Close to a based loop using chosen spokes. -/
def rebase (p : πpath x y) : πpath b b :=
  (j x).trans (p.trans (j y).symm)

@[simp] lemma rebase_refl (x : X) : rebase j (refl x) = refl b := by simp [rebase]

end

/-! ## Carrier -/

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Patching
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Patching curves by a pair of projections

A pair of principal opens covering the curve can be chosen via projections,
i.e., each is given as a cover of a punctured line. We give an explicit
equalizer diagram for functions and forms and package overlap algebras for
convenient use avoiding instance diamonds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

namespace Projection

/-- Covering by two projections with overlap algebra. Kept abstract to avoid diamonds. -/
structure Pair (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  P : Projection k A
  Q : Projection k A
  coprime : IsCoprime P.s Q.s
  R : Type
  [ring : CommRing R]
  [base : Algebra k R]
  [alg : Algebra A R]
  [left : Algebra P.B R]
  [right : Algebra Q.B R]
  [tower : IsScalarTower k A R]
  [towerLeft : IsScalarTower A P.B R]
  [towerRight : IsScalarTower A Q.B R]
  [locLeft : IsLocalization.Away (algebraMap A P.B Q.s) R]
  [locRight : IsLocalization.Away (algebraMap A Q.B P.s) R]

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
lemma exists_pair (P Q : Projection k A) (h : IsCoprime P.s Q.s) :
    ∃ T : Pair k A, T.P = P ∧ T.Q = Q :=
  ⟨{ P := P
     Q := Q
     coprime := h
     R := P.B ⊗[A] Q.B
     tower := IsScalarTower.to₁₂₄ k A P.B _
     locLeft := by
       simpa only [Algebra.algebraMapSubmonoid_powers] using
         IsLocalization.tensor (S := P.B) Q.B (Submonoid.powers Q.s)
     locRight := by
       simpa only [Algebra.algebraMapSubmonoid_powers] using
         IsLocalization.tensorRight (S := Q.B) P.B (Submonoid.powers P.s) },
    rfl, rfl⟩

namespace Pair

attribute [instance] ring base alg left right tower towerLeft towerRight locLeft locRight

variable (T : Pair k A)

instance instIsScalarTowerCarrierBPR : IsScalarTower k T.P.B T.R := IsScalarTower.to₁₃₄ k A _ _
instance instIsScalarTowerCarrierBQR : IsScalarTower k T.Q.B T.R := IsScalarTower.to₁₃₄ k A _ _

instance instAwayHMulSQPR : IsLocalization.Away (T.Q.s * T.P.s) T.R :=
  IsLocalization.Away.mul T.P.B _ _ _

open Submonoid

end Pair
end Projection

open TensorProduct

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalRel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Curves

/-! ## Finite étale algebras -/

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y z : Sol ι A} {x' y' z' : Sol ι' A}

namespace FinEt

def of (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B] [Module.Finite A B] :
    FinEt k A :=
  letI := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  { carrier := B
    tower := IsScalarTower.of_algebraMap_eq (fun _ => rfl) }

end FinEt

/-! ## Conjugate profinite paths -/

end Curves

/-! ## Algebraic endpoints -/

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Scheme_ComponentSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cutting out path components by idempotents -/

section

namespace OAI.NumberTheory.Transcendence.Curves

class CurveComponents : Prop where
  cut {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {A : Type} [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι : k →+* ℂ} (x : Sol ι A) :
    ∃ r : A, IsIdempotentElem r ∧ ∀ y : Sol ι A, y r ≠ 0 ↔ Joined x y

end OAI.NumberTheory.Transcendence.Curves
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalExists
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Existence of matched paths

Profinite path transport constraints into finite fibers are clopen.
By compactness, to find a profinite path satisfying a tensor-stable
family of constraints, it suffices to check that each pair of points
to match is joined. For curves (`CurveComponents`) this in turn can
be tested on geometric idempotents.

In particular we prove existence of Galois conjugate profinite paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct Set Filter Topology

/-! ## Points on tensor products -/

namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

namespace FinEt

abbrev tensor (B D : FinEt k A) : FinEt k A where
  carrier := B ⊗[A] D
  etale := Algebra.Etale.comp A B _

end FinEt

/-! ## Testing components -/

variable [CurveComponents]

omit [CurveComponents] in
abbrev FinEt.trivial (k A : Type) [Field k] [CommRing A] [Algebra k A] : FinEt k A where
  carrier := A

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Riemann
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Riemann existence on smooth affine curves

Over algebraically closed k with an embedding in ℂ. The input here is
Riemann existence on punctured lines. We descend from principal opens
finite étale over punctured lines. For essential surjectivity we form
the ring of global functions on the topological space with algebraic
charts, checking localization using full faithfulness.
-/

section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {s : k →+* ℂ}
  {L : Line k}

namespace FinEt

/-- Compose with a finite model over the line. -/
@[implicit_reducible] def asCover (D : Cover L) (B : FinEt k D) : Cover L :=
  letI := ((algebraMap D B).comp (algebraMap L.R D)).toAlgebra
  have : IsScalarTower L.R D B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := ((algebraMap L.R B).comp (algebraMap (Polynomial k) L.R)).toAlgebra
  { carrier := B
    towerPoly := IsScalarTower.of_algebraMap_eq fun _ => rfl
    tower := IsScalarTower.to₁₂₄ k L.R D B
    finite := .trans D _
    etale := .comp _ D _ }

def coverMap (D : Cover L) (B : FinEt k D) : D →ₐ[L.R] B.asCover D where
  __ := algebraMap D B
  commutes' _ := rfl

end FinEt

variable {Y : Type} [TopologicalSpace Y]

namespace FinEt

@[implicit_reducible] def ofCover {B D : Cover L} (f : B →ₐ[L.R] D) : FinEt k B :=
  letI := f.toAlgebra
  have : IsScalarTower L.R B D := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  { carrier := D
    tower := IsScalarTower.to₁₃₄ k L.R B D
    etale := .of_restrictScalars L.R _ _
    finite := .of_restrictScalars_finite L.R _ _ }

end FinEt

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Perfect
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First comparison on affine curves

Reduction to the cover case by explicit patching on two principal opens.
There are separate injectivity and surjectivity arguments in that order;
this enables using injectivity for the overlap when proving surjectivity.
-/

noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

namespace PerfectProof

section Paths

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

def pull (f : C(X, Y)) (e : f x = y) : LoopChar y →ₗ[ℂ] LoopChar x where
  toFun v := LoopChar.mk (fun γ => v ((γ.map f).cast e.symm e.symm)) (by
    subst y
    rintro ⟨γ⟩ ⟨δ⟩
    exact (LoopChar.pull f v).trans (.mk γ) (.mk δ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pull_comp (f : C(X, Y)) (g : C(Y, Z)) (h : C(X, Z))
    (ef : f x = y) (eg : g y = z) (eh : h x = z)
    (comm : ∀ a, g (f a) = h a) (v : LoopChar z) :
    pull f ef (pull g eg v) = pull h eh v := by
  subst y z
  ext γ
  obtain ⟨p⟩ := γ
  exact congrArg (fun q => v (.mk q)) (Path.ext (funext fun i => comm (p i)))

def pullEquiv (f : X ≃ₜ Y) (x : X) : LoopChar (f x) ≃ₗ[ℂ] LoopChar x where
  __ := pull ⟨_, f.continuous⟩ (show f x = f x from rfl)
  invFun := pull ⟨_, f.symm.continuous⟩ (f.symm_apply_apply x)
  left_inv v := by
    refine (pull_comp ⟨_, f.symm.continuous⟩ ⟨_, f.continuous⟩ (.id _)
      (f.symm_apply_apply x) rfl rfl f.apply_symm_apply v).trans ?_
    ext γ; obtain ⟨_⟩ := γ; rfl
  right_inv v := by
    refine (pull_comp ⟨_, f.continuous⟩ ⟨_, f.symm.continuous⟩ (.id _)
      (x := x) rfl (f.symm_apply_apply x) rfl f.symm_apply_apply v).trans ?_
    ext γ; obtain ⟨_⟩ := γ; rfl

end Paths

attribute [local instance] analyticCurve

open HdR

end PerfectProof

open PerfectProof

attribute [local instance] analyticCurve

end OAI.NumberTheory.Transcendence.Curves
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_L_Cusp
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal cusp

By default the line algebra embeds in Laurent series at 0.
No `Algebra k k⸨X⸩` instance is pinned here;
in particular lemmas use `HahnSeries.C` for constants.
Avoid local instances specializing `L.R` to `k` here (this would
give a competing way to infer scalar multiplication on series).

Also defines the bounded-global-denominator predicate for Laurent series.
-/

section
noncomputable section

open scoped LaurentSeries Polynomial
open Module TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

/-- Canonical algebra of the formal punctured disk. -/
instance cuspAlgebra : Algebra L.R k⸨X⸩ :=
  let h : IsUnit (algebraMap k[X] k⸨X⸩ L.d) :=
    ((map_ne_zero_iff _ (Polynomial.algebraMap_hahnSeries_injective ℤ)).mpr L.ne).isUnit
  (IsLocalization.Away.lift L.d h).toAlgebra

end Line

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_Height
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short-twist height estimate

Proof of `DetCost` from `Cover.WindowKit`. Also assembly step for `Cover.LiftKit`
from `Cover.SpectralKit`, now that we have global frames.

This is an alternate implementation of Paper 1's adelic covolume-difference
argument (§R). It needs only elementary exact-sequence bounds for gauges,
and windows of fixed length depending on the puncture polynomial (not on the
cover). See `Division` etc for the local estimates. Proof sketch (ignoring errors):

* A a cover, T a regular splitting cover; W = spaces of sections,
  D = deg(d) + 1, B = 2D. Cost on W(n) is computed with n+1 jets.
  For short twists n ≥ D, cost on W(n) of A is independent of n,
  by adding these jets through the ordinary evaluation sequence.
  Call this cost a. Similarly t for T.
* W(B) modulo d·W(D), for A or T, is the boundary space H. It has cost ≤0 by
  the resulting exact sequence. Also it satisfies detection (so all subspaces have
  nonnegative cost): use leading Puiseux coefficients.
* Now pull W(B) ⊗ W(B) (for A, T respectively) back along the diagonal on the
  line. Target is deg(A) copies of W(2B) for T. Image contains the bulk subspace
  of multiples of d, of total cost deg(A)·t. The leftover edge space has cost ≤0
  by descent to a quotient of H ⊗ H (using detection). Thus the image's cost
  is at most deg(A)·t.
* By bounded division, the difference of costs of W(B)⊗W(B) and W(B−1)⊗W(B−1)
  is bounded above by the cost of that image. But by tensor product formulas
  this difference is deg(A)·t + deg(T)·a. This implies a ≤ 0.
* Put back the errors: final upper bound O(deg(A) log(2+deg(A)+deg(T))).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace RCost
open Cover

/-! ## Branch detection -/

namespace Short

open LaurentSeries Arith Arith.Gauge

variable {L : Line qbar} {A : Cover L} {c : qbar}

variable {z : Option qbar} {e : ℕ+} {j : ℤ}

open Real

/-! ## Dimension and loss budgets -/

variable {n : ℕ}

/-! ## Cost manipulation -/

open Module Function
open scoped TensorProduct

-- synthesis for tensor products of quotients etc.
set_option maxSynthPendingDepth 8

abbrev rankOf (V : Type) [AddCommGroup V] [Module qbar V] := finrank qbar V

/-! ## Cost transport in the twist, by ordinary evaluation -/

/-! ## The boundary costs -/

end Short
end RCost
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Gauss_Laurent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded Laurent series and the Gauss norm

* `LaurentBounded`: a formal Laurent series (in particular, finite
  pole order) has coefficients of bounded size.
* `laurentNorm`: Gauss norm (sup). Multiplicative in the
  nonarchimedean case. We prove the lower bound by using the polynomial
  Gauss norm at radii increasing to 1.
* `IsLaurentGauss`: an embedding of the whole Laurent series field
  realizing this norm on all bounded series.
  `Gauss.exists_laurent`: existence, for ground field of characteristic
  zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u

open scoped LaurentSeries Polynomial PowerSeries
open HahnSeries

variable {k : Type u} [Field k]

variable {v : AbsoluteValue k ℝ} {s t : k⸨X⸩}

namespace Gauss

/-! The lower bound for products. Reduce to power series by shifting;
then truncate to polynomials at each radius r < 1. -/

open PowerSeries Filter Topology

variable {f g : k⟦X⟧} {R S T : ℝ}

theorem powerSeries_cross (hv : IsNonarchimedean v)
    (hf : ∀ n, v (PowerSeries.coeff n f) ≤ R) (hg : ∀ n, v (PowerSeries.coeff n g) ≤ S)
    (h : ∀ n, v (PowerSeries.coeff n (f * g)) ≤ T) (i j : ℕ) :
    v (PowerSeries.coeff i f) * v (PowerSeries.coeff j g) ≤ T := by
  suffices ∀ r : ℝ, 0 < r → r < 1 →
      v (PowerSeries.coeff i f) * r ^ i * (v (PowerSeries.coeff j g) * r ^ j) ≤ T by
    have idt : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [one_pow, mul_one] using le_of_tendsto
      (((idt.pow i).const_mul _).mul ((idt.pow j).const_mul _))
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).mono (fun r hr ↦ this r hr.1 hr.2))
  intro r hr hr1
  have hT := (v.nonneg _).trans (h 0)
  have hR := (v.nonneg _).trans (hf 0)
  have hRS := mul_nonneg hR ((v.nonneg _).trans (hg 0))
  have ht : Tendsto (fun n : ℕ ↦ max T (R * S * r ^ n)) atTop (𝓝 T) := by
    simpa only [mul_zero, max_eq_left hT] using
      (tendsto_const_nhds (x := T)).max
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul (R * S))
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  have hf' := (trunc n f).le_gaussNorm v hr.le i
  have hg' := (trunc n g).le_gaussNorm v hr.le j
  rw [coeff_trunc, ite_eq_left hi] at hf'
  rw [coeff_trunc, ite_eq_left hj] at hg'
  apply le_trans (mul_le_mul hf' hg'
    (mul_nonneg (v.nonneg _) (pow_nonneg hr.le _)) (Polynomial.gaussNorm_nonneg _ _ hr.le))
  rw [← Polynomial.gaussNorm_mul hv hr]
  obtain ⟨d, hd⟩ := (trunc n f * trunc n g).exists_eq_gaussNorm v r
  rw [hd]
  rcases lt_or_ge d n with hlo | hhi
  · apply le_max_of_le_left
    rw [← Polynomial.coeff_coe, Polynomial.coe_mul,
      ← coeff_mul_eq_coeff_trunc_mul_trunc _ _ hlo]
    exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ hr.le hr1.le)).trans (h d)
  · apply le_max_of_le_right
    refine mul_le_mul ((gaussNorm_le_iff v).mp ?_ d)
      (pow_le_pow_of_le_one hr.le hr1.le hhi) (pow_nonneg hr.le _) hRS
    rw [Polynomial.gaussNorm_mul hv zero_lt_one]
    exact mul_le_mul (trunc_norm_le hf _) (trunc_norm_le hg _)
      (Polynomial.gaussNorm_nonneg _ _ zero_le_one) hR

theorem le_mul_coe (hv : IsNonarchimedean v)
    (hf : LaurentBounded v (f : k⸨X⸩)) (hg : LaurentBounded v (g : k⸨X⸩)) :
    laurentNorm v (f : k⸨X⸩) * laurentNorm v (g : k⸨X⸩) ≤
      laurentNorm v ((f : k⸨X⸩) * (g : k⸨X⸩)) := by
  have h := (hf.mul hg hv).le
  rw [← PowerSeries.coe_mul] at h ⊢
  have hfg := (coeff_coe_le_iff _).mp h
  have hf' := (coeff_coe_le_iff _).mp hf.le
  have hg' := (coeff_coe_le_iff _).mp hg.le
  rw [hg.norm_coe, PowerSeries.gaussNorm_eq]
  simp only [one_pow, mul_one]
  rw [Real.mul_iSup_of_nonneg hf.nonneg]
  refine ciSup_le fun j ↦ ?_
  rw [hf.norm_coe, PowerSeries.gaussNorm_eq]
  simp only [one_pow, mul_one]
  rw [Real.iSup_mul_of_nonneg (v.nonneg _)]
  exact ciSup_le fun i ↦ powerSeries_cross hv hf' hg' hfg i j

end Gauss

theorem LaurentBounded.norm_mul (h : LaurentBounded v s) (g : LaurentBounded v t)
    (hv : IsNonarchimedean v) :
    laurentNorm v (s * t) = laurentNorm v s * laurentNorm v t := by
  refine le_antisymm (ciSup_le (Gauss.coeff_mul_le hv h.le g.le)) ?_
  obtain ⟨a, ha⟩ := (LaurentSeries.hasOrder_order s).exists_single_mul_eq
  obtain ⟨b, hb⟩ := (LaurentSeries.hasOrder_order t).exists_single_mul_eq
  rw [← ha, laurentBounded_single_mul_iff] at h
  rw [← hb, laurentBounded_single_mul_iff] at g
  rw [← ha, ← hb, laurentNorm_single_mul, laurentNorm_single_mul,
    mul_mul_mul_comm, single_mul_single, mul_one, laurentNorm_single_mul]
  exact Gauss.le_mul_coe hv h g

namespace Gauss

variable (v) (hv : IsNonarchimedean v)

/-- Sup norm is an absolute value on bounded Laurent series. -/
def boundedAbs : AbsoluteValue (boundedLaurent v hv) ℝ where
  toFun s := laurentNorm v s
  map_mul' s t := LaurentBounded.norm_mul s.prop t.prop hv
  nonneg' s := LaurentBounded.nonneg s.prop
  eq_zero' s := (LaurentBounded.norm_zero_iff s.prop).trans
    (show (s : k⸨X⸩) = 0 ↔ s = 0 by simp)
  add_le' s t := (LaurentBounded.norm_add s.prop t.prop hv).trans
    (max_le_add_of_nonneg (LaurentBounded.nonneg s.prop) (LaurentBounded.nonneg t.prop))

end Gauss

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A path-drive interface

Gate to translate by an integral vector in arbitrary polynomial registers.
This interface unifies the loop/path analytic inputs used by the circuits.

* `Vertex`: a matrix of periods and an integral Galois action.
* `Deck`: auxiliary labels required for accurate arithmetic simulation of
  translations in period coordinates. Includes a frame modulo `n` and local
  lifts of offsets to small tiles.
* `Gate`: transfer estimates from the path construction. Ideal simulation at
  the distinguished embedding; at much higher accuracy, localization into
  tiles with small rank loss. Galois equivariance permits using localized
  simulations at many embeddings.
* `Vertex.Ready`: existence with the scalability we need (the analytic
  proof uses an explicit-precision version of Cauchy matrices). This includes
  uniformity as all the finite parameters vary. As in the circuit methods,
  constants depending on *fixed* paths/vertices are harmless here.

Throughout, matrices act on columns and `P` sends Betti coordinates to de Rham.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Transport to dR coordinates. -/
def Vertex.dR (V : Vertex K ι) : AGL ι ℤ →* AGL ι ℂ :=
  (MulAut.conj (AGL.linear V.P)).toMonoidHom.comp (AGL.map (Int.castRingHom ℂ))

variable {n : ℕ} {J : Type} [DecidableEq J] [Fintype J]

/-- Bounds on the polynomial representation used in a gate.
Variables include the inverse, so e.g. duals cause no difficulty here. -/
structure SmallRep (d : ℕ) (ρ : AGL ι ℂ →* Matrix J J ℂ) : Prop where
  card : (Fintype.card J : ℝ) ≤ Real.exp d
  polynomial (i j : J) :
    ∃ p : MvPolynomial (AGL.Coord ι) ℤ, p.totalDegree ≤ d ∧
      (∑ e ∈ p.support, ‖p.coeff e‖) ≤ Real.exp d ∧
      ∀ g, MvPolynomial.aeval g.coord p = ρ g i j

namespace Deck

variable (D : Deck K ι n)

/-- Center of the tile. -/
def center (B : ℕ) (h : D.H) : AGL ι (ZMod n) :=
  (AGL.map (Int.castRingHom _) (D.tile B h))⁻¹ * D.frame h

structure Good [NeZero n] (V : Vertex K ι) (c A : ℕ) : Prop where
  card : Fintype.card D.H ≤ (n * A)^c
  small {B : ℕ} (hB : 2 ≤ B) (hBA : B ≤ A) (h : D.H) (i : AGL.Coord ι) :
    ((D.tile B h).coord i).natAbs ≤ B^c
  frame_gal (σ : GK K) (h : D.H) :
    D.frame (D.gal σ h) = AGL.linear (V.galMod n σ) * D.frame h
  frame_move (a : ι → ℤ) (h : D.H) :
    D.frame (D.move a h) = AGL.shift (fun i => (a i : ZMod n)) * D.frame h
  move_add (a b : ι → ℤ) : D.move (a + b) = D.move a * D.move b

/-- Sheets + jets + representation coordinates. -/
abbrev State (m : ℕ) (J : Type) := (D.H × Fin m) × J

variable {m : ℕ}

/-- Galois covariance, formulated entrywise. -/
def Invariant (M : Matrix (D.State m J) (D.State m J) qbar) : Prop :=
  ∀ (σ : GK K) h' b' j' h b j, (σ : GQ) (M ((h', b'), j') ((h, b), j)) =
    M ((D.gal σ h', b'), j') ((D.gal σ h, b), j)

variable (V : Vertex K ι) (ρ : AGL ι ℂ →* Matrix J J ℂ)

def ideal (m : ℕ) (a : ι → ℤ) : Matrix (D.State m J) (D.State m J) ℂ :=
  of fun ((h', b'), j') ((h, b), j) =>
    if h' = D.move a h ∧ b' = b then ρ (V.dR (AGL.shift a)) j' j else 0

/-- After conjugation by the tile gauges, identity on the representation factor,
and preserving the center. -/
def Localizes (B : ℕ) (M : Matrix (D.State m J) (D.State m J) ℂ) : Prop :=
  ∀ h' b' h b, ∃ z : ℂ, (z ≠ 0 → D.center B h' = D.center B h) ∧
    ∀ j' j,
      M ((h', b'), j') ((h, b), j) = z * ρ (V.dR (D.tile B h' * (D.tile B h)⁻¹)) j' j

end Deck

/-- An arithmetic translation gate for `ρ`.
Parameters:
* `k` arbitrary fixed reference precision multiplier
* `c` cost constant
* `A` max localization/rank budget; also bounds translations
* `B` localization scales up to `A`; translation limited to `B` there
* `d` bounds representation
* `m` jet length -/
structure Gate (V : Vertex K ι) (D : Deck K ι n) (ρ : AGL ι ℂ →* Matrix J J ℂ)
    (k c A d m : ℕ) where
  mat : Cube ι A → Matrix (D.State m J) (D.State m J) qbar
  invariant (a) : D.Invariant (mat a)
  height :
    Arith.affineHeight (fun t : Cube ι A × D.State m J × D.State m J =>
      mat t.1 t.2.1 t.2.2) ≤ c * m * Real.log ((n : ℝ) * d * A)
  ref (a) :
    MatSmall (-((k : ℝ) * m)) ((mat a).map qbar.val - D.ideal V ρ m a.1)
  loc (a : Cube ι A) {B : ℕ} :
    2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
    ∃ M, D.Localizes V ρ B M ∧
      Near ((Fintype.card (D.State m J) : ℝ) / B) (-((B : ℝ) * m)) ((mat a).map qbar.val) M

/-- `D` is a good deck enabling all the required gates. -/
structure Deck.Works (D : Deck K ι n) [NeZero n] (V : Vertex K ι) (Q : Prop)
    (k c A : ℕ) : Prop extends D.Good V c A where
  quant : Q → D.threshold = 0
  gate {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
      {ρ : AGL ι ℂ →* Matrix J J ℂ} :
    2 ≤ d → (n * d * A)^c ≤ m → D.threshold ≤ m →
      SmallRep d ρ → Nonempty (Gate V D ρ k c A d m)

/-- `c` works as cost constant at precision multiplier `k`. -/
def Vertex.HasDecks (V : Vertex K ι) (Q : Prop) (k c : ℕ) : Prop :=
  ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A →
    ∃ D : Deck K ι n, D.Works V Q k c A

/-- Drive readiness; if `Q`, quantitative thresholds. -/
def Vertex.Ready (V : Vertex K ι) (Q : Prop) : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 2 ≤ c ∧ V.HasDecks Q k c

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Block
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite direct sums, and continuity of matrix tensor operations
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {ι : Type*} {d : ι → Type*}
variable [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]
variable {R S : Type*} [CommRing R] [CommRing S]

section Split

/-- Split off one block. -/
def blockSplit (d : ι → Type*) (i : ι) :
    (Σ j : ι, d j) ≃ d i ⊕ (Σ j : {j // j ≠ i}, d j) where
  toFun
    | ⟨j, k⟩ => if h : j = i then .inl (h ▸ k) else .inr ⟨⟨j, h⟩, k⟩
  invFun := Sum.elim (fun k => ⟨i, k⟩) (fun ⟨j, k⟩ => ⟨j, k⟩)
  left_inv := by
    rintro ⟨j, k⟩
    dsimp
    split_ifs with h
    · subst j; rfl
    · rfl
  right_inv := by
    rintro (k | ⟨⟨j, h⟩, k⟩) <;> simp_all

end Split

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Operations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vertex operations: scalar base change and finite sums

Ready closure API. `Closure` is an assembly point, so that other modules can
use Gate constructors without waiting for the construction proof.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix Groups

variable {Q : Prop} {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]

instance instSubsingletonVertexOfIsEmpty [IsEmpty ι] : Subsingleton (Vertex K ι) :=
  ⟨fun _ _ => Vertex.ext (Subsingleton.elim ..) (MonoidHom.ext fun _ => Subsingleton.elim ..)⟩

namespace Vertex

@[simp]
lemma reindex_symm_reindex (V : Vertex K ι) (e : ι ≃ J) :
    (V.reindex e).reindex e.symm = V :=
  Vertex.ext ((glReindex _).symm_apply_apply _) (MonoidHom.ext fun _ => (glReindex _).symm_apply_apply _)

end Vertex

/-- Assembly point for the finite-direct-sum lemmas. -/
class Closure : Prop where
  empty {Q : Prop} {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
      [IsEmpty ι] (V : Vertex K ι) : V.Ready Q
  sum {Q : Prop} {K : IntermediateField ℚ ℂ} {ι J : Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V : Vertex K ι} {W : Vertex K J} :
      V.Ready Q → W.Ready Q → (V.sum W).Ready Q
  reindex {Q : Prop} {K : IntermediateField ℚ ℂ} {ι J : Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V : Vertex K ι} :
      V.Ready Q → ∀ e : ι ≃ J, (V.reindex e).Ready Q

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra for the drive

* `AGL.block`: direct sums of affine actions.
* `Vertex.block`: direct sums, allowing arbitrary indexing.
* `Representable`: a polynomial with bounded coefficients representing a function;
  how to precompose.
* Dividing a translation into translations on direct summands.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups
open scoped MvPolynomialNorm

/-! ## Direct sums of affine actions -/

namespace Drive

/-! ## Representing polynomials -/

section
variable {α β σ τ : Type*} {d : ℕ}
open MvPolynomial

/-- A polynomial in the coordinates with complexity bound d. -/
def Representable (coord : α → σ → ℂ) (d : ℕ) (f : α → ℂ) : Prop :=
  ∃ p : MvPolynomial σ ℤ, p.totalDegree ≤ d ∧ ‖p‖ ≤ Real.exp d ∧
    ∀ x, aeval (coord x) p = f x

end

variable {K : IntermediateField ℚ ℂ}
variable {ι J W : Type} {d : J → Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J] [DecidableEq W] [Fintype W]
variable [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
variable (e : (Σ j, d j) ≃ ι)

/-! ## Direct sums of vertices -/

namespace Vertex

def block (V : ∀ j, Vertex K (d j)) : Vertex K ι :=
  (sigma V).reindex e

end Vertex

/-! ## Splitting a translation -/

omit [DecidableEq ι] [Fintype ι] [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)] in
section

variable {A : ℕ}

/-- Keep one block, zero others. -/
def Cube.part (a : Cube ι A) (j : J) : ι → ℤ :=
  AGL.vecBlock e (Pi.single j (a.project e j).1)

end

end Drive
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

namespace LowRank

theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs

theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]

theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')

theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h

theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h

theorem mul_sub_mul [Fintype p] {B B' : Matrix n p K}
    (h : LowRank r (A-A')) (h' : LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B') := by
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')

end LowRank
end rank

section small

variable [NormedField K]

namespace MatSmall

theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)

theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le

theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j

theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)

theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg

theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))

theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp

end MatSmall
end small

section near

variable [NormedField K] [Fintype n]

theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩

namespace Near

theorem mono (h : Near r a A B) (hrs : r ≤ s) (hab : a ≤ b) : Near s b A B := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨X, hX.mono hrs, e.mono hab⟩

theorem refl (a : ℝ) (A : Matrix m n K) : Near 0 a A A :=
  MatSmall.near (by rw [sub_self]; exact MatSmall.zero)

theorem of_corrected {C : Matrix m n K} (e : MatSmall a (A-C)) (h : LowRank r (C-B)) :
    Near r a A B := ⟨_, h, by simpa⟩

/-- Correct the right matrix by low rank. -/
theorem corrected (h : Near r a A B) :
    ∃ C, MatSmall a (A-C) ∧ LowRank r (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨B+X, by rwa [← sub_sub], by simpa⟩

variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}

/-- Product rule using size bounds on the left matrices only. -/
theorem mul (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)

/-- Product rule for precisions expressed as a common number of nats
relative to neither matrix itself but chosen upper size bounds. -/
theorem mul_precision {c : ℝ} (h : Near r (a-c) A A') (h' : Near s (b-c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B') := by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The mobile sensor

This development centers on a finite obstruction, `MobilePrinciple`, for arithmetic
matrices implementing operations along short paths. It is an abstraction
and variant of parts of the sensor constructions in the manuscripts.
Instead of a sheaf with many readers and a class of allowed loops or
extensions, it talks about matrices simulating the transportation of a
single "mobile" register to and from a probe where a reading can be made.

* There are two vertices, base (`false`) and probe (`true`). `B` is a
  basis index for a local system, same at both vertices.
* A `World` contains complex comparison matrices `P` (Betti → de Rham),
  and arithmetic "moves" in both directions, one per index in `B`.
  Moves should be thought of as linear combinations of the operations
  on a register induced by parallel transport along paths; outgoing
  ideal paths should give a basis of readings on combining with the
  coordinate reader at the probe.
* `Samples` provides the inputs to be detected using the register. It
  contains torsion labels `λ` at a level `n`, and de Rham vectors `η`
  polynomial in parameters. At an archimedean place the quantity we
  care about is `W=P^{-1}η+λ`, with some lift to characteristic zero.
* Good behavior consists of having sufficiently many distinct values of
  `W`, and being able to simulate the ideal paths. Both require a control
  on precision.
* `Collapse` is a strategy ending with labels occupying few parallel
  hyperplanes. There are two ways to descend: by tiny shifts of labels
  after archimedean Galois transfer, or by p-adic identification of worlds.
  The archimedean steps, including the last, require the ability to localize
  the moves.
* The principle says that, with appropriate sizes, good behavior is
  incompatible with such a strategy.

Norm bounds are entrywise, using natural logs. "Unit" bounds on parameters
mean norm ≤ 1, not necessarily units of the local ring.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open Arith
open PolyAction
open MatrixApprox

namespace Config

variable (c : Config)

def goodPrec : ℝ := (c.k:ℝ)^1000 * c.ℓ

def stepPrec (H : ℝ) : ℝ := exp ((c.s:ℝ)^10) * H

def rankRatio : ℝ := exp (- ((c.s:ℝ)^50))

def mass : ℝ := exp (- ((c.s:ℝ)^2))

def maxDepth : ℝ := exp (2 * (c.s:ℝ)^2)

def frameBound : ℝ := (c.s:ℝ)^200

def tiny : ℝ := exp (- ((c.s:ℝ)^250))

def planeCount : ℝ := (c.k:ℝ) ^ (1 - (c.s:ℝ)⁻¹)

end Config

abbrev Joint (B : Type) [Fintype B] (c : Config) :=
  Mon (B ⊕ B ⊕ B) (c.D B)

/-- Arithmetic data of the moves.

`J` is an auxiliary index. Each position at a vertex has a handle, a
frame for the local system modulo `n`. Moving between positions transports
torsion elements by identifying the frames.

The matrix of a move acts on the auxiliary and joint monomial indices:
we use total degree on a mobile register plus two memory registers. Our
convention is forwards: evaluation vectors of monomials should go to
linear combinations of evaluation vectors of monomials as columns.
-/
structure World (B : Type) [Fintype B] [DecidableEq B] (c : Config) (J : Type) where
  P : Bool → GL B ℂ
  r : B
  handle : Bool → J → GL B (ZMod c.n)
  Param : Type
  /-- indexed by source vertex (so `false` means outbound move) and path choice -/
  move : Bool → B → Matrix (J × Joint B c) (J × Joint B c) (MvPolynomial Param qbar)
  /-- height charge -/
  H : ℝ

/-- Labels together with de Rham vectors, indexed by "samples". -/
structure Samples (B : Type) [Fintype B] (c : Config) where
  label : Sample B c → B → ZMod c.n
  Param : Type
  η : Sample B c → B → MvPolynomial Param qbar

variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}

def World.atPlace (w : World B c J) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : w.Param → K) (v : Bool) (a : B) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  (w.move v a).map (MvPolynomial.eval₂Hom σ u)

def Samples.atPlace (z : Samples B c) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : z.Param → K) (s : Sample B c) (i : B) : K :=
  MvPolynomial.eval₂Hom σ u (z.η s i)

/-! ### Conventions -/

abbrev refHom : qbar →+* ℂ := qbar.val.toRingHom

def conjHom (g : GQ) : qbar →+* ℂ :=
  refHom.comp g.toRingEquiv.toRingHom

def registerMat (c : Config) {K : Type} [CommRing K] (T : Matrix B B K) :
    Matrix (Joint B c) (Joint B c) K :=
  affMat (c.D B) (Matrix.fromBlocks T 0 0 1) 0

/-- The de Rham transport for an integral path action. -/
def World.action (w : World B c J) (v : Bool) (T : GL B ℤ) : GL B ℂ :=
  w.P (!v) * glCast ℂ T * (w.P v)⁻¹

/-- Absolute allowed rank for a single move. -/
def Config.moveRank (c : Config) (B : Type) [Fintype B] [DecidableEq B]
    (J : Type) [Fintype J] : ℝ :=
  c.rankRatio * Fintype.card (J × Joint B c)

/-! ### Good behavior -/

/-- Ideal matrix: permutation of positions times substitution by transport. -/
def World.ideal [DecidableEq J] (w : World B c J) (v : Bool) (T : GL B ℤ) (p : Equiv.Perm J) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j => if i.1 = p j.1 then
    registerMat c (w.action v T).val i.2 j.2 else 0

/-- Simultaneous simulation of outward and return paths (inverse permutations).
No bound is needed on the chosen parameters. -/
def World.Good [DecidableEq J] [Fintype J] (w : World B c J) : Prop :=
  ∃ (T : B → GL B ℤ) (p : B → Equiv.Perm J) (u : w.Param → ℂ),
    (∀ a, GLBound c.s (T a)) ∧
    (∃ L : Matrix B B ℂ, MatSmall c.s L ∧ L * reads w.r T = 1) ∧
    (∀ a i, w.handle true (p a i) = glCast _ (T a) * w.handle false i) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u false a)
        (w.ideal false (T a) (p a))) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u true a)
        (w.ideal true (T a)⁻¹ (p a).symm))

/-! ### Localization

Near any move we ask for a matrix supported on short transports. For
simplicity they are differences of local frames, chosen one per position;
thus a block of the matrix is supported on *one* path action. We need
no bound on the scalars multiplying these path substitutions.
-/

def World.fromFrames (w : World B c J) (v : Bool)
    (F : Bool → J → GL B ℤ) (U : Matrix J J ℂ) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j =>
    U i.1 j.1 * registerMat c (w.action v (F (!v) i.1 * (F v j.1)⁻¹)).val i.2 j.2

def World.Localizes [Fintype J] (w : World B c J) : Prop :=
  ∀ u, UnitBound u → ∃ F : Bool → J → GL B ℤ,
    (∀ v i, GLBound c.frameBound (F v i)) ∧
    ∀ v a, ∃ U : Matrix J J ℂ,
      (∀ i j, U i j ≠ 0 →
        glCast _ (F (!v) i * (F v j)⁻¹) = w.handle (!v) i * (w.handle v j)⁻¹) ∧
      Near (c.moveRank B J) (-c.stepPrec w.H) (w.atPlace refHom u v a)
        (w.fromFrames v F U)

/-! ### Finite-system identifications -/

/-- Reindex the positions in another world by `p`. The finite register change
at the base must be `g`. Allow another such change `g'` at the probe and
a common change of source frame `h`. -/
def HandleMatch (w w' : World B c J) (g : GL B (ZMod c.n))
    (p : Bool → Equiv.Perm J) : Prop :=
  ∃ g' h : GL B (ZMod c.n),
    (∀ i, w'.handle false (p false i) * h = g * w.handle false i) ∧
    (∀ i, w'.handle true (p true i) * h = g' * w.handle true i) ∧
    ∀ x : B → ZMod c.n, (g'.val *ᵥ x) w'.r = x w.r

def reindexed {K : Type} (p : Bool → Equiv.Perm J) (v : Bool)
    (A : Matrix (J × Joint B c) (J × Joint B c) K) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  Matrix.of fun i j => A (p (!v) i.1, i.2) (p v j.1, j.2)

/-- Return to the reference complex world after conjugation. -/
def World.Remarks (w : World B c J) (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∃ p : Bool → Equiv.Perm J,
    HandleMatch w w g p ∧
    ∀ u, UnitBound u → ∃ u', UnitBound u' ∧
      ∀ v a, w.atPlace (conjHom σ) u v a =
        reindexed p v (w.atPlace refHom u' v a)

/-! ### Sample transitions -/

/-- Terminal test: applying σ and returning to reference complex markings
squeezes all the points into a few parallel hyperplanes. -/
def Terminal (z : Samples B c) (P : GL B ℂ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u →
    ∃ (x : Sample B c → B → ℤ) (f : B → ℂ) (values : Finset ℂ),
      (∀ s, reduce c.n (x s) = g.val *ᵥ z.label s) ∧
      (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.frameBound) ∧
      f ≠ 0 ∧ (values.card : ℝ) ≤ c.planeCount ∧
      ∀ s, f ⬝ᵥ SumPoint P c.n (z.atPlace (conjHom σ) u s) (x s) ∈ values

/-- Tiny relabeling after conjugation. Change de Rham vectors in the
opposite direction so the sum points are preserved to high precision. -/
def Tiny (z z' : Samples B c) (P : GL B ℂ) (H : ℝ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u → ∃ (u' : z'.Param → ℂ) (d : Sample B c → B → ℤ),
    (∀ s, g.val *ᵥ z.label s + reduce c.n (d s) = z'.label s) ∧
    (∀ s i, ‖frac c.n (d s) i‖ ≤ c.tiny) ∧
    ∀ s i,
      ‖z'.atPlace refHom u' s i -
        (z.atPlace (conjHom σ) u s i - (P.val *ᵥ frac c.n (d s)) i)‖ ≤
        exp (-c.stepPrec H)

/-! ### Nonarchimedean transitions -/

section

variable {K : Type} [NormedField K]

open scoped Kronecker

/-- Compare moves between two worlds, in (possibly) different embeddings.
`D` is the de Rham change, `g` the base finite change. -/
def MoveBridge [DecidableEq J] [Fintype J] (w w' : World B c J) (σ τ : qbar →+* K)
    (D : Bool → GL B K) (g : GL B (ZMod c.n)) : Prop :=
  (∀ v, GLBound c.ℓ (D v)) ∧
  (∀ x : B → K, ((D true).val *ᵥ x) w'.r = x w.r) ∧
  ∃ p : Bool → Equiv.Perm J, HandleMatch w w' g p ∧
    ∀ u, UnitBound u → ∃ u', ∀ v a,
      MatSmall (-c.stepPrec w.H)
        (((1 : Matrix J J K) ⊗ₖ registerMat c (D (!v)).val) *
            w.atPlace σ u v a -
          reindexed p v (w'.atPlace τ u' v a) *
            ((1 : Matrix J J K) ⊗ₖ registerMat c (D v).val))

def SampleBridge (z z' : Samples B c) (σ τ : qbar →+* K)
    (D : GL B K) (g : GL B (ZMod c.n)) (H : ℝ) : Prop :=
  (∀ s, z'.label s = g.val *ᵥ z.label s) ∧
  ∀ u, UnitBound u → ∃ u', ∀ s i,
    ‖z'.atPlace τ u' s i - (D.val *ᵥ z.atPlace σ u s) i‖ ≤
      exp (-c.stepPrec H)

def Bridge [DecidableEq J] [Fintype J] (w w' : World B c J) (z z' : Samples B c)
    (σ : qbar →+* K) : Prop :=
  ∃ (τ : qbar →+* K) (D : Bool → GL B K) (g : GL B (ZMod c.n)),
    MoveBridge w w' σ τ D g ∧ SampleBridge z z' σ τ (D false) g w.H

end

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Machine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open PolyAction

namespace Layout

variable (e : Layout)

variable {e} {R : Type}

variable (e)

variable {e}

variable [CommRing R]

/-! ### Instantiation and polynomial presentation -/

variable (e)

abbrev WorldData := World e.B e e.J
abbrev SampleData := Samples e.B e

variable {e}

/-- Load a machine with a specialization of arithmetic world and samples. -/
def load (w : e.WorldData) (z : e.SampleData) (σ : qbar →+* R)
    (u : w.Param → R) (v : z.Param → R) (ctl : e.Control R) : e.Machine R where
  tagLabel := z.label
  handle := w.handle
  r := w.r
  η := z.atPlace σ v
  move := w.atPlace σ u
  ctl := ctl

section

variable (w : e.WorldData) (z : e.SampleData)

inductive Param where
  | move (a : w.Param)
  | sample (a : z.Param)
  | speed (b : Bool) (a : e.B) (i : e.Memory)
  | pen (i j : e.B)

/-- The polynomial version is obtained by taking `σ = C`, `t = X`. -/
def family (σ : qbar →+* R) (t : Param w z → R) : e.Machine R :=
  load w z σ (fun a => t (.move a)) (fun a => t (.sample a))
    ⟨fun b a i => t (.speed b a i), Matrix.of fun i j => t (.pen i j)⟩

end

/-! ### Some basic API -/

end Layout
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma affMat_mul_linear [Fintype υ] (N : Matrix σ υ R) :
    affMat d (M * N) 0 = affMat d M 0 * affMat d N 0 := by
  simp [affMat_mul]

end affMat

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra for mobile sensors

This file provides:
* blocks of matrices with pair indices; composition of matrices
  routed along a permutation on the first index
* the action of our instruction blocks on evaluation vectors
* functoriality of arithmetic programs under change of ring
* the gauge group and its action on programs
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction

variable {R K : Type}

variable {e : Layout} [CommRing R]

/-! ## Change of rings -/

/-! ## Gauge group

Permutations of sectors with affine changes on the mobile register.
-/

/-! ## Remarks

Exact reindexing along a match of handles, optionally with a change of
de Rham gauge. Used also as the first step of approximate comparisons.
-/

abbrev MoveMat (e : Layout) (R : Type) := Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R

def moveGauge (D : GL e.B R) : e.MoveMat R :=
  (1 : Matrix e.J e.J R) ⊗ₖ registerMat e D.val

structure Alignment (m m' : e.Machine R) (p : Bool → Equiv.Perm e.J)
    (D : Bool → GL e.B R) (g g' h : GL e.B e.Z) : Prop where
  base i : m'.handle false (p false i) * h = g * m.handle false i
  probe i : m'.handle true (p true i) * h = g' * m.handle true i
  finite_obs (x) : (g'.val *ᵥ x) m'.r = x m.r
  obs (x) : ((D true).val *ᵥ x) m'.r = x m.r
  label s : m'.tagLabel s = g.val *ᵥ m.tagLabel s
  eta s : m'.η s = (D false).val *ᵥ m.η s
  ctl : m'.ctl = m.ctl.push (D false)
  step v a : moveGauge (D (!v)) * m.move v a =
    reindexed p v (m'.move v a) * moveGauge (D v)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Engine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The path-drive engine

Small calculus to compose drive gates, allowing different stations en route.
We charge one fee per atom and per composition; a subroutine of total fee
`l` thus uses at most `l` precision units from the precision reserve.

Conventions: matrices act on columns; parameters in row/column order (in
particular, for two stations `y x`, the direction is from `x` to `y`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox Mobile.Layout

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n m p A : ℕ} {J : Type} [DecidableEq J] [Fintype J]
    (D : Deck K ι n)

/-- An intermediate station can use a different period matrix and
different endpoint indexing of the sheets (Galois action). -/
structure Station where
  P : GL ι ℂ
  gal : GK K → Equiv.Perm D.H

/-- The standard station for a drive vertex. -/
def Deck.terminal (V : Vertex K ι) : Station D := ⟨V.P, D.gal⟩

/-- A move: action on the main register, and on the sheets. -/
abbrev Cmd := AGL ι ℤ × Equiv.Perm D.H

def Deck.shift (v : ι → ℤ) : Cmd D := (AGL.shift v, D.move v)

variable {D}
    (ρ : AGL ι ℂ →* Matrix J J ℂ) (z y x : Station D) (V : Vertex K ι)

/-- The register action, in relative de Rham coordinates. -/
def relative (g : AGL ι ℤ) : AGL ι ℂ :=
  AGL.linear y.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear x.P)⁻¹

lemma relative_mul (g f : AGL ι ℤ) :
    relative z y g * relative y x f = relative z x (g * f) := by
  simp [relative, mul_assoc]

lemma relative_one : relative x x 1 = 1 := by simp [relative]

/-- Ideal run matrix. -/
def aimed (m : ℕ) (w : Cmd D) : Matrix (D.State m J) (D.State m J) ℂ :=
  routed (Equiv.prodCongr w.2 1) fun _ => ρ (relative y x w.1)

lemma aimed_mul (w v : Cmd D) :
    aimed ρ z y m w * aimed ρ y x m v = aimed ρ z x m (w * v) := by
  rw [aimed, aimed, routed_mul_routed, ← map_mul, relative_mul]
  rfl

lemma aimed_one : aimed ρ x x m 1 = 1 := by
  rw [aimed, Prod.fst_one, relative_one, map_one]
  exact routed_one

def Station.galIndex (σ : GK K) : Equiv.Perm (D.State m J) :=
  Equiv.prodCongr (Equiv.prodCongr (x.gal σ) 1) 1

def Covariant (M : Matrix (D.State m J) (D.State m J) qbar) : Prop :=
  ∀ (σ : GK K) i j, (σ : GQ) (M i j) =
    M (y.galIndex σ i) (x.galIndex σ j)

/-- Preserving the center label, and acting on the register via relative tiles. -/
def Localized (B : ℕ) (M : Matrix (D.State m J) (D.State m J) ℂ) : Prop :=
  ∀ a b, ∃ t : ℂ, (t ≠ 0 → D.center B a.1 = D.center B b.1) ∧
    blk M a b = t • ρ (relative y x (D.tile B a.1 * (D.tile B b.1)⁻¹))

omit [Fintype J] in
lemma Covariant.one :
    Covariant x x (1 : Matrix (D.State m J) (D.State m J) qbar) := by
  intro σ i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma Localized.one (B : ℕ) :
    Localized ρ x x B (1 : Matrix (D.State m J) (D.State m J) ℂ) := by
  intro a b
  rw [blk_one]
  split
  · subst b
    exact ⟨1, fun _ => rfl, by simp [relative_one]⟩
  · exact ⟨0, by simp⟩

variable {ρ z y x V} {B : ℕ}

omit [DecidableEq J] in
lemma Covariant.mul {M N : Matrix (D.State m J) (D.State m J) qbar}
    (hM : Covariant z y M) (hN : Covariant y x N) :
    Covariant z x (M * N) := by
  intro σ i j
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
  exact Fintype.sum_equiv (y.galIndex σ) _ _ fun k => by rw [map_mul, hM, hN]

lemma Localized.mul {M N : Matrix (D.State m J) (D.State m J) ℂ}
    (hM : Localized ρ z y B M) (hN : Localized ρ y x B N) :
    Localized ρ z x B (M * N) := by
  intro a b
  choose t ht ht' using hM a
  choose u hu hu' using fun c => hN c b
  refine ⟨∑ c, t c * u c, fun h => ?_, ?_⟩
  · obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ht c (left_ne_zero_of_mul hc)).trans (hu c (right_ne_zero_of_mul hc))
  · rw [blk_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ht', hu', smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul, relative_mul]
    simp [mul_assoc]

/-- For running with precision reserve `p` and unit cost `H`. -/
structure Engine (V : Vertex K ι) (D : Deck K ι n)
    (ρ : AGL ι ℂ →* Matrix J J ℂ) (p A m : ℕ) (H : ℝ) : Prop where
  p_one : 1 ≤ p
  m_one : 1 ≤ m
  cost : m ≤ H
  dim : Real.log (Fintype.card (D.State m J)) + 2 ≤ m
  move_add : ∀ u v, D.move (u + v) = D.move u * D.move v

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Closure
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite direct sums of drive vertices

Product deck. Each summand efficiently realizes a gate acting on just
its component, leaving the other sheet registers as spectators. Compose
these gates, applying the readiness criterion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive
namespace Block

open Matrix MatrixApprox

variable {K : IntermediateField ℚ ℂ} {ι I : Type} {κ : I → Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq I] [Fintype I]
variable [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ i)]
variable {n A : ℕ}
variable (e : (Σ i, κ i) ≃ ι) (V : ∀ i, Vertex K (κ i))
    (p : ℕ) (D : ∀ i, Deck K (κ i) n)

/-- Product deck, using scales enlarged by `p`. -/
@[implicit_reducible] def deck : Deck K ι n where
  H := ∀ i, (D i).H
  frame h := AGL.block e (fun i => (D i).frame (h i))
  gal :=
    { toFun := fun σ => Equiv.piCongrRight (fun i => (D i).gal σ)
      map_one' := by simp; rfl
      map_mul' := by intros; simp; rfl }
  move a := Equiv.piCongrRight (fun i => (D i).move (fun j => a (e ⟨i,j⟩)))
  threshold := Finset.univ.sup (fun i => (D i).threshold)
  tile B h := AGL.block e (fun i => (D i).tile (p*B) (h i))

variable {V p D} {c : I → ℕ} {C : ℕ}

variable {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
    {ρ : AGL ι ℂ →* Matrix J J ℂ}

variable (p D) (i : I)

/-- Leave all other components as spectators. -/
def split : (deck e p D).State m J ≃
    (D i).State m J × (∀ k : {k // k ≠ i}, (D k).H) :=
  (Equiv.prodCongr
    ((Equiv.prodCongr (Equiv.piSplitAt i (fun k => (D k).H)) (.refl _)).trans
      (prodRightComm ..)) (.refl _)).trans (prodRightComm ..)

end Block

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_AGL_Tile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tiles for affine unitriangular actions

In `AGL ι (ZMod V)`, given a block order on `ι` and widths `w i ∣ V`, tile by
the integral upper affine box of widths `w i` (in row `i`). Namely we give
an integral affine coordinate `tile` in the box, which intertwines left
multiplication whenever the product remains in the box.

Construction: within each coset, factor a modular upper affine element as
`P = tile * Z⁻¹`, `Z` upper affine with slots in row `i` divisible by `w i`.
The factorization is unique by triangularity (solve `P*Z=tile` one column
at a time, bottom-up). Existence follows by counting.

* `OAI.NumberTheory.Transcendence.AGL.Tiling.tile_mul`: local equivariance in the tile.
* `.step`: equivariance on interior and preservation of (shallower) interior.
* `.rare_not_interior`: most points are interior if the margins are small
  relative to the widths.
* `.turnkey`, `.exists_adequate`: widths and margins giving both the rarity
  and the equivariance for given walk parameters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

/-! ## Counting boundary slots -/

namespace Rare

variable {X Y : Type*} {A B : ℕ} {p q : X → Prop}

theorem mono [Finite X] (h : Rare A p) (hq : ∀ x, q x → p x) : Rare A q :=
  (Nat.mul_le_mul_left _ (Nat.card_mono (s := q) (t := p) (Set.toFinite _) (fun _ => hq _))).trans h

end Rare

/-! ## Bounds including the inverse -/

open Matrix

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Deploy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The affine-frame deck

Store full affine frames mod `N`, a multiple of the observable modulus `n`.
Locations are measured with tiles furnished by the unitriangular tiling lemma.
We choose a dyadic family so widths fit simultaneously in the modulus at
all scales, while keeping polynomial bounds.

`Deploy` means we can execute a particular subroutine on such decks with
arbitrary precision reserve, under some scale and tile requirements; for
example, we will deploy path moves this way. If arbitrary translations can
be deployed, the vertex is ready.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive
namespace Affine

open Matrix

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c d m : ℕ}

/-- Moves unitriangular in linear part, with bounded entries. -/
structure Short (b : ι → ℕ) (L : ℕ) (g : AGL ι ℤ) : Prop where
  upper : g ∈ AGL.upper b ℤ
  lin (i j) : (g.lin.val i j).natAbs ≤ L
  offset (i) : (g.offset i).natAbs ≤ L

lemma Short.mono {b : ι → ℕ} {g : AGL ι ℤ} {L L' : ℕ}
    (h : Short b L g) (hle : L ≤ L') : Short b L' g :=
  ⟨h.upper, fun i j => (h.lin i j).trans hle, fun i => (h.offset i).trans hle⟩

/-- Tiles on frames. -/
abbrev Tiles (ι : Type) [DecidableEq ι] [Fintype ι] (N : ℕ) :=
  ℕ → AGL ι (ZMod N) → AGL ι ℤ

def step (N : ℕ) : AGL ι ℤ →* Equiv.Perm (AGL ι (ZMod N)) :=
  (MulAction.toPermHom _ _).comp (AGL.map (Int.castRingHom (ZMod N)))

def gal (N : ℕ) [NeZero N] (x : Vertex K ι) :
    GK K →* Equiv.Perm (AGL ι (ZMod N)) :=
  (MulAction.toPermHom _ _).comp (AGL.linear.comp (x.galMod N))

def StableTile (b : ι → ℕ) (L : ℕ) (t : AGL ι (ZMod N) → AGL ι ℤ)
    (h : AGL ι (ZMod N)) : Prop :=
  ∀ g, Short b L g → t (step N g h) = g * t h

/-- Tile stability needed, for all scales. -/
def Stable (b : ι → ℕ) (p A c : ℕ) (t : Tiles ι N) : Prop :=
  ∀ {B : ℕ}, 2 ≤ B → B ≤ A →
    Rare (2*p*B) fun h => ¬StableTile b (B^c) (t B) h

lemma Stable.mono [NeZero N] {b : ι → ℕ} {t : Tiles ι N} {c' : ℕ}
    (ht : Stable b p A c t) (hle : c' ≤ c) : Stable b p A c' t := by
  intro B hB hBA
  exact (ht hB hBA).mono fun _ hn hs => hn fun g hg =>
    hs g (hg.mono (Nat.pow_le_pow_right (by omega) hle))

/-- Deck data. -/
structure Plan (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι]
    (n N : ℕ) where
  base : Vertex K ι
  dvd : n ∣ N
  tiles : Tiles ι N
  threshold : ℕ

namespace Plan

variable [NeZero N] (F : Plan K ι n N)

/-- The frame deck. -/
@[implicit_reducible] def deck : Deck K ι n where
  H := AGL ι (ZMod N)
  decEq := Classical.typeDecidableEq _
  frame := AGL.map (ZMod.castHom F.dvd (ZMod n))
  gal := gal N F.base
  move u := step N (AGL.shift u)
  threshold := F.threshold
  tile := F.tiles

def station (x : Vertex K ι) : Station F.deck where
  P := x.P
  gal := gal N x

def cmd : AGL ι ℤ →* Cmd F.deck :=
  (MonoidHom.id _).prod (step N)

end Plan

/-- A family of commands, indexed by the requested translation. -/
abbrev Move (ι : Type) [DecidableEq ι] [Fintype ι] := (ι → ℤ) → AGL ι ℤ

end Affine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Erase
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Erasing rare cells

From support on short unitriangular moves to localization, up to
erasure of a small fraction of columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Affine

open Matrix MatrixApprox Mobile.Layout

namespace Plan

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c m : ℕ} [NeZero N] {J : Type} [DecidableEq J] [Fintype J]
    (F : Plan K ι n N)

/-- Every block supported on possible short moves. -/
def Supported (ρ : AGL ι ℂ →* Matrix J J ℂ) (b : ι → ℕ)
    (y x : Vertex K ι) (L : ℕ)
    (M : Matrix (F.deck.State m J) (F.deck.State m J) ℂ) : Prop :=
  ∀ a' a, blk M a' a ∈ Submodule.span ℂ
    ((fun g => ρ (relative (F.station y) (F.station x) g)) ''
      {g | Short b L g ∧ a'.1 = step N g a.1})

end Plan
end OAI.NumberTheory.Transcendence.Drive.Affine
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Fixed
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From path generators to translations

If the vertex has a fixed integral direction, we can translate along it:
the ideal gate is itself arithmetic. By transporting such directions
along paths and taking sums we can get all translations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Affine

open Matrix MatrixApprox

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c m : ℕ} [NeZero N] {J : Type} [DecidableEq J] [Fintype J]
    {b : ι → ℕ} {Q : Prop} {x y : Vertex K ι}

/-- Fixed by the period and Galois. -/
structure Fixed (x : Vertex K ι) (v : ι → ℤ) : Prop where
  dR : x.P.val *ᵥ (fun i => (v i : ℂ)) = fun i => (v i : ℂ)
  gal (N : ℕ) [NeZero N] (σ : GK K) :
    (x.galMod N σ).val *ᵥ (fun i => (v i : ZMod N)) = fun i => (v i : ZMod N)

end OAI.NumberTheory.Transcendence.Drive.Affine
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_RSys
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison systems from vertices

`Vertex.sys` retains the comparison and uses the family of local Galois
actions at primes in a specified set. Uses the chosen p-adic embeddings
into the complex numbers throughout.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Vertex
open Groups Matrix Arith.Local

variable {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]

variable (V : Vertex K ι)

/-- p-adic component of the Galois action, embedded into ℂ. -/
def galC (p : Nat.Primes) : GK K →* GL ι ℂ :=
  (GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p))).comp V.gal

end OAI.NumberTheory.Transcendence.Drive.Vertex
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Step
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A path step

Executing one path move by using the square cut of the corresponding arc.
Includes the splitting off of a spectator register: a frame's offset in
its own coordinates is unchanged in this step.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups MatrixApprox Arc Curves.Continuation
open scoped Kronecker

variable {ι : Type} [DecidableEq ι] [Fintype ι]

namespace Drive

variable {K : IntermediateField ℚ ℂ} {J : Type} [DecidableEq J] [Fintype J]
    {d : ℕ} {ρ : AGL ι ℂ →* Matrix J J ℂ}

namespace Affine

structure EndpointMatch (x : Vertex K ι) (src : Arc.Endpoint ι) : Prop where
  period : src.period 1 = x.P
  orient (σ : GK K) (N : ℕ) [NeZero N] : src.orient σ N = x.galMod N σ

/-- Compatibility required for the step. -/
structure Fits (b : ι → ℕ) (y x : Vertex K ι) (t : Transition ι) : Prop where
  field : t.K ≤ K
  valid : t.valid 1
  src : EndpointMatch x t.src
  dst : EndpointMatch y t.dst
  delta : (t.delta : ℂ) ∈ t.K
  upper : ∀ g ∈ t.moves 1, g.val.BlockUnitriangular b

variable {n N m : ℕ} [NeZero N]
    {x y : Vertex K ι} {t : Transition ι} {b : ι → ℕ}
    (F : Plan K ι n N)

def Plan.split :
    F.deck.State m J ≃ Index ι N J m × (ι → ZMod N) :=
  (prodRightComm ..).trans <|
  (Equiv.prodCongr
    ((Equiv.prodCongr AGL.splitLeft (.refl _)).trans (prodRightComm ..))
    (.refl _)).trans (prodRightComm ..)

def Plan.lift {S : Type} [Zero S] (M : Matrix (Index ι N J m) (Index ι N J m) S) :
    Matrix (F.deck.State m J) (F.deck.State m J) S :=
  withSpectator F.split M

end Affine
end Drive
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Exponential_Transport_LoopDress
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dressing a sheet step

Put a second local system (on an auxiliary alphabet Y) in parallel with a
given step. The arithmetic prescription is multiplicative on frame changes:
take the jet transform of the starting frame; run the step on sheets and jets;
take jet transform by the terminal inverse frame.

Here pure matrix identities and compatibility with the archimedean model
(one full jet transfer), plus finite place error estimates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
open Curves Continuation MatrixApprox
open scoped Kronecker

variable {α β γ Y : Type*} {m n k : ℕ} {R R' : Type*}

section
variable [CommRing R]

open scoped PowerSeries

/-- Register jet multiplier. -/
def band (α : Type*) [DecidableEq α] (m : ℕ) (H : Matrix Y Y R⟦X⟧) :
    Matrix (Wire α Y m) (Wire α Y m) R :=
  jetMat m ((1 : Matrix α α _) ⊗ₖ H)

end

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Reindex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reindexing and tensor isomorphisms

`RSys.reindex` API, including canonical reindexings for tensor operations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-! ## Reindexing and tensor operations -/

section gl

variable {R n m k n' m' : Type*} [CommRing R]
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']
variable (x : GL n R) (y : GL m R) (z : GL k R)
variable (e : n ≃ n') (f : m ≃ m')

@[simp] lemma glReindex_refl : glReindex (Equiv.refl _) x = x := rfl

@[simp] lemma glReindex_symm_apply (e : n ≃ n') :
    glReindex e.symm (glReindex e x) = x :=
  (glReindex e).symm_apply_apply _

@[simp] lemma glReindex_apply_symm (e : n' ≃ n) :
    glReindex e (glReindex e.symm x) = x :=
  (glReindex e).apply_symm_apply _

end gl

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Actor_Series
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Magnus-coordinate operations for the arithmetic Hoffman argument

We work mostly in principal units of the noncommutative series ring on
two letters. This file collects some substitution calculus, and proves
uniqueness and recovery of normalized conjugators.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic

open Curves Series Function

abbrev PowS (R : Type) [CommRing R] := Words R Bool
abbrev U (R : Type) [CommRing R] := ↥(principal R Bool .top)

variable {R S : Type} [CommRing R] [CommRing S]

/-- The candidate generators in Betti coordinates. -/
def x (i : Bool) : U R := ⟨1 + X i, by simp⟩

theorem x_val (i : Bool) : (x i : U R).val = 1 + X i := rfl

@[simp] theorem x_letter (i j : Bool) :
    (x i : U R).val [j] = if i = j then 1 else 0 := by
  simp [x_val, one_apply, X_apply, eq_comm]

/-- Substitute series for `x`. -/
def send (a : Bool → U R) : PowS R →ₐ[R] PowS R :=
  subst (fun i => (a i).val - 1) (by simp)

@[simp] theorem aug_send (a : Bool → U R) (f : PowS R) : aug (send a f) = aug f :=
  aug_subst ..

def runU (a : Bool → U R) : U R →* U R :=
  ((send a).toMonoidHom.comp (principal R Bool .top).subtype).codRestrict _ (fun f => by
    change aug (send a f.val) = 1
    simp)

theorem val_runU (a : Bool → U R) (f : U R) :
    (runU a f).val = send a f.val := rfl

@[simp] theorem send_X (a : Bool → U R) (i : Bool) :
    send a (X i) = (a i).val - 1 :=
  subst_X ..

@[simp] theorem runU_x (a : Bool → U R) (i : Bool) : runU a (x i) = a i :=
  Subtype.ext (by simp [val_runU, x_val])

@[simp] theorem runU_id (f : U R) : runU x f = f :=
  Subtype.ext (DFunLike.congr_fun (f := send x) (g := AlgHom.id R _)
    (alg_ext_aug (by simp [x_val]) (by simp)) f.val)

/-- Map coefficients. -/
def carry (φ : R →+* S) : U R →* U S :=
  ((map φ).toMonoidHom.comp (principal R Bool .top).subtype).codRestrict _ (fun f => by
    change aug (map φ f.val) = 1
    simp)

def Leading (a : Bool → U R) (t : R) : Prop :=
  ∀ i j, (a i).val [j] = if i = j then t else 0

/-! ## Coordinate projections -/

def mask (i j : Bool) : U R := if j = i then x j else 1

def axis (i : Bool) : U R →* U R := runU (mask i)

@[simp] theorem axis_x (i j : Bool) :
    axis i (x j : U R) = if j = i then x j else 1 :=
  runU_x _ _

theorem axis_val (i : Bool) (f : U R) (w : List Bool) :
    (axis i f).val w = if ∀ j ∈ w, j = i then f.val w else 0 := by
  have hm (v : List Bool) :
      (v.map (fun j => (mask i j : U R).val - 1)).prod =
        if ∀ j ∈ v, j = i then W v else 0 := by
    induction v with
    | nil => simp
    | cons j v ih =>
      rw [List.map_cons, List.prod_cons, ih]
      by_cases e : j = i
      · simp [mask, e, x_val, W_cons, mul_ite]
      · simp [mask, e]
  rw [axis, val_runU, send, subst_apply, Finset.sum_eq_single (⟨w, le_rfl⟩ : Word Bool w.length)]
  · rw [hm]
    dsimp only
    split <;> simp [W_apply]
  · intro v _ h
    have : v.val ≠ w := fun e => h (by ext : 1; exact e)
    rw [hm]
    split <;> simp [W_apply, this]
  · simp

@[simp] theorem axis_replicate (i : Bool) (f : U R) (n : ℕ) :
    (axis i f).val (List.replicate n i) = f.val (List.replicate n i) := by
  simp [axis_val]

theorem axis_eq (i : Bool) (f g : U R)
    (h : ∀ n, f.val (List.replicate n i) = g.val (List.replicate n i)) :
    axis i f = axis i g := by
  refine Subtype.ext (Series.ext fun w _ => ?_)
  rw [axis_val, axis_val]
  split
  · rename_i e; rw [List.eq_replicate_of_mem e, h]
  · rfl

@[simp] theorem axis_twice (i : Bool) (f : U R) :
    axis i (axis i f) = axis i f :=
  axis_eq _ _ _ (by simp)

/-- Algebra conjugation. -/
def ad (d : U R) : PowS R →ₐ[R] PowS R :=
  (MulSemiringAction.toAlgEquiv R (PowS R) (ConjAct.toConjAct
    ((principal R Bool .top).subtype.toHomUnits d))).toAlgHom

/-- Diagonal substitution = substitute the diagonal projection of each series. -/
def dia (a : Bool → U R) : Bool → U R :=
  fun i => axis i (a i)

/-- A normalized pair of conjugators putting both series into single-letter form.
Normalization: the pure-letter coefficients of one conjugator are those of
the other, and both have augmentation 1 (already enforced by the type). -/
structure Solution (b a : Bool → U R) : Prop where
  inter (i : Bool) : b i * dia a i = a i * b i
  norm (i j k : Bool) : axis i (b j) = axis i (b k)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiple zeta values and target statements

Here indices are in the **increasing** convention, so the condition ≥ 2 is on the
last entry. Hoffman words are encoded by `List Bool`, with `false` for 3 and
`true` for 2. Thus the Bool order agrees with the alphabet order 3 < 2 specified
for Lyndon words. See paper 2, `thm:headline`, `thm:mzv-generators`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

variable (E : Type*) [Field E] [Algebra E ℂ]

/-! ## Targets -/

/-- First assertion of `thm:headline`. -/
def PiOddIndependent : Prop :=
  AlgebraicIndependent qbar
    (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3))

/-- The Hoffman basis assertion of `thm:headline`, also recording weight dimensions.
Linear independence here is over all weights simultaneously. -/
def HoffmanBasis : Prop :=
  HoffmanBasisOver ℚ ∧ HoffmanBasisOver qbar

/-- The polynomial-algebra assertions over ℚ and over qbar in
`thm:mzv-generators`. The monomial description in each weight is included as well. -/
def FreeGenerators : Prop :=
  FreeGeneratorsOver ℚ ∧ FreeGeneratorsOver qbar

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_KZ
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Analytic input for the Hoffman argument

The two-letter alphabet here indexes the two forms `dt/t` (false) and
`dt/(t-1)` (true). Words in iterated integrals run in **reverse**
chronological order. (They should not be confused with the other use of
Bool, in *indices* for the Hoffman family.)

`IsKZ` collects the properties of KZ endpoint integrals used here;
`Realization` links them to multiple zeta values.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Filter Topology

/-- Properties of the single-variable family used to identify KZ values. -/
structure IsKZPath (A : Words ℂ Bool) (F : List Bool → ℝ → ℂ) : Prop where
  nil {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : F [] t = 1
  deriv (b : Bool) (w : List Bool) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (F (b :: w)) (F w t / (t - (if b then 1 else 0 : ℂ))) t
  at_zero (w : List Bool) (hw : w.getLast? = some true) :
    Tendsto (F w) (𝓝[>] 0) (𝓝 0)
  regularize (w : List Bool) : RegAt (F w) (A w)

/-- Properties used of the analytic associator. -/
structure IsKZ (A : Words ℂ Bool) : Prop extends IsShuffle A where
  letter (b : Bool) : A [b] = 0
  duality (w : List Bool) : A w = (-1) ^ w.length * A (dual w)
  path : ∃ F, IsKZPath A F

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Actor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic input for the Hoffman argument

We need a certain cocycle and transport of rational relations. The
intended source is absolute Galois acting on a path torsor, at the
prime 2. Think of the straight path δ : 0 → 1 with tangential ends
in the thrice punctured line. Use categorical composition syntax, so
the **rightmost** path is traversed first. Loops based at 0 live in
a noncommutative power-series algebra via Magnus coordinates: the loop
around 0 goes to 1 + X, the loop around 1 (transported via δ) goes
to 1 + Y. The action is recorded by h(σ) for the difference loop
δ⁻¹ σ(δ), and by φ(σ) for the endomorphism on loops based at 0.

Here we isolate the properties used in deducing independence.
Explicit formulas for φ are only needed for a few cyclotomic characters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series

/-- Tuple of word periods together with one extra number. -/
def tuple (A : Words ℂ Bool) (z : ℂ) : Option (List Bool) → ℂ
  | none => z
  | some w => A w

local notation "R" => ℤ_[2]

/-- Cocycle with transport property. -/
structure Actor (A : Words ℂ Bool) (Γ : Type*) [Group Γ] [TopologicalSpace Γ] where
  kz : IsKZ A
  compact : CompactSpace Γ
  ι : R →+* ℂ
  injective : Function.Injective ι

  /-- Cyclotomic character -/
  χ : Γ →* R
  /-- Complex conjugation -/
  c : Γ
  g : Γ
  χ_c : χ c = -1
  χ_g : χ g = 5
  continuous_χ : Continuous χ

  h : Γ → Words R Bool
  φ : Γ → Words R Bool →ₐ[R] Words R Bool
  continuous_h (w : List Bool) : Continuous fun s => h s w
  aug_h (s : Γ) : aug (h s) = 1
  h_one : h 1 = 1
  h_mul (s t : Γ) : h (s * t) = h s * φ s (h t)
  h_c : h c = 1

  aug_φ (s : Γ) (a) : aug (φ s a) = aug a
  φ_ker {s : Γ} (hs : χ s = 1) :
    φ s (1 + X false) = 1 + X false ∧
    h s * φ s (1 + X true) = (1 + X true) * h s
  φ_g :
    φ g (1 + X false) = (1 + X false) ^ 5 ∧
    h g * φ g (1 + X true) = (1 + X true) ^ 5 * h g
  φ_c (b : Bool) : (1 + X b) * φ c (1 + X b) = 1

  /-- From loops to their iterated-integral series -/
  ψ : Words ℂ Bool →ₐ[ℂ] Words ℂ Bool
  aug_ψ (a) : aug (ψ a) = aug a
  ψ_X : ψ (1 + X false) = exp (period • X false)
  ψ_Y : A * ψ (1 + X true) = exp (period • X true) * A

  transfer (s : Γ) (p : MvPolynomial (Option (List Bool)) ℚ) :
    MvPolynomial.aeval (tuple A period) p = 0 →
    MvPolynomial.aeval (tuple (A * ψ (Series.map ι (h s))) (ι (χ s) * period)) p = 0

/-- Assembly node: existence of the cocycle with the required properties. -/
def ActorAssembly : Prop :=
  ∃ (A : Words ℂ Bool) (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ),
    Nonempty (Actor A Γ)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Actor_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Specializing the loop periods

We work with a partial specialization of complex numbers (via its graph).
Under a specialization of all the loop periods coming from a Betti
substitution, we show the torsor calculations are themselves integral
(over the Betti coefficient ring).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic

open Curves Series Function

namespace Graph

variable (g : Graph) {a a' b b' : ℂ}

open scoped ComplexConjugate

/-- Two series specializing one to the other. -/
def Twin (F H : U ℂ) : Prop := ∀ w, g.edge (F.val w) (H.val w)

end Graph

/-! ## Transfer calculation -/

/-- Exponential of a period times an individual letter. -/
def circ (t : ℂ) (i : Bool) : U ℂ := ⟨Series.exp (t • X i), by simp⟩

@[simp] theorem circ_zero (i : Bool) : circ 0 i = 1 := Subtype.ext (by simp [circ])

/-- Complex loop comparison in coordinates. -/
structure LoopModel where
  t : ℂ
  nz : t ≠ 0
  /-- The two positive loop periods -/
  L : Bool → U ℂ
  /-- Two transports *to* the basepoint, relating the tamely normalized
  exponentials to the loops via conjugation -/
  B : Bool → U ℂ
  inter (i) : B i * circ t i = L i * B i
  norm (i j k) : axis i (B j) = axis i (B k)

namespace LoopModel

variable (m : LoopModel)

def A : U ℂ := (m.B true)⁻¹ * m.B false

def psi : PowS ℂ →ₐ[ℂ] PowS ℂ :=
  (ad (m.B false)⁻¹).comp (send m.L)

def psiU (f : U ℂ) : U ℂ :=
  (m.B false)⁻¹ * runU m.L f * m.B false

variable {R : Type} [CommRing R]

/-- The specialization input for one Galois element. -/
structure Switch (e : R →+* ℂ) (g : Graph) (c : R) (z : Bool → U R) : Prop where
  inj : Injective e
  unit : IsUnit c
  t : g.edge m.t (e c * m.t)
  ti : g.edge m.t⁻¹ (e c * m.t)⁻¹
  loop (i) : g.Twin (m.L i) (runU m.L (carry e (z i)))


open scoped ComplexConjugate

end LoopModel

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Action
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filtered series estimates and the commutator calculus

We work with Δ(s) = h(s) − 1, also after change of coefficients
(particularly, reduction mod 2). At the end of this file we have the
filtration IA on the kernel of the character and its additive symbol
maps. We also prepare a technically stronger commutator estimate:
the action on generators may be particularly good for a filtration
where we discard some words. Then in this filtration we can not
only bound Δ of a commutator but compare it to the naive algebra
bracket. This will be useful in characteristic 2 after killing YY.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}

variable {R : Type*} [CommRing R]

abbrev NC (R : Type*) := Words R Bool
abbrev Change (R : Type*) [CommRing R] := NC R →ₐ[R] NC R

section filtration

def High (P : Probe) (n : ℕ) (f : NC R) : Prop :=
  ∀ w, P.sees w → P.rank w < n → f w = 0

variable {P : Probe} {f g : NC R}

namespace High

@[simp] theorem bot : High P 0 f := fun _ _ hl => (Nat.not_lt_zero _ hl).elim

@[simp] theorem zero : High P n (0 : NC R) := fun _ _ _ => zero_apply _

end High

def allWords : Probe where
  sees _ := True
  factor := fun _ => ⟨trivial,trivial⟩
  rank := List.length
  rank_add _ _ := List.length_append

/-- Rank here is ordinary length. -/
def SeesLength (P : Probe) : Prop := P.rank = List.length

def Aug (F : Change R) := ∀ i, aug (F (X i)) = 0

end filtration

section change

variable (ρ : ℤ_[2] →+* R)

def Δ (s : Γ) : NC R := Series.map ρ (a.h s) - 1

abbrev delta (s : Γ) : NC ℤ_[2] := a.Δ (.id _) s

@[simp] theorem aug_Δ (s) : aug (a.Δ ρ s) = 0 := by simp [Δ,a.aug_h]

@[simp] theorem Δ_one : a.Δ ρ 1 = 0 := by simp [Δ,a.h_one]

@[simp] theorem Δ_c : a.Δ ρ a.c = 0 := by simp [Δ,a.h_c]

@[simp] theorem map_delta (s) : Series.map ρ (a.delta s) = a.Δ ρ s := by
  simp [delta,Δ]

def act (s : Γ) : Change R :=
  Series.subst (fun i => Series.map ρ (a.φ s (X i))) (by simp [a.aug_φ])

/-- Controlled action on inertia. -/
def Inertia (s : Γ) (P : Bool → NC R) : Prop :=
  a.act ρ s (1 + X false) = P false ∧
  (1 + a.Δ ρ s) * a.act ρ s (1 + X true) = P true * (1 + a.Δ ρ s)

variable {a ρ} {P : Probe}

variable (a ρ) in
def Near (s : Γ) (P : Probe) (d : ℕ) : Prop :=
  ∀ i, High P (d+1) (a.act ρ s (X i) - X i)

end change

/-- Filtration on the kernel. -/
structure IA (d : ℕ) (s : Γ) : Prop where
  ker : a.χ s = 1
  ord : (a.delta s).OrderGE d

@[simp] theorem ia_one : a.IA d 1 := ⟨by simp, by simp [delta]⟩

section scale

/-- Scale both letters. -/
def scale (r : R) : Change R :=
  Series.subst (fun i => r • X i) (by simp)

@[simp] theorem scale_X (r : R) (i) : scale r (X i) = r • X i := subst_X ..

end scale

end Actor

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Confluence
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.OrderGE.zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_subst _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_equivFun _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_repr _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_principal_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.constr_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.mem_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_succ_iff _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.tail_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Confluence relation

Based on Minoru Hirose, *Confluence relations, Hoffman basis over
ℤ_(2), and the Deligne–Drinfeld conjecture*, arXiv:2610.23719.

Here we deduce the needed relation from differential equations.
Namely, for a homogeneous legal kernel element supported on safe
words, the merged value belongs to twice the lattice of associator
coefficients of that weight. Indeed, by the merger bound, that
value is the regularized limit; meanwhile by recursion, the whole
function can be expressed as a combination of KZ path functions
with coefficients in twice the lattice.

We also record here the realization formula for actual multiple zeta
values.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves

variable {A : Words ℂ Bool}

/-! ## Spaces -/

/-- Module spanned by coefficients in a weight. -/
def coeffSpace (R : Type*) [CommRing R] [Algebra R ℂ] (A : Words ℂ Bool) (n : ℕ) :=
  Submodule.span R (A '' {w | w.length = n})

variable {x y : ℂ} {m n : ℕ}

namespace Confluence

open Filter Topology Letter

def evenSpace (A : Words ℂ Bool) (n : ℕ) : Submodule ℤ ℂ :=
  Ideal.span {(2:ℤ)} • coeffSpace ℤ A n

/-! ## Specialization at 0 -/

def mergedValue (A : Words ℂ Bool) := extend (fun w => A (w.map merge))

@[simp] theorem merged_word (A : Words ℂ Bool) (w : W) :
    mergedValue A (word w) = A (w.map merge) := extend_word ..

variable {P : Poly} {p : W → Prop}

def polylog (P : Poly) (t : ℝ) : ℂ := extend G P t

def initial (A : Words ℂ Bool) (P : Poly) : ℂ := mergedValue A (proj P)

/-! ## Integrating -/

/-- Sums of positive-length path functions with even coefficients. -/
inductive Expansion (A : Words ℂ Bool) (F : List Bool → ℝ → ℂ) (n : ℕ) :
    (ℝ → ℂ) → Prop
  | zero : Expansion A F n 0
  | term {c : ℂ} {m : ℕ} {w : List Bool}
      (hc : c ∈ evenSpace A m) (hw : w.getLast? = some true) (hn : m + w.length = n) :
      Expansion A F n (fun t => c * F w t)
  | add {f g} : Expansion A F n f → Expansion A F n g → Expansion A F n (f+g)
  | congr {f g} : Expansion A F n f → Set.EqOn f g (Set.Ioo 0 1) → Expansion A F n g

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Spanning
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spanning by Hoffman words

We finish the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.
The induction counts odd entries in an arbitrary positive index.
The excess condition and gap condition in our combinatorial
reduction ensure a strict improvement for all terms not yet
Hoffman (after an integral shuffle regularization and duality).

We also set up some convenient combinatorics for later use.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves

variable {A : Words ℂ Bool}

theorem IsKZ.replicate (h : IsKZ A) (b : Bool) {k : ℕ} (hk : k ≠ 0) :
    A (List.replicate k b) = 0 := by
  have hf := h.factorial_mul_replicate b k
  rw [h.letter, zero_pow hk] at hf
  exact (mul_eq_zero.mp hf).resolve_left (by exact_mod_cast k.factorial_ne_zero)

/-! ## Words with gaps -/

/-! ## Integral regularization -/

/-! ## Hoffman words -/

open Confluence

/-! ## The generators -/

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Orbit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Functions on the period orbit

The IA filtration gives translations in successive weights.
Orbit points satisfy all rational relations of the initial values.
Using this in weight ≤ 2 gives important seed information on the
cocycle. In depth one we obtain a more precise transformation law
for the displacements; we only need to know the law along certain
elements, for which we can explicitly calculate the transformed loop
generators.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}


def Z (s : Γ) := A * a.ψ (1 + a.Δ a.ι s)

@[simp] theorem Z_one : a.Z 1 = A := by simp [Z]

@[simp] theorem Z_c : a.Z a.c = A := by simp [Z]

/-! ## First terms -/

/-- Bracket of the two letters. -/
def bracketXY (R : Type*) [CommRing R] : NC R :=
  W [false,true] - W [true,false]

@[simp] theorem map_bracket {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) :
    Series.map ρ (bracketXY R) = bracketXY S := by simp [bracketXY]

/-! ## Depth one -/

def depth : Probe where
  sees _ := True
  factor := fun _ => ⟨trivial,trivial⟩
  rank := List.count true
  rank_add _ _ := List.count_append

/-- A prescribed form for the loop formulas. -/
structure Twist (L : ℂ) (B : NC ℂ) (F : Change ℂ) : Prop where
  augFn : Aug F
  one : aug B = 1
  dep : High depth 1 (B - 1)
  x : F (1 + X false) = exp (L • X false)
  y : B * F (1 + X true) = exp (L • X true) * B

def Acts (s : Γ) (k : ℂ) : Prop :=
  Twist (k * period) (a.Z s) (a.ψ.comp (a.act a.ι s))

variable {a}

section displacement

/-- Displacement function. -/
def move (a : Actor A Γ) (w : List Bool) (s : Γ) := a.Z s w - A w

end displacement

end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Lead
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characteristic-two triangular test

This is a key combinatorial step of the independence proof. Working at
2 in the *Magnus* series, we track a leading word in the displacement
of a path. Commutation with Y modulo YY is part of the leading-symbol
test. This both kills the correction in the group commutator (so the
symbols simply undergo ordinary Lie bracket modulo YY) and forces
triangularity calculations onto the block alphabet.

Sources and approach are discussed in the Hoffman overview.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}


abbrev SF := NC F

abbrev shadow (s : Γ) : SF := a.Δ red s

def visible : Probe where
  sees := Gap true
  factor h := ⟨h.left,h.right⟩
  rank := List.length
  rank_add _ _ := List.length_append

local notation "Y₀" => (X true : SF)

def adY (f : SF) := Y₀ * f - f * Y₀

structure Tri (f : SF) (u : List Bool) : Prop where
  ord : f.OrderGE (weight u)
  central : High visible (weight u + 1 + 1) (adY f)
  pivot : f (symbol u) = 1
  lower {v} (hw : weight v = weight u) (lt : v < u) : f (symbol v) = 0

/-! ## Integral lifting

For the degree n IA layers, tests of triangularity imply full
surjectivity on designated coordinates. Smaller-degree lifting and
_detection_ (the condition that these coordinates on IA are complete
in each degree) in turn permit construction of the new tests. This is
the group-theoretic side of our induction.
-/

def Flat (n : ℕ) (s : Γ) : Prop := a.delta s (code [n]) = 0

/-- Tests in degree n (for n ≥ 3). -/
def Tests (n : ℕ) : Prop := ∀ l : Ly, degLy l = n →
  ∃ s, a.IA n s ∧ Tri (a.shadow s) l.1 ∧ (Several l → a.Flat n s)

/-- Detection through the Lyndon coordinates in degree n. -/
def Detection (n : ℕ) : Prop := ∀ s, a.IA n s →
  (∀ l, degLy l = n → a.delta s (ordinary l) = 0) →
  a.IA (n+1) s

end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Independence
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The independence induction

Here the triangular test, the arithmetic transfer, and the
Hoffman spanning argument meet.

At weight n:

* We first produce triangular test elements for Lyndon words,
  using the preceding weights (including detection to control
  the lift through the last two layers).
* Hence we have enough translations to prove independence of
  Lyndon coordinates through weight n.
* Hence by counting and spanning we have polynomial expressions
  in those coordinates. Transferring those rational identities gives
  detection at weight n, completing the induction.

Finally we repeat the independence step replacing Lyndon coordinates
in the single-three sector with ordinary zeta coordinates. We obtain
movement in depth one by using the polynomial expressions (to see
nonconstancy), complex conjugation, and a separation of weights.
Meanwhile the tests in the multiple-three sector can be lifted even
under the extra constraint of no depth-one movement at the weight
in question. This gives the requisite translations again.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves
namespace Actor

open MvPolynomial

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {I : Type*} {n : ℕ}

/-- Freedom to vary this coordinate with earlier or simultaneous
coordinates fixed. -/
def Rich (L : Ly → List Bool) (l : Ly) : Prop :=
  ∀ s, {z | ∃ t, a.Z t (L l) = z ∧
    ∀ j, degLy j ≤ degLy l → j ≠ l → a.Z t (L j) = a.Z s (L j)}.Infinite

/-! ## The modified family -/

/-! ## Deductions -/

end Actor

open IntermediateField

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Kalman
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The label game

Shared by papers 2, 4 and 5. For context see paper 1 Sections D,L,S (the
sensors and their use in de Rham rigidity); we use a different multistep
strategy in a setting of unipotent curve transports. The mathematical
idea of the game is elementary control over a finite field, iterated many
times. The main point of this interface is to isolate the control argument
from the sensor construction and price obstruction.

The labels are points in the Betti lattice mod a fixed modulus. To simplify
normalizations at infinity we work with their **numerators** (divide by the
modulus on passage from a label lift to a point in a real torus). A single
move of the game includes a simultaneous Galois conjugation on all labels,
followed by small label corrections, individually. One may restrict the
conjugation to a chosen positive density event; the adversary is free to
choose the actual conjugating element within that event.

`Obstacle` is the quantitative interface on the sensor side. It roughly
says that if we start with a grid transverse to a functional, then there
is no winning strategy (i.e. no way to make the labels coalesce) in which
all the corrections are in the direction of a short approximate zero.
`Rigid` is the corresponding interface on the application side; a much
easier condition on an orbit span is enough in place of the winning
strategy.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Arith Matrix

/-! ## Scale choices

Very generous exponents; all applications use unbounded `s`. The
definitions of large parameters are opaque; e.g., use `digits_def`
to unfold when needed.
-/

variable (s : ℕ) (p : Nat.Primes) (K : IntermediateField ℚ ℂ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Numerical tests common to both interfaces.

* `f`: an algebraic de Rham functional, with coordinates in `K` and
  logarithmic height bounded by `B`.
* `e`: a short integral Betti vector with tiny evaluation.
* `v`: an integral Betti vector whose evaluation, on the contrary, is
  well separated from zero. We will start with all multiples of `v`
  at the game modulus.
-/
structure Test (P : GL ι ℂ) (B : ℝ) (f : ι → qbar) (e v : ι → ℤ) : Prop where
  dim_le : Fintype.card ι ^ 2 ≤ s
  prime_le : p.val ≤ s
  field_le : Module.finrank ℚ K ≤ 2 ^ s
  height_ge : 1 ≤ B
  defined_over (i : ι) : (f i : ℂ) ∈ K
  height_le : affineHeight f ≤ B
  impulse_le (i : ι) : ‖e i‖ ≤ 2 ^ s
  tiny : ‖(fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))‖ ≤
    Real.exp (-(precision s * B))
  lift_le (i : ι) : ‖v i‖ * (alphabet s : ℝ) ^ 100 ≤ level s p
  separation : Real.exp (-B) ≤
    ‖(fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (v i : ℂ)))‖

/-- Linear span of the orbit of `e` modulo `primary s p`. -/
def reachable (gal : GK K →* GL ι (ZMod (level s p))) (e : ι → ℤ) :
    Submodule (ZMod (primary s p)) (ι → ZMod (primary s p)) :=
  Submodule.span _ (Set.range fun g =>
    ((gal g).val.map (project s p)) *ᵥ (fun i => (e i : ZMod (primary s p))))

/-- Quantitative rigidity test: the orbit of a tiny direction cannot span
a transverse direction, even modulo the primary part. -/
def Rigid (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (B : ℝ) : Prop :=
  ∀ f e v, Test s p K P B f e v →
  (fun i => (v i : ZMod (primary s p))) ∉ reachable s p K gal e

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Kalman_Game
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A digital winning strategy

Think of eliminating one p-adic digit at a time — not in the full lattice
but in the **reachable module** L, which need not be saturated.

On a layer p^j L / p^(j+1) L, the directions p^j g·e span by definition.
Use a bound on the layer cardinality twice:

* We only need a bounded number of such directions.
* We can arrange (with the required Haar mass) to swing any chosen
  direction into the controllable position p^j e.

Thus if the labels are in the span of k directions, one move puts them
in the span of k−1 (the others in the swung frame).

At the end everything is zero modulo the primary part of the modulus;
the terminal width easily covers the rest.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman

open Matrix Arith Function Submodule


/-! ## Two uses of torsion counting -/

variable {ι : Type} [Fintype ι]

variable {s : ℕ} {p : Nat.Primes} {K : IntermediateField ℚ ℂ}

/-! ## A covering lemma -/

/-! ## Layers -/

structure Plant (s : ℕ) (p : Nat.Primes) (K : IntermediateField ℚ ℂ)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  gal : GK K →* GL ι (ZMod (level s p))
  e : ι → ℤ
  continuous : Continuous gal
  mass : Real.exp (-((s:ℝ)^2)) ≤ ((↑(p.val ^ Fintype.card ι) : ℝ) * Module.finrank ℚ K)⁻¹

namespace Plant

variable [DecidableEq ι] (V : Plant s p K ι)
local notation "R" => ZMod (primary s p)

def act (g : GK K) : (ι → R) →ₗ[R] (ι → R) :=
  ((V.gal g).val.map (project s p)).mulVecLin

def impulse : ι → R := fun i => (V.e i : R)

/-- Scaled impulse in a moved frame. -/
def dir (j : ℕ) (g : GK K) : ι → R :=
  ((p.val : R)^j) • V.act g V.impulse

def layer (j : ℕ) : Submodule R (ι → R) :=
  span _ (Set.range (V.dir j))

variable (j : ℕ)

/-! ## Packets -/

def packet {k : ℕ} (w : Fin k → GK K) : Submodule R (ι → R) :=
  V.layer (j+1) ⊔ span R (Set.range (V.dir j ∘ w))

end Plant

/-! ## Estimates -/

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Lower
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading test and lower bound -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith MixedTate.Kalman Matrix
open Real (exp)

variable {b : Type} [Fintype b]

/-- Basic test data: the common hypotheses in rigidity and amplification arguments. -/
structure Admissible (s : ℕ) (K : IntermediateField ℚ ℂ)
    (B : ℝ) (f : b → qbar) (e : b → ℤ) : Prop where
  dim_le : Fintype.card b ^ 2 ≤ s
  field_le : Module.finrank ℚ K ≤ 2 ^ s
  height_ge : 1 ≤ B
  defined_over (i : b) : (f i : ℂ) ∈ K
  height_le : affineHeight f ≤ B
  impulse_le (i : b) : ‖e i‖ ≤ 2 ^ s

variable [DecidableEq b]

def reading (P : GL b ℂ) (f : b → qbar) (e : b → ℤ) : ℂ :=
  (fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Rep
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The contragredient affine representation

We use the contragredient of `AGL.sym`: a module of polynomials.
There is a linear-invariant reading (constant term) which after translations
probes all coordinates.

After substituting many copies of the original space, this representation can
test arbitrary polynomial relations in a linear automorphism's entries. See
`rho`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix Groups PolyAction

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)

/-- Representation of affine transformations on polynomial coefficients. -/
def rep : AGL ι R →* GL (Mon ι d) R :=
  glDual.comp (AGL.sym d)

/-- Restrict to linear transformations. -/
def lin : GL ι R →* GL (Mon ι d) R :=
  (rep d).comp AGL.linear

/-- Restrict further to a product of copies of the same transformation. -/
def rho : GL ι R →* GL (Mon (ι × ι) d) R :=
  (lin d).comp (glCopies ι)

open MvPolynomial (bind₁)

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Drive
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Drive rigidity: outputs for the orbit and measure arguments -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Drive MixedTate.Kalman

/-- Qualitative regime: for fixed degree test and prime, the rigidity test
holds (at all large scales and then all large height budgets). -/
def DRigid : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [DecidableEq ι] [Fintype ι] (V : Vertex K ι),
    V.Ready False → Continuous V.gal →
    ∀ (d : ℕ) (p : Nat.Primes),
      ∀ᶠ s in Filter.atTop, ∀ᶠ B in Filter.atTop,
        Rigid s p K (rho d V.P) ((rho d).comp (V.galMod (level s p))) B

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The mobile sensor: statement -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open Arith
open MatrixApprox

variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}

/-! ### Admissible data -/

/-- Use local height bounds on actual specializations over the complete fields. -/
def Charge (H : ℝ) (Bound : Emb qbar → ℝ → Prop) : Prop :=
  ∃ h : Emb qbar → ℝ, Emb.light h ∧ (∀ v, 0 ≤ h v) ∧ Emb.mean qbar h ≤ H ∧
    ∀ v, Bound v (h v)

structure World.Valid [Fintype J] (w : World B c J) : Prop where
  P_bound : ∀ v, GLBound c.s (w.P v)
  reader : ∀ x : B → ℂ, ((w.P true).val *ᵥ x) w.r = x w.r
  H_ge : c.goodPrec ≤ w.H
  height : Charge w.H fun v h =>
    ∀ u, UnitBound u → ∀ p a, MatSmall h (w.atPlace v.cHom u p a)

def Samples.Valid (z : Samples B c) : Prop :=
  Charge c.ℓ fun v h =>
    ∀ u, UnitBound u → ∀ s i, ‖z.atPlace v.cHom u s i‖ ≤ exp h

/-! ### The collapse game -/

variable [Fintype J] [DecidableEq J]

/-! ### Amplified good behavior (for quantitation)

A variant less demanding on good precision versus grid separation.
The labels themselves must be very small, and the moves must permit a
second, finer localization (with larger frames) at the good parameters.
-/

/-- Same as the move simulation in `Good`, at specified parameters. -/
def World.GoodAt (w : World B c J) (u : w.Param → ℂ) : Prop :=
  ∃ (T : B → GL B ℤ) (p : B → Equiv.Perm J),
    (∀ a, GLBound c.s (T a)) ∧
    (∃ L : Matrix B B ℂ, MatSmall c.s L ∧ L * reads w.r T = 1) ∧
    (∀ a i, w.handle true (p a i) = glCast _ (T a) * w.handle false i) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u false a)
        (w.ideal false (T a) (p a))) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u true a)
        (w.ideal true (T a)⁻¹ (p a).symm))

/-- The approximation in `Localizes`, at specified parameters and budgets. -/
def World.LocalAt (w : World B c J) (u : w.Param → ℂ) (frame precision : ℝ) : Prop :=
  ∃ F : Bool → J → GL B ℤ,
    (∀ v i, GLBound frame (F v i)) ∧
    ∀ v a, ∃ U : Matrix J J ℂ,
      (∀ i j, U i j ≠ 0 →
        glCast _ (F (!v) i * (F v j)⁻¹) = w.handle (!v) i * (w.handle v j)⁻¹) ∧
      Near (c.moveRank B J) (-precision) (w.atPlace refHom u v a)
        (w.fromFrames v F U)

def World.GoodAmp (w : World B c J) (F U : ℝ) : Prop :=
  ∃ u : w.Param → ℂ, w.GoodAt u ∧
    (∀ v a, MatSmall U (w.atPlace refHom u v a)) ∧
    w.LocalAt u F ((c.k:ℝ)^100 * U)

structure Config.ValidAmp (c : Config) (F U : ℝ) : Prop where
  frame : (c.s:ℝ)^250 ≤ F
  level : exp (100 * F) ≤ c.n
  ample : c.goodPrec ≤ U

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_World
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Label game via mobile sensor: statements

We state the two laws deduced from the `MobilePrinciple` and
`AmpPrinciple` respectively. The first is for qualitative rigidity
(and feeds into P5), while the second is for quantitation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp)

abbrev cfg (s : ℕ) (p : Nat.Primes) (B : ℝ) : Config where
  s
  k := alphabet s
  n := level s p
  ℓ := overhead s B

/-- World conditions at which we can apply both laws. -/
structure WorldInputs {s p B}
    {K : IntermediateField ℚ ℂ}
    {b : Type} [Fintype b] [DecidableEq b]
    {J : Type} [Fintype J] [DecidableEq J]
    (w : World b (cfg s p B) J) (gal : GK K →* GL b (ZMod (level s p))) : Prop where
  card_le : (Fintype.card J : ℝ) ≤ exp (overhead s B)
  valid : w.Valid
  capped : w.H ≤ hcap s B
  localizes : w.Localizes
  remarks : ∀ σ : GK K, w.Remarks σ (gal σ)

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

namespace GLBound

variable [Fintype B] [DecidableEq B]

section
variable {R : Type} [CommRing R] [Norm R] {g : GL B R}

lemma mat (h : GLBound r g) : MatSmall r g.val := h.1

end

end GLBound

namespace Layout

variable {n : ℕ}

variable [NeZero n]

variable {e : Layout}

/-- A finite collection for expansion tags (frames, carries, guesses). -/
@[ext]
structure Tile (e : Layout) (r : ℝ) where
  frame : GL e.B ℤ
  carry : e.B → ℤ
  guess : e.Carry
  frame_bnd : GLBound r frame
  carry_bnd : VecSmall r carry

end Layout

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Graph
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_fst _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.perm_dress
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hyperplane samples

A family of sample data for the mobile sensor. At each label we want to
allow the full range of de Rham inputs in a hyperplane kernel. The
hyperplane can itself be parametrized, but by common parameters across
all samples (useful in the p-adic application).

`graph` is the simpler case of a single hyperplane. The main result
`exists_good_graph` says good sample behavior follows from having enough
torsion labels transverse (in an archimedean sense) to this hyperplane.
The proof transports a grid by elementary linear algebra. All size
assumptions are explicit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix MatrixApprox
open MvPolynomial (C X eval₂Hom)
open Real (exp log)

variable {B : Type} [Fintype B]

variable {τ : Type} [Fintype τ]

abbrev Labels (B : Type) [Fintype B] (c : Config) :=
  Sample B c → B → ZMod c.n

/-- Sample family. One parameter tuple chooses a single linear form in
the span of the rows of `F`. The de Rham inputs, attached to different
samples, belong to the common kernel. -/
def family (c : Config) (F : Matrix τ B qbar) (l : Labels B c) : Samples B c where
  label := l
  Param := τ ⊕ (Sample B c × Bool × B)
  η s := skew
    ((fun i => X (Sum.inl i)) ᵥ* F.map C)
    (fun i => X (Sum.inr (s, false, i))) (fun i => X (Sum.inr (s, true, i)))

variable {c : Config} {l : Labels B c}

section Formula
variable {F : Matrix τ B qbar} {K : Type} [Field K]
variable (σ : qbar →+* K)

@[simp] theorem family_label (F : Matrix τ B qbar) (l : Labels B c) :
    (family c F l).label = l := rfl

end Formula

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_WorldProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# World rigidity: interpreting the label game

The `MobilePrinciple` (respectively `AmpPrinciple`) is violated if we can find
samples that are simultaneously good and collapsing.

* Choose the `graph` samples, allowing **all** de Rham inputs annihilated
  by the test functional. Good sample behavior now just needs many distinct
  readings from a short set of lift vectors; the graph lemma lets us
  coordinate these into a high-dimensional grid.
* A winning strategy collapses the samples via tiny shifts. After a Galois
  action and return to the reference marking the de Rham inputs are still
  in the same kernel (coefficients fixed). Thus to make the shift of
  labels by a multiple of the impulse, we just need to correct back into
  that kernel after the compensating change to the de Rham vectors. This
  is a high-precision correction because reading the impulse gives almost
  zero!
* Ordinary test: multiples of the transverse vector give the distinct readings.
* Amplification test: use multiples of the impulse itself. The small
  separation is adequate here, and now a winning strategy *always* exists
  by the control law. This is what forbids readings of the borderline size.

All dependencies on numerical scale inequalities are isolated in
`WorldScales`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)

structure WorldBounds (s : ℕ) (p : Nat.Primes) (B : ℝ)
    (b : Type) [Fintype b] : Prop where
  valid : (cfg s p B).Valid b
  validAmp : (cfg s p B).ValidAmp (ampFrame s) (ampU s B)
  cap_margin : exp ((s:ℝ)^40) * (cfg s p B).goodPrec ≤ hcap s B
  log_alphabet : log (alphabet s) ≤ exp s
  log_level : log (level s p) ≤ exp s
  fixed_lift : (2:ℝ)^s * (alphabet s:ℝ)^100 ≤ level s p
  ell : 10 * bits s B + log (level s p) ≤ overhead s B
  ample : overhead s B ≤ precision s * B
  plane : (lastWidth s:ℝ) ≤ (cfg s p B).planeCount
  tiny : (primary s p:ℝ) * 2^s / level s p ≤ (cfg s p B).tiny
  step : (cfg s p B).stepPrec (hcap s B) + bits s B ≤ precision s * B
  grid : ((cfg s p B).D b : ℝ) ≤ (alphabet s:ℝ)^100
  ampLift : ((cfg s p B).D b : ℝ) * 2^s / level s p ≤ exp (-100 * ampFrame s)

def WorldScales : Prop :=
  ∀ᶠ s in Filter.atTop,
    ∀ (p : Nat.Primes), p.val ≤ s →
    ∀ B : ℝ, 1 ≤ B →
    ∀ (b : Type) [Fintype b] [Nonempty b], Fintype.card b ≤ s →
      WorldBounds s p B b

end OAI.NumberTheory.Transcendence.LoopD

end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Engine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_fst _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.perm_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From path-drive gates to period rigidity

We build worlds on the contragredient affine representation (the polynomial
space): the two vertices are identical, comparisons and Galois action induced
by linear transformations. A translation followed by the constant-term
reading allows polynomial evaluation; this supplies enough probes by elementary
interpolation. A single gate for a moderate-complexity representation supplies
all the move matrices, simultaneously at two localization scales.

Combining with the world laws gives both rigidity in the label game and
measures (amplified case).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix MatrixApprox Mobile Arith PolyAction Drive MixedTate.Kalman Filter
open Real (exp log)
open Fintype (card)

namespace Engine

/-! ## Scalar bookkeeping -/

section

def regCost (ι : Type) [Fintype ι] (c : Config) (H : ℝ) : ℝ :=
  cost (ι ⊕ ι ⊕ ι) (c.D ι) H

/-- Bounds used in the drive-to-world construction. `c` is the drive cost
constant; `C` the original comparison log bound. -/
structure Bounds (ι : Type) [Fintype ι] (C c d s : ℕ) (p : Nat.Primes) (B : ℝ) : Prop where
  n_ge : 2 ≤ level s p
  lo_ge : 2 ≤ small s
  lo_ge' : d ≤ small s
  hi_ge : small s ≤ large s
  comparison : cost ι d C ≤ s
  probe : cost ι d d ≤ s
  reads_inv : card (Mon ι d) * (log (card (Mon ι d)) + cost ι d d) ≤ s
  degree : (cfg s p B).D (Mon ι d) * d ≤ large s
  complexity : regCost (Mon ι d) (cfg s p B) (cost ι d 0) ≤ large s
  jets_ge : B ≤ jets s B
  jets_poly : (level s p * large s * large s)^c ≤ jets s B
  aux : ((level s p : ℝ) * large s)^c * jets s B ≤ exp (overhead s B)
  h_ge : (cfg s p B).goodPrec ≤ hcap s B
  height : (c:ℝ) * jets s B * log ((level s p : ℝ) * large s * large s) ≤ hcap s B
  good : (cfg s p B).goodPrec ≤ jets s B
  action : regCost (Mon ι d) (cfg s p B) (actionCost (Mon ι d) s) + 1 ≤ ampU s B
  rank : (small s : ℝ)⁻¹ ≤ (cfg s p B).rankRatio
  lo_frame : cost ι d (c * log (small s)) ≤ (cfg s p B).frameBound
  lo_loc : (cfg s p B).stepPrec (hcap s B) ≤ (small s : ℝ) * jets s B
  hi_frame : cost ι d (c * log (large s)) ≤ ampFrame s
  hi_loc : (alphabet s : ℝ)^100 * ampU s B ≤ (large s : ℝ) * jets s B

def EngineScales : Prop :=
  ∀ (ι : Type) [Fintype ι] (C c S : ℕ),
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s → S ≤ s ∧
      ∀ p : Nat.Primes, p.val ≤ s → ∀ B : ℝ, 1 ≤ B → Bounds ι C c d s p B

end

/-! ## Representation costs -/

variable {ι : Type} [Fintype ι] {d : ℕ} {H : ℝ}

variable [DecidableEq ι]

section
variable {c : Config}

def request (d : ℕ) (c : Config) :
    AGL ι ℂ →* Matrix (Joint (Mon ι d) c) (Joint (Mon ι d) c) ℂ where
  toFun g := registerMat c (rep d g).val
  map_one' := by simp [registerMat, fromBlocks_one]
  map_mul' g h := by simp [registerMat, ← affMat_mul_linear, fromBlocks_multiply]

end

/-! ## Spanning probes by evaluating on a grid -/

def paths (x : Mon ι d → ι → ℤ) (a : Mon ι d) : GL (Mon ι d) ℤ :=
  rep d (AGL.shift (x a))

/-! ## Building the world -/

variable {K : IntermediateField ℚ ℂ}

variable {V : Vertex K ι} {C c s : ℕ} {p : Nat.Primes} {B : ℝ}

/-! ## Consequences -/

/-- A matrix pair supported by a good world. -/
def Supported (s : ℕ) (p : Nat.Primes) (B : ℝ) (P : GL ι ℂ)
    (gal : GK K →* GL ι (ZMod (level s p))) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (w : World ι (cfg s p B) J), w.P false = P ∧ WorldInputs w gal ∧
      w.GoodAmp (ampFrame s) (ampU s B)

variable {Q : Prop}

/-- Package the uniformity. -/
def Supply (Q : Prop) (P : GL ι ℂ)
    (gal : GK K →* GL ι (ZMod (level s p))) : Prop :=
  ∃ B₀ : ℝ, 1 ≤ B₀ ∧ (Q → B₀ = 1) ∧ ∀ B ≥ B₀, Supported s p B P gal

end Engine

open _root_.OAI.NumberTheory.Transcendence.LoopD.Engine

end OAI.NumberTheory.Transcendence.LoopD
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Qual
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Qualitative de Rham stability, drive version

This is the analogue of D needed for the second paper; also used for
qualitative results related to papers 3, 4. It holds for the drive comparison
matrix directly. This interface is deliberately independent of motives,
algebraic groups, Hodge theory and of specific constructions of drives.
-/

section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix MvPolynomial

/-- Right stability of algebraic relations of the comparison matrix.
No extension of the field is necessary; one can use *any* absolute Galois
element. (Allows any prime and any embedding of the p-adics.) -/
def DQual : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [DecidableEq ι] [Fintype ι]
    (V : Drive.Vertex K ι),
  V.Ready False → Continuous V.gal →
  ∀ f : MvPolynomial (ι × ι) K,
    aeval (fun i => V.P.val i.1 i.2) f = 0 →
  ∀ (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) (σ : GK K),
    aeval (fun i =>
      (V.P * GeneralLinearGroup.map (e.comp (ZHat.proj p)) (V.gal σ)).val i.1 i.2) f = 0

end OAI.NumberTheory.Transcendence.LoopD
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Transfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial tests of the comparison matrix

We pass from linear readings in the contragredient polynomial representation
to arbitrary polynomial tests of the comparison matrix itself.

* Up to multinomial factors, a single integral vector in the polynomial
  representation encodes the monomials in entries of the inverse matrix.
* Qualitative rigidity then gives stability of **all** polynomial relations
  by the absolute Galois action (on the Betti side).
* The amplified lower bound similarly gives the linear hybrid measure, and
  in particular the quantitative conclusion needed for curve periods.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix Groups MvPolynomial PolyAction Arith
open Real (exp log)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-! ## Trace vector -/

namespace Trace

def weight {σ : Type} (m : Mon σ d) : ℕ := m.val.multinomial

/-- Universal integral pulse, the coefficients of the truncated geometric
series of the trace. -/
def seed (ι : Type) [DecidableEq ι] (d : ℕ) : Mon (ι × ι) d → ℤ :=
  fun m => weight m * evalVec d (fun i => if i.1 = i.2 then 1 else 0) m

/-- Dual coordinates to read the evaluation of p from that pulse. -/
def test (d : ℕ) (p : MvPolynomial (ι × ι) qbar) (m : Mon (ι × ι) d) : qbar :=
  p.coeff m.val / weight m

end Trace

/-! ## Qualitative stability -/

open MixedTate.Kalman

/-! ## Quantitative estimate

We pick the parameters of the test for evaluating a polynomial of degree ≤ J and
coefficient field degree ≤ 2^J: d is J rounded up, s is a large power of d+2.
Thus s dominates the threshold to use the amplified lower bound, the dimension
cost associated to recovery of the evaluation (monomial count), the log of the
joint field degree (including base field), and the factorial loss above. Finally
rewrite the precision at scale s as a linear hybrid bound.
-/

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Clock
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox

variable {e : Layout}

/-- Data underlying a localization. -/
structure Net (w : e.WorldData) (R : ℝ) where
  F : Bool → e.J → GL e.B ℤ
  U : Bool → e.B → Matrix e.J e.J ℂ
  wide : (e.s : ℝ) ≤ R
  bounded : ∀ v i, GLBound R (F v i)
  valid : w.Valid
  active v a i j : U v a i j ≠ 0 →
    glCast e.Z (F (!v) i * (F v j)⁻¹) =
      w.handle (!v) i * (w.handle v j)⁻¹

variable {w : e.WorldData} {R : ℝ}

namespace Net
variable (f : Net w R)

/-- Map from handle coordinates to the flat frame. -/
def port (v : Bool) (j : e.J) : GL e.B e.Z :=
  (glCast e.Z (f.F v j))⁻¹ * w.handle v j

end Net

namespace ClockShift
variable (f : Net w R) (d : e.SampleIdx → e.B → ℤ)

/-- Clock in the finite flat frame. -/
def tick (k : GL e.B e.Z) (i : e.Slot) : e.B → e.Z :=
  k • (i.S *ᵥ reduce e.n (d i.tag))

/-- Integral vector used for the change, in Betti coordinates. -/
def jump (v : Bool) (s : e.Sector) : e.B → ℤ :=
  f.F v s.2 • sawVec (10 * R) (tick d (f.port v s.2) s.1)

def offset (v : Bool) (s : e.Sector) : e.B → ℂ :=
  -(w.P v • frac e.n (jump f d v s))

def slot (r : ℝ) (k : GL e.B e.Z) : Equiv.Perm e.Slot where
  toFun i :=
    { i with u := i.u + k⁻¹ • reduce e.n (sawVec (10 * r) (tick d k i)) }
  invFun i :=
    { i with u := i.u - k⁻¹ • reduce e.n (sawVec (10 * r) (tick d k i)) }
  left_inv i := by simp [tick]
  right_inv i := by simp [tick]

def perm (v : Bool) : Equiv.Perm e.Sector where
  toFun s := (slot d R (f.port v s.2) s.1, s.2)
  invFun s := ((slot d R (f.port v s.2)).symm s.1, s.2)
  left_inv s := by simp
  right_inv s := by simp

def dress : e.Dress ℂ :=
  fun v => ⟨perm f d v, fun s => AGL.shift (offset f d v s)⟩

@[simp] lemma perm_snd (v s) : (perm f d v s).2 = s.2 := rfl

@[simp] lemma perm_jump (v s) :
    jump f d v (perm f d v s) = jump f d v s := rfl

@[simp] lemma dress_perm (v) : (dress f d v).perm = perm f d v := rfl

@[simp] lemma dress_aff (v s) : (dress f d v).aff s = AGL.shift (offset f d v s) := rfl

end ClockShift

/-! ## Flat coordinates (for terminal play)

With localized moves and a given lift of each sample label, make a
different change of gauge using the net. Move blocks become scalar,
and the remaining blocks are described using frames, carries,
guesses, and the sum points.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Costs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Instruction costs

* `Small a b`: small samples and controls (log entry bound `a`), and
  moves (bound `b`). Leads to bounds on the entire matrices
  (`Small.ops`, `OpBound.full`). We keep a charge factor for
  archimedean overhead, so this also works for height calculations.
* `Approx r p`: instructionwise near equality, with rank and precision.
  See `approx_move` and `approx`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}

/-! ## Size -/

structure Control.Small (ctl : e.Control K) (a : ℝ) : Prop where
  speed b i : VecSmall a (ctl.speed b i)
  pen : MatSmall a ctl.pen

namespace Machine

structure Small (m : e.Machine K) (a b : ℝ) : Prop where
  eta s : VecSmall a (m.η s)
  ctl : m.ctl.Small a
  move v i : MatSmall b (m.move v i)

end Machine

/-! ## Perturbations -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Ideal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ideal execution

In this file we execute the entire mobile recipe on the nose with
ideal path transportation. Read speeds are dialed by an inverse to
the system of transported readers. We work sector-by-sector with
correct guesses, using play of evaluation vectors. The result is
in the format needed to give demonstrations in the compiler, up
to endpoint projections for degree purposes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox
open Compiler (Plays)

variable {e : Layout}

/-- Idle channels in the Compiler's interpolation witness. -/
abbrev Idle (e : Layout) := (e.B → e.Z) × e.Clock × e.J

abbrev Aux (e : Layout) := e.Idle × e.Guess

def form (tag : e.SampleIdx) (q : e.Aux) : e.Sector :=
  (⟨tag, q.1.1, q.1.2.1, q.2⟩, q.1.2.2)

def idle (s : e.Sector) : e.Idle := (s.1.u, s.1.S, s.2)

def aux (s : e.Sector) : e.Aux := (idle s, s.1.guess)

@[simp] lemma form_tag (t : e.SampleIdx) (q) : (form t q).1.tag = t := rfl
@[simp] lemma aux_form (t : e.SampleIdx) (q) : aux (form t q) = q := rfl
@[simp] lemma form_aux (s : e.Sector) : form s.1.tag (aux s) = s := rfl

/-! ## Mixing and masking samples

We may use only a subset of samples as the output of an amplification step.
It is convenient to zero the columns outside that subset.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint to rectangular endpoint degrees

This is the only change of gate format in the mobile obstruction.
We switch to separated degrees because the compiler strategy allows
independent port actions (and not general actions involving the memory).
Our gauge actions descend, in the appropriate direction, to the separated
degrees.

We use the convenience predicate `Down` on *joint* matrices. It senses
the Strategy applied to the formatted gate (passing to rectangular
degrees, transposing, and placing the memory).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

variable (R : Type) [CommRing R]

variable {e R}

variable {K : Type} {r a : ℝ}

/-! ## Endpoint transformations -/

/-! ## Defeat predicate -/

variable [NormedField K]
  [CharZero K]
  {t p : ℝ}
  {A B : e.FullMat K}

def volume (e : Layout) : ℝ := Fintype.card e.Full

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout)

@[reducible] noncomputable def ec99905_771_1_1 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_771_1_12 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_771_1_19 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_771_1_23 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_5 (ec99905_771_1_12 e)

@[reducible] noncomputable def ec99905_771_1_25 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_5 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_771_1_41 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_23 e)

@[reducible] noncomputable def ec99905_771_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_5 (ec99905_771_1_19 e)

@[reducible] noncomputable def ec99905_771_1_45 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_25 e)

@[reducible] noncomputable def ec99905_771_1_74 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 655360) (ec99905_771_1_41 e)

@[reducible] noncomputable def ec99905_771_1_75 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_771_1_41 e)

@[reducible] noncomputable def ec99905_771_1_129 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_29 (ec99905_771_1_41 e)

@[reducible] noncomputable def ec99905_771_1_133 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_771_1_19 e) ec99905_771_1_22

@[reducible] noncomputable def ec99905_771_1_141 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_5 (ec99905_771_1_133 e)

@[reducible] noncomputable def ec99905_771_1_143 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_129 e ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_105 (ec99905_771_1_25 e) ec99905_771_1_13

@[reducible] noncomputable def ec99905_771_1_148 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_129 e ec99905_771_1_50

@[reducible] noncomputable def ec99905_771_1_150 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_129 e (ec99905_771_1_44 e)

@[reducible] noncomputable def ec99905_771_1_152 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_771_1_147 e)

@[reducible] noncomputable def ec99905_771_1_153 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) ec99905_771_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) ec99905_771_1_7 (ec99905_771_1_41 e) ec99905_771_1_87

@[reducible] noncomputable def ec99905_771_1_156 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) ec99905_771_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) ec99905_771_1_3 (ec99905_771_1_41 e) ec99905_771_1_78

@[reducible] noncomputable def ec99905_771_1_162 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_147 e)

@[reducible] noncomputable def ec99905_771_1_164 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_771_1_148 e)

@[reducible] noncomputable def ec99905_771_1_167 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_152 e)

@[reducible] noncomputable def ec99905_771_1_171 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_29 (ec99905_771_1_141 e)

@[reducible] noncomputable def ec99905_771_1_179 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_171 e ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_181 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_171 e (ec99905_771_1_41 e)

@[reducible] noncomputable def ec99905_771_1_182 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_105 (ec99905_771_1_23 e) (ec99905_771_1_133 e)

@[reducible] noncomputable def ec99905_771_1_183 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_182 e)

@[reducible] noncomputable def ec99905_771_1_184 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_771_1_181 e)

@[reducible] noncomputable def ec99905_771_1_186 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_771_1_183 e)

@[reducible] noncomputable def ec99905_771_1_188 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) ec99905_771_1_4 (ec99905_771_1_150 e) ec99905_771_1_96

@[reducible] noncomputable def ec99905_771_1_189 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_771_1_9) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_771_1_9 (ec99905_771_1_162 e) ec99905_771_1_77

@[reducible] noncomputable def ec99905_771_1_190 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_771_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) ec99905_771_1_10 (ec99905_771_1_162 e) ec99905_771_1_104

@[reducible] noncomputable def ec99905_771_1_192 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_771_1_150 e) (ec99905_771_1_148 e)

@[reducible] noncomputable def ec99905_771_1_194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_171 e (ec99905_771_1_143 e)

@[reducible] noncomputable def ec99905_771_1_196 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec99905_771_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) ec99905_771_1_11 (ec99905_771_1_182 e) ec99905_771_1_95

@[reducible] noncomputable def ec99905_771_1_197 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec99905_771_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) ec99905_771_1_8 (ec99905_771_1_183 e) ec99905_771_1_103

@[reducible] noncomputable def ec99905_771_1_198 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) ec99905_771_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) ec99905_771_1_18 (ec99905_771_1_148 e) (ec99905_771_1_153 e)

@[reducible] noncomputable def ec99905_771_1_200 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_771_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_771_1_20 (ec99905_771_1_45 e) (ec99905_771_1_189 e)

@[reducible] noncomputable def ec99905_771_1_201 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) ec99905_771_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) ec99905_771_1_16 (ec99905_771_1_167 e) (ec99905_771_1_156 e)

@[reducible] noncomputable def ec99905_771_1_205 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)

@[reducible] noncomputable def ec99905_771_1_212 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)

@[reducible] noncomputable def ec99905_771_1_215 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)

@[reducible] noncomputable def ec99905_771_1_225 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) ec99905_771_1_14 (ec99905_771_1_148 e) (ec99905_771_1_188 e)

@[reducible] noncomputable def ec99905_771_1_226 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_771_1_21) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) ec99905_771_1_21 (ec99905_771_1_147 e) (ec99905_771_1_190 e)

@[reducible] noncomputable def ec99905_771_1_231 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)

@[reducible] noncomputable def ec99905_771_1_235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec99905_771_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) ec99905_771_1_15 (ec99905_771_1_183 e) (ec99905_771_1_196 e)

@[reducible] noncomputable def ec99905_771_1_236 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec99905_771_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) ec99905_771_1_17 (ec99905_771_1_181 e) (ec99905_771_1_197 e)

@[reducible] noncomputable def ec99905_771_1_239 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)

@[reducible] noncomputable def ec99905_771_1_247 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)

@[reducible] noncomputable def ec99905_771_1_253 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) ec99905_771_1_26 (ec99905_771_1_181 e) (ec99905_771_1_225 e)

@[reducible] noncomputable def ec99905_771_1_258 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)

@[reducible] noncomputable def ec99905_1511_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_4 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_1511_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_8 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_1511_1_9 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.n (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_1511_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_1511_1_19 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_1511_1_8 e)

@[reducible] noncomputable def ec99905_1511_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_2

@[reducible] noncomputable def ec99905_1511_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_1511_1_7

@[reducible] noncomputable def ec99905_1511_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_1

@[reducible] noncomputable def ec99905_1511_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_1511_1_0

@[reducible] noncomputable def ec99905_1511_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_16

@[reducible] noncomputable def ec99905_1511_1_32 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_1511_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_1511_1_15

@[reducible] noncomputable def ec99905_1511_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1511_1_13

@[reducible] noncomputable def ec99905_1511_1_35 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_8 e)

@[reducible] noncomputable def ec99905_1511_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_5

@[reducible] noncomputable def ec99905_1511_1_38 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e)

@[reducible] noncomputable def ec99905_1511_1_41 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_4 e)

@[reducible] noncomputable def ec99905_1511_1_42 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_1511_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_19 e)

@[reducible] noncomputable def ec99905_1511_1_45 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_9 e)

@[reducible] noncomputable def ec99905_1511_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_31

@[reducible] noncomputable def ec99905_1511_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1511_1_34

@[reducible] noncomputable def ec99905_1511_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_37

@[reducible] noncomputable def ec99905_1511_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_24

@[reducible] noncomputable def ec99905_1511_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_1511_1_27

@[reducible] noncomputable def ec99905_1511_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_1511_1_29

@[reducible] noncomputable def ec99905_1511_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_28

@[reducible] noncomputable def ec99905_1511_1_64 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_42 e)

@[reducible] noncomputable def ec99905_1511_1_65 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_41 e)

@[reducible] noncomputable def ec99905_1511_1_68 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_32 e)

@[reducible] noncomputable def ec99905_1511_1_70 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_45 e)

@[reducible] noncomputable def ec99905_1511_1_72 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_38 e)

@[reducible] noncomputable def ec99905_1511_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_47

@[reducible] noncomputable def ec99905_1511_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_51

@[reducible] noncomputable def ec99905_1511_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_52

@[reducible] noncomputable def ec99905_1511_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_1511_1_54

@[reducible] noncomputable def ec99905_1511_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_57

@[reducible] noncomputable def ec99905_1511_1_98 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) (nat_lit 1) (ec99905_1511_1_35 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820648800))

@[reducible] noncomputable def ec99905_1511_1_100 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_70 e)

@[reducible] noncomputable def ec99905_1511_1_105 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_1511_1_65 e)

@[reducible] noncomputable def ec99905_1511_1_106 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_72 e)

@[reducible] noncomputable def ec99905_1511_1_107 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)

@[reducible] noncomputable def ec99905_1511_1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417851565442282056540487680))

@[reducible] noncomputable def ec99905_1511_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_107 e)

@[reducible] noncomputable def ec99905_1511_1_110 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec99905_1511_1_44 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_1511_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_80

@[reducible] noncomputable def ec99905_1511_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_93

@[reducible] noncomputable def ec99905_1511_1_116 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_1511_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_82

@[reducible] noncomputable def ec99905_1511_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_1511_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_1511_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_115

@[reducible] noncomputable def ec99905_1511_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_112

@[reducible] noncomputable def ec99905_1511_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_119

@[reducible] noncomputable def ec99905_1511_1_140 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_64 e) (ec99905_1511_1_35 e)

@[reducible] noncomputable def ec99905_1511_1_142 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_70 e)

@[reducible] noncomputable def ec99905_1511_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_138

@[reducible] noncomputable def ec99905_1511_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_130

@[reducible] noncomputable def ec99905_1511_1_146 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_72 e)

@[reducible] noncomputable def ec99905_1511_1_147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_68 e)

@[reducible] noncomputable def ec99905_1511_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_132

@[reducible] noncomputable def ec99905_1511_1_156 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)

@[reducible] noncomputable def ec99905_1511_1_161 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_1511_1_156 e)

@[reducible] noncomputable def ec99905_1511_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_152

@[reducible] noncomputable def ec99905_1511_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_143

@[reducible] noncomputable def ec99905_1511_1_172 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_125 (ec99905_1511_1_41 e)

@[reducible] noncomputable def ec99905_1511_1_174 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_156 e)

@[reducible] noncomputable def ec99905_1511_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_166

@[reducible] noncomputable def ec99905_1511_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_167

@[reducible] noncomputable def ec99905_1511_1_180 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1511_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_1511_1_13 (ec99905_1511_1_8 e) (ec99905_1511_1_110 e)

@[reducible] noncomputable def ec99905_1511_1_181 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_161 e)

@[reducible] noncomputable def ec99905_1511_1_184 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_126 (ec99905_1511_1_9 e) (ec99905_1511_1_32 e)

@[reducible] noncomputable def ec99905_1511_1_186 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_146 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_189 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec99905_1511_1_1 ec99905_1511_1_40 (ec99905_1511_1_98 e)

@[reducible] noncomputable def ec99905_1511_1_190 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_142 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_178

@[reducible] noncomputable def ec99905_1511_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_175

@[reducible] noncomputable def ec99905_1511_1_198 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_147 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_5 (ec99905_1511_1_35 e) ec99905_1511_1_108

@[reducible] noncomputable def ec99905_1511_1_202 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_172 e ec99905_1511_1_25

@[reducible] noncomputable def ec99905_1511_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_191

@[reducible] noncomputable def ec99905_1511_1_204 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_184 e)

@[reducible] noncomputable def ec99905_1511_1_210 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_172 e ec99905_1511_1_30

@[reducible] noncomputable def ec99905_1511_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_196

@[reducible] noncomputable def ec99905_1511_1_212 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_125 (ec99905_1511_1_45 e) (ec99905_1511_1_32 e)

@[reducible] noncomputable def ec99905_1511_1_213 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_147 e (ec99905_1511_1_70 e)

@[reducible] noncomputable def ec99905_1511_1_217 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_1511_1_202 e)

@[reducible] noncomputable def ec99905_1511_1_220 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_1511_1_210 e)

@[reducible] noncomputable def ec99905_1511_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_1511_1_16 ec99905_1511_1_58 ec99905_1511_1_123

@[reducible] noncomputable def ec99905_1511_1_233 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_210 e)

@[reducible] noncomputable def ec99905_1511_1_234 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_213 e)

@[reducible] noncomputable def ec99905_1511_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_211

@[reducible] noncomputable def ec99905_1511_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_203

@[reducible] noncomputable def ec99905_1511_1_239 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_204 e)

@[reducible] noncomputable def ec99905_1511_1_240 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_212 e)

@[reducible] noncomputable def ec99905_1511_1_241 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_217 e)

@[reducible] noncomputable def ec99905_1511_1_243 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_220 e)

@[reducible] noncomputable def ec99905_1511_1_244 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_239 e)

@[reducible] noncomputable def ec99905_1511_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_236

@[reducible] noncomputable def ec99905_1511_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_237

@[reducible] noncomputable def ec99905_1511_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_247

@[reducible] noncomputable def ec99905_1511_1_259 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_212 e)

@[reducible] noncomputable def ec99905_1511_1_261 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec99905_1511_1_239 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_1511_1_262 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_204 e)

@[reducible] noncomputable def ec99905_1511_1_281 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1511_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_1511_1_34 (ec99905_1511_1_70 e) (ec99905_1511_1_180 e)

@[reducible] noncomputable def ec99905_1511_1_290 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_262 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_291 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_147 e (ec99905_1511_1_190 e)

@[reducible] noncomputable def ec99905_1511_1_292 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_259 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_293 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_126 (ec99905_1511_1_184 e) (ec99905_1511_1_32 e)

@[reducible] noncomputable def ec99905_1511_1_300 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_1511_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_1511_1_15 ec99905_1511_1_193 ec99905_1511_1_116

@[reducible] noncomputable def ec99905_1511_1_302 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_146 e (ec99905_1511_1_212 e)

@[reducible] noncomputable def ec99905_1511_1_308 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_147 e (ec99905_1511_1_239 e)

@[reducible] noncomputable def ec99905_1511_1_309 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_125 (ec99905_1511_1_204 e) (ec99905_1511_1_32 e)

@[reducible] noncomputable def ec99905_1511_1_310 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_293 e)

@[reducible] noncomputable def ec99905_1511_1_311 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_302 e)

@[reducible] noncomputable def ec99905_1511_1_312 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_1511_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_1511_1_0 (ec99905_1511_1_233 e) ec99905_1511_1_120

@[reducible] noncomputable def ec99905_1511_1_318 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_1511_1_308 e)

@[reducible] noncomputable def ec99905_1511_1_319 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_309 e)

@[reducible] noncomputable def ec99905_1511_1_320 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_308 e)

@[reducible] noncomputable def ec99905_1511_1_321 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)

@[reducible] noncomputable def ec99905_1511_1_331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300

@[reducible] noncomputable def ec99905_1511_1_337 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) (nat_lit 1) (ec99905_1511_1_311 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 112))

@[reducible] noncomputable def ec99905_1511_1_339 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_302 e)

@[reducible] noncomputable def ec99905_1511_1_345 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_310 e)

@[reducible] noncomputable def ec99905_1511_1_353 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_37 ec99905_1511_1_193 (ec99905_1511_1_199 e)

@[reducible] noncomputable def ec99905_1511_1_355 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_55 (ec99905_1511_1_293 e) (ec99905_1511_1_38 e)

@[reducible] noncomputable def ec99905_1511_1_364 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_146 e (ec99905_1511_1_292 e)

@[reducible] noncomputable def ec99905_1511_1_368 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_355 e)

@[reducible] noncomputable def ec99905_1511_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_1511_1_31 ec99905_1511_1_193 ec99905_1511_1_223

@[reducible] noncomputable def ec99905_1511_1_378 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_345 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_380 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec99905_1511_1_28 (ec99905_1511_1_243 e) (ec99905_1511_1_189 e)

@[reducible] noncomputable def ec99905_1511_1_383 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_345 e (ec99905_1511_1_72 e)

@[reducible] noncomputable def ec99905_1511_1_385 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_1511_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_1511_1_29 (ec99905_1511_1_65 e) (ec99905_1511_1_312 e)

@[reducible] noncomputable def ec99905_1511_1_389 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_50 (ec99905_1511_1_368 e)

@[reducible] noncomputable def ec99905_1511_1_390 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_1511_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_1511_1_7 (ec99905_1511_1_240 e) (ec99905_1511_1_261 e)

@[reducible] noncomputable def ec99905_1511_1_396 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)

@[reducible] noncomputable def ec99905_1511_1_399 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_389 e ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_401 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_320 e) ec99905_1511_1_216

@[reducible] noncomputable def ec99905_1511_1_404 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_146 e (ec99905_1511_1_378 e)

@[reducible] noncomputable def ec99905_1511_1_418 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_14 (ec99905_1511_1_55 (ec99905_1511_1_184 e) (ec99905_1511_1_355 e))

@[reducible] noncomputable def ec99905_1511_1_423 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_418 e)

@[reducible] noncomputable def ec99905_1511_1_425 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_262 e (ec99905_1511_1_368 e)

@[reducible] noncomputable def ec99905_1511_1_426 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_389 e (ec99905_1511_1_212 e)

@[reducible] noncomputable def ec99905_1511_1_430 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_259 e (ec99905_1511_1_378 e)

@[reducible] noncomputable def ec99905_1511_1_431 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_51) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_51 (ec99905_1511_1_234 e) (ec99905_1511_1_353 e)

@[reducible] noncomputable def ec99905_1511_1_434 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_425 e)

@[reducible] noncomputable def ec99905_1511_1_435 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_57) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec99905_1511_1_57 ec99905_1511_1_193 (ec99905_1511_1_380 e)

@[reducible] noncomputable def ec99905_1511_1_437 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_339 e (ec99905_1511_1_309 e)

@[reducible] noncomputable def ec99905_1511_1_438 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_259 e (ec99905_1511_1_383 e)

@[reducible] noncomputable def ec99905_1511_1_440 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_1511_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_1511_1_47 (ec99905_1511_1_233 e) ec99905_1511_1_370

@[reducible] noncomputable def ec99905_1511_1_444 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_437 e)

@[reducible] noncomputable def ec99905_1511_1_453 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_1511_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_1511_1_27 (ec99905_1511_1_213 e) (ec99905_1511_1_390 e)

@[reducible] noncomputable def ec99905_1511_1_459 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_389 e (ec99905_1511_1_292 e)

@[reducible] noncomputable def ec99905_1511_1_460 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_262 e (ec99905_1511_1_399 e)

@[reducible] noncomputable def ec99905_1511_1_464 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)

@[reducible] noncomputable def ec99905_1511_1_467 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_146 e (ec99905_1511_1_430 e)

@[reducible] noncomputable def ec99905_1511_1_478 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_80 (ec99905_1511_1_107 e) (ec99905_1511_1_431 e)

@[reducible] noncomputable def ec99905_1511_1_482 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_1511_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_1511_1_54 (ec99905_1511_1_70 e) (ec99905_1511_1_453 e)

@[reducible] noncomputable def ec99905_1511_1_487 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)

@[reducible] noncomputable def ec99905_1511_1_488 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec99905_1511_1_93 (ec99905_1511_1_210 e) (ec99905_1511_1_435 e)

@[reducible] noncomputable def ec99905_1511_1_502 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_112) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_112 (ec99905_1511_1_100 e) (ec99905_1511_1_478 e)

@[reducible] noncomputable def ec99905_1511_1_504 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_2 (ec99905_1511_1_423 e) (ec99905_1511_1_337 e)

@[reducible] noncomputable def ec99905_1511_1_510 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_115) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec99905_1511_1_115 (ec99905_1511_1_174 e) (ec99905_1511_1_488 e)

@[reducible] noncomputable def ec99905_1511_1_513 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_132) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_132 (ec99905_1511_1_243 e) (ec99905_1511_1_502 e)

@[reducible] noncomputable def ec99905_1511_1_514 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec99905_1511_1_130) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec99905_1511_1_130 (ec99905_1511_1_64 e) (ec99905_1511_1_510 e)

@[reducible] noncomputable def ec99905_1511_1_523 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)

@[reducible] noncomputable def ec99905_1511_1_534 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_152) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_152 (ec99905_1511_1_210 e) (ec99905_1511_1_513 e)

@[reducible] noncomputable def ec99905_1511_1_535 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_24 (ec99905_1511_1_434 e) (ec99905_1511_1_504 e)

@[reducible] noncomputable def ec99905_1511_1_537 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_52 (ec99905_1511_1_8 e) (ec99905_1511_1_535 e)

@[reducible] noncomputable def ec99905_1511_1_544 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_166) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_166 (ec99905_1511_1_320 e) (ec99905_1511_1_534 e)

@[reducible] noncomputable def ec99905_1511_1_545 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_82 (ec99905_1511_1_240 e) (ec99905_1511_1_537 e)

@[reducible] noncomputable def ec99905_1511_1_551 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_119) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_119 (ec99905_1511_1_213 e) (ec99905_1511_1_545 e)

@[reducible] noncomputable def ec99905_1511_1_553 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_175) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_175 (ec99905_1511_1_244 e) (ec99905_1511_1_544 e)

@[reducible] noncomputable def ec99905_1511_1_554 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_138 (ec99905_1511_1_106 e) (ec99905_1511_1_551 e)

@[reducible] noncomputable def ec99905_1511_1_557 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_196) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_196 (ec99905_1511_1_233 e) (ec99905_1511_1_553 e)

@[reducible] noncomputable def ec99905_1511_1_559 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_143 (ec99905_1511_1_319 e) (ec99905_1511_1_554 e)

@[reducible] noncomputable def ec99905_1511_1_560 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_211) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_211 (ec99905_1511_1_65 e) (ec99905_1511_1_557 e)

@[reducible] noncomputable def ec99905_1511_1_563 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_236) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_236 (ec99905_1511_1_174 e) (ec99905_1511_1_560 e)

@[reducible] noncomputable def ec99905_1511_1_564 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_167) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_167 (ec99905_1511_1_308 e) (ec99905_1511_1_559 e)

@[reducible] noncomputable def ec99905_1511_1_565 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_178) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_178 (ec99905_1511_1_44 e) (ec99905_1511_1_564 e)

@[reducible] noncomputable def ec99905_1511_1_566 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) ec99905_1511_1_247) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) ec99905_1511_1_247 (ec99905_1511_1_64 e) (ec99905_1511_1_563 e)

@[reducible] noncomputable def ec99905_1511_1_571 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)

@[reducible] noncomputable def ec99905_1511_1_581 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_191) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_191 (ec99905_1511_1_181 e) (ec99905_1511_1_565 e)

@[reducible] noncomputable def ec99905_1511_1_589 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_203) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_203 (ec99905_1511_1_156 e) (ec99905_1511_1_581 e)

@[reducible] noncomputable def ec99905_1511_1_592 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec99905_1511_1_237) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) ec99905_1511_1_237 (ec99905_1511_1_444 e) (ec99905_1511_1_589 e)

@[reducible] noncomputable def ec99905_1511_1_594 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)

@[reducible] noncomputable def ec99905_1801_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_7 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_1801_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) (nat_lit 1)

@[reducible] noncomputable def ec99905_1801_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_1

@[reducible] noncomputable def ec99905_1801_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_3

@[reducible] noncomputable def ec99905_1801_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_1801_1_11

@[reducible] noncomputable def ec99905_1801_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_12

@[reducible] noncomputable def ec99905_1801_1_17 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_1801_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_1801_1_0

@[reducible] noncomputable def ec99905_1801_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_1801_1_6

@[reducible] noncomputable def ec99905_1801_1_22 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_4 (ec99905_1801_1_7 e)

@[reducible] noncomputable def ec99905_1801_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_13

@[reducible] noncomputable def ec99905_1801_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_14

@[reducible] noncomputable def ec99905_1801_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_16

@[reducible] noncomputable def ec99905_1801_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_1801_1_21

@[reducible] noncomputable def ec99905_1801_1_38 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1801_1_22 e)

@[reducible] noncomputable def ec99905_1801_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_4 (ec99905_1801_1_17 e)

@[reducible] noncomputable def ec99905_1801_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_30

@[reducible] noncomputable def ec99905_1801_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_34

@[reducible] noncomputable def ec99905_1801_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_28

@[reducible] noncomputable def ec99905_1801_1_59 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_1801_1_38 e)

@[reducible] noncomputable def ec99905_1801_1_60 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1801_1_44 e)

@[reducible] noncomputable def ec99905_1801_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_56

@[reducible] noncomputable def ec99905_1801_1_64 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640))

@[reducible] noncomputable def ec99905_1801_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_1801_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec99905_1801_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec99905_1801_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_57

@[reducible] noncomputable def ec99905_1801_1_70 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206512))

@[reducible] noncomputable def ec99905_1801_1_75 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42200))

@[reducible] noncomputable def ec99905_1801_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_69

@[reducible] noncomputable def ec99905_1801_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_63

@[reducible] noncomputable def ec99905_1801_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_83

@[reducible] noncomputable def ec99905_1801_1_136 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1801_1_22 e) ec99905_1801_1_20

@[reducible] noncomputable def ec99905_1801_1_143 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) ec99905_1801_1_1 (ec99905_1801_1_44 e) ec99905_1801_1_70

@[reducible] noncomputable def ec99905_1801_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_1801_1_3 ec99905_1801_1_43 ec99905_1801_1_64

@[reducible] noncomputable def ec99905_1801_1_146 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1801_1_136 e)

@[reducible] noncomputable def ec99905_1801_1_163 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_31 ec99905_1801_1_114 (ec99905_1801_1_44 e)

@[reducible] noncomputable def ec99905_1801_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_1801_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec99905_1801_1_0 ec99905_1801_1_114 ec99905_1801_1_67

@[reducible] noncomputable def ec99905_1801_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_12 ec99905_1801_1_128 ec99905_1801_1_75

@[reducible] noncomputable def ec99905_1801_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_1801_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_1801_1_11 ec99905_1801_1_128 ec99905_1801_1_65

@[reducible] noncomputable def ec99905_1801_1_170 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_1801_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) ec99905_1801_1_6 (ec99905_1801_1_146 e) ec99905_1801_1_66

@[reducible] noncomputable def ec99905_1801_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165

@[reducible] noncomputable def ec99905_1801_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167

@[reducible] noncomputable def ec99905_1801_1_192 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_31 (ec99905_1801_1_163 e) (ec99905_1801_1_44 e)

@[reducible] noncomputable def ec99905_1801_1_197 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_1801_1_14 ec99905_1801_1_128 ec99905_1801_1_144

@[reducible] noncomputable def ec99905_1801_1_199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) ec99905_1801_1_13 (ec99905_1801_1_136 e) (ec99905_1801_1_143 e)

@[reducible] noncomputable def ec99905_1801_1_201 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_1801_1_21) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) ec99905_1801_1_21 (ec99905_1801_1_38 e) (ec99905_1801_1_170 e)

@[reducible] noncomputable def ec99905_1801_1_210 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)

@[reducible] noncomputable def ec99905_1801_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_16 ec99905_1801_1_133 ec99905_1801_1_166

@[reducible] noncomputable def ec99905_1801_1_221 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_1801_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec99905_1801_1_30 (ec99905_1801_1_146 e) ec99905_1801_1_197

@[reducible] noncomputable def ec99905_1801_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_34 ec99905_1801_1_114 ec99905_1801_1_212

@[reducible] noncomputable def ec99905_1801_1_227 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)

@[reducible] noncomputable def ec99905_1801_1_238 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) ec99905_1801_1_28 (ec99905_1801_1_192 e) (ec99905_1801_1_199 e)

@[reducible] noncomputable def ec99905_1801_1_241 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_56 (ec99905_1801_1_146 e) ec99905_1801_1_224

@[reducible] noncomputable def ec99905_1801_1_244 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_57) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) ec99905_1801_1_57 ec99905_1801_1_114 (ec99905_1801_1_238 e)

@[reducible] noncomputable def ec99905_1801_1_245 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_63 (ec99905_1801_1_38 e) (ec99905_1801_1_241 e)

@[reducible] noncomputable def ec99905_1801_1_248 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) ec99905_1801_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) ec99905_1801_1_83 (ec99905_1801_1_60 e) (ec99905_1801_1_245 e)

@[reducible] noncomputable def ec99905_1801_1_250 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) ec99905_1801_1_69) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) ec99905_1801_1_69 (ec99905_1801_1_163 e) (ec99905_1801_1_244 e)

@[reducible] noncomputable def ec99905_1801_1_255 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)

@[reducible] noncomputable def ec99905_1801_1_265 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)

@[reducible] noncomputable def ec99905_1892_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) (nat_lit 1)

@[reducible] noncomputable def ec99905_1892_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_1892_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1892_1_2

@[reducible] noncomputable def ec99905_1892_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_1

@[reducible] noncomputable def ec99905_1892_1_11 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_3 (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_1892_1_12 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_3 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_1892_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1892_1_8

@[reducible] noncomputable def ec99905_1892_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_9

@[reducible] noncomputable def ec99905_1892_1_16 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.log (ec99905_1892_1_11 e)

@[reducible] noncomputable def ec99905_1892_1_18 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_11 e)

@[reducible] noncomputable def ec99905_1892_1_20 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_12 e)

@[reducible] noncomputable def ec99905_1892_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_15

@[reducible] noncomputable def ec99905_1892_1_24 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_18 e)

@[reducible] noncomputable def ec99905_1892_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_22

@[reducible] noncomputable def ec99905_1892_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_27

@[reducible] noncomputable def ec99905_1892_1_30 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec99905_1892_1_18 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_1892_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_29

@[reducible] noncomputable def ec99905_1892_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_32

@[reducible] noncomputable def ec99905_1892_1_37 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_28 (ec99905_1892_1_12 e)

@[reducible] noncomputable def ec99905_1892_1_51 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_37 e ec99905_1892_1_10

@[reducible] noncomputable def ec99905_1892_1_53 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_37 e ec99905_1892_1_7

@[reducible] noncomputable def ec99905_1892_1_55 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_1892_1_51 e)

@[reducible] noncomputable def ec99905_1892_1_58 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_51 e)

@[reducible] noncomputable def ec99905_1892_1_59 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_53 e)

@[reducible] noncomputable def ec99905_1892_1_64 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_55 e)

@[reducible] noncomputable def ec99905_1892_1_71 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) (nat_lit 1) (ec99905_1892_1_59 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290012))

@[reducible] noncomputable def ec99905_1892_1_76 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_28 (ec99905_1892_1_53 e) ec99905_1892_1_6

@[reducible] noncomputable def ec99905_1892_1_77 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_1 ec99905_1892_1_13 (ec99905_1892_1_71 e)

@[reducible] noncomputable def ec99905_1892_1_78 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_76 e)

@[reducible] noncomputable def ec99905_1892_1_79 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1892_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_1892_1_2 (ec99905_1892_1_64 e) (ec99905_1892_1_30 e)

@[reducible] noncomputable def ec99905_1892_1_94 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_9) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_9 (ec99905_1892_1_58 e) (ec99905_1892_1_77 e)

@[reducible] noncomputable def ec99905_1892_1_95 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_1892_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_1892_1_8 (ec99905_1892_1_51 e) (ec99905_1892_1_79 e)

@[reducible] noncomputable def ec99905_1892_1_96 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)

@[reducible] noncomputable def ec99905_1892_1_102 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_15 (ec99905_1892_1_20 e) (ec99905_1892_1_94 e)

@[reducible] noncomputable def ec99905_1892_1_105 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_22 (ec99905_1892_1_24 e) (ec99905_1892_1_102 e)

@[reducible] noncomputable def ec99905_1892_1_107 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_27 ec99905_1892_1_48 (ec99905_1892_1_105 e)

@[reducible] noncomputable def ec99905_1892_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_29 ec99905_1892_1_39 (ec99905_1892_1_107 e)

@[reducible] noncomputable def ec99905_1892_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) ec99905_1892_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) ec99905_1892_1_32 (ec99905_1892_1_78 e) (ec99905_1892_1_109 e)

@[reducible] noncomputable def ec99905_1892_1_114 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)

@[reducible] noncomputable def ec99905_2041_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_13 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_2041_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_22 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_2041_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_25 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_2041_1_26

@[reducible] noncomputable def ec99905_2041_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) ec99905_2041_1_12

@[reducible] noncomputable def ec99905_2041_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_18

@[reducible] noncomputable def ec99905_2041_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99905_2041_1_24

@[reducible] noncomputable def ec99905_2041_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_21

@[reducible] noncomputable def ec99905_2041_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_2041_1_35

@[reducible] noncomputable def ec99905_2041_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_32

@[reducible] noncomputable def ec99905_2041_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_2041_1_11

@[reducible] noncomputable def ec99905_2041_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_30

@[reducible] noncomputable def ec99905_2041_1_57 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2041_1_18

@[reducible] noncomputable def ec99905_2041_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) ec99905_2041_1_15

@[reducible] noncomputable def ec99905_2041_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_16

@[reducible] noncomputable def ec99905_2041_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_39

@[reducible] noncomputable def ec99905_2041_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) ec99905_2041_1_8

@[reducible] noncomputable def ec99905_2041_1_63 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)

@[reducible] noncomputable def ec99905_2041_1_64 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_2041_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_29

@[reducible] noncomputable def ec99905_2041_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_20

@[reducible] noncomputable def ec99905_2041_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) ec99905_2041_1_6

@[reducible] noncomputable def ec99905_2041_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_7

@[reducible] noncomputable def ec99905_2041_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) ec99905_2041_1_28

@[reducible] noncomputable def ec99905_2041_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) ec99905_2041_1_27

@[reducible] noncomputable def ec99905_2041_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) ec99905_2041_1_37

@[reducible] noncomputable def ec99905_2041_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_2041_1_38

@[reducible] noncomputable def ec99905_2041_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2041_1_33

@[reducible] noncomputable def ec99905_2041_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) ec99905_2041_1_10

@[reducible] noncomputable def ec99905_2041_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_19

@[reducible] noncomputable def ec99905_2041_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_4

@[reducible] noncomputable def ec99905_2041_1_84 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_17 (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))

@[reducible] noncomputable def ec99905_2041_1_93 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_17 (ec99905_2041_1_22 e)

@[reducible] noncomputable def ec99905_2041_1_98 :
    (e : OAI.NumberTheory.Transcendence.Mobile.Layout) → Fintype (ZMod (OAI.NumberTheory.Transcendence.Mobile.Config.n (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @ZMod.fintype (OAI.NumberTheory.Transcendence.Mobile.Config.n (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN e)

@[reducible] noncomputable def ec99905_2041_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_52

@[reducible] noncomputable def ec99905_2041_1_102 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2041_1_50

@[reducible] noncomputable def ec99905_2041_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_2041_1_47

@[reducible] noncomputable def ec99905_2041_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_50

@[reducible] noncomputable def ec99905_2041_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_60

@[reducible] noncomputable def ec99905_2041_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_66

@[reducible] noncomputable def ec99905_2041_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_63 e)

@[reducible] noncomputable def ec99905_2041_1_112 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) ec99905_2041_1_59

@[reducible] noncomputable def ec99905_2041_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_2041_1_55

@[reducible] noncomputable def ec99905_2041_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2041_1_74

@[reducible] noncomputable def ec99905_2041_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) ec99905_2041_1_72

@[reducible] noncomputable def ec99905_2041_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_56

@[reducible] noncomputable def ec99905_2041_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_79

@[reducible] noncomputable def ec99905_2041_1_119 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) ec99905_2041_1_54

@[reducible] noncomputable def ec99905_2041_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_68

@[reducible] noncomputable def ec99905_2041_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_78

@[reducible] noncomputable def ec99905_2041_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) ec99905_2041_1_75

@[reducible] noncomputable def ec99905_2041_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_59

@[reducible] noncomputable def ec99905_2041_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) ec99905_2041_1_61

@[reducible] noncomputable def ec99905_2041_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) ec99905_2041_1_71

@[reducible] noncomputable def ec99905_2041_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) ec99905_2041_1_69

@[reducible] noncomputable def ec99905_2041_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) ec99905_2041_1_58

@[reducible] noncomputable def ec99905_2041_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99905_2041_1_51

@[reducible] noncomputable def ec99905_2041_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_54

@[reducible] noncomputable def ec99905_2041_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_65

@[reducible] noncomputable def ec99905_2041_1_138 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)

@[reducible] noncomputable def ec99905_2041_1_154 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_17 (ec99905_2041_1_64 e)

@[reducible] noncomputable def ec99905_2041_1_165 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_84 e)

@[reducible] noncomputable def ec99905_2041_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) ec99905_2041_1_126

@[reducible] noncomputable def ec99905_2041_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_131

@[reducible] noncomputable def ec99905_2041_1_188 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106

@[reducible] noncomputable def ec99905_2041_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_120

@[reducible] noncomputable def ec99905_2041_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_108

@[reducible] noncomputable def ec99905_2041_1_211 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_154 e)

@[reducible] noncomputable def ec99905_2041_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_101

@[reducible] noncomputable def ec99905_2041_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) ec99905_2041_1_127

@[reducible] noncomputable def ec99905_2041_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) ec99905_2041_1_116

@[reducible] noncomputable def ec99905_2041_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_107

@[reducible] noncomputable def ec99905_2041_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) ec99905_2041_1_123

@[reducible] noncomputable def ec99905_2041_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124

@[reducible] noncomputable def ec99905_2041_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_122

@[reducible] noncomputable def ec99905_2041_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130

@[reducible] noncomputable def ec99905_2041_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_117

@[reducible] noncomputable def ec99905_2041_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_118

@[reducible] noncomputable def ec99905_2041_1_248 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_138 e)

@[reducible] noncomputable def ec99905_2041_1_258 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_154 e)

@[reducible] noncomputable def ec99905_2041_1_262 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) (ec99905_2041_1_138 e)

@[reducible] noncomputable def ec99905_2041_1_263 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_2041_1_138 e)

@[reducible] noncomputable def ec99905_2041_1_271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_2041_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_245

@[reducible] noncomputable def ec99905_2041_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700))

@[reducible] noncomputable def ec99905_2041_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56))

@[reducible] noncomputable def ec99905_2041_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec99905_2041_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064684))

@[reducible] noncomputable def ec99905_2041_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078088))

@[reducible] noncomputable def ec99905_2041_1_293 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462088))

@[reducible] noncomputable def ec99905_2041_1_294 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 151257188))

@[reducible] noncomputable def ec99905_2041_1_297 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078188))

@[reducible] noncomputable def ec99905_2041_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_187

@[reducible] noncomputable def ec99905_2041_1_302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148))

@[reducible] noncomputable def ec99905_2041_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26210205700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26210205700) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26210205700))

@[reducible] noncomputable def ec99905_2041_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 188894659314786012559131160))

@[reducible] noncomputable def ec99905_2041_1_308 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28039050992038518462160))

@[reducible] noncomputable def ec99905_2041_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17000519338330722773639600))

@[reducible] noncomputable def ec99905_2041_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462188))

@[reducible] noncomputable def ec99905_2041_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2508))

@[reducible] noncomputable def ec99905_2041_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_210

@[reducible] noncomputable def ec99905_2041_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_2041_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22432))

@[reducible] noncomputable def ec99905_2041_1_321 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99905_2041_1_25 ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_2041_1_325 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18889465931478601255774876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18889465931478601255774876) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18889465931478601255774876))

@[reducible] noncomputable def ec99905_2041_1_330 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec99905_2041_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657393006280161280))

@[reducible] noncomputable def ec99905_2041_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096))

@[reducible] noncomputable def ec99905_2041_1_351 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_248 e)

@[reducible] noncomputable def ec99905_2041_1_355 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_2041_1_64 e)

@[reducible] noncomputable def ec99905_2041_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_278

@[reducible] noncomputable def ec99905_2041_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_300

@[reducible] noncomputable def ec99905_2041_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_314

@[reducible] noncomputable def ec99905_2041_1_399 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) (nat_lit 1) (ec99905_2041_1_138 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116056878683004400840999208))

@[reducible] noncomputable def ec99905_2041_1_427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_362

@[reducible] noncomputable def ec99905_2041_1_433 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_132 (ec99905_2041_1_138 e)

@[reducible] noncomputable def ec99905_2041_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_363

@[reducible] noncomputable def ec99905_2041_1_439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_389

@[reducible] noncomputable def ec99905_2041_1_456 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_132 (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)

@[reducible] noncomputable def ec99905_2041_1_461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_427

@[reducible] noncomputable def ec99905_2041_1_463 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_211 e ec99905_2041_1_155

@[reducible] noncomputable def ec99905_2041_1_464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_436

@[reducible] noncomputable def ec99905_2041_1_465 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_439

@[reducible] noncomputable def ec99905_2041_1_467 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_355 e ec99905_2041_1_77

@[reducible] noncomputable def ec99905_2041_1_469 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_2041_1_456 e)

@[reducible] noncomputable def ec99905_2041_1_471 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_355 e ec99905_2041_1_62

@[reducible] noncomputable def ec99905_2041_1_494 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_456 e)

@[reducible] noncomputable def ec99905_2041_1_495 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_354 (ec99905_2041_1_93 e)

@[reducible] noncomputable def ec99905_2041_1_499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_464

@[reducible] noncomputable def ec99905_2041_1_506 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_469 e)

@[reducible] noncomputable def ec99905_2041_1_509 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_465

@[reducible] noncomputable def ec99905_2041_1_511 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_461

@[reducible] noncomputable def ec99905_2041_1_513 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec99905_2041_1_30 ec99905_2041_1_42 ec99905_2041_1_340

@[reducible] noncomputable def ec99905_2041_1_516 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_17 (ec99905_2041_1_467 e)

@[reducible] noncomputable def ec99905_2041_1_517 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_17 (ec99905_2041_1_471 e)

@[reducible] noncomputable def ec99905_2041_1_521 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_433 e ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_499

@[reducible] noncomputable def ec99905_2041_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_509

@[reducible] noncomputable def ec99905_2041_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_511

@[reducible] noncomputable def ec99905_2041_1_534 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_433 e (ec99905_2041_1_154 e)

@[reducible] noncomputable def ec99905_2041_1_540 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_433 e ec99905_2041_1_159

@[reducible] noncomputable def ec99905_2041_1_542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_525

@[reducible] noncomputable def ec99905_2041_1_543 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_529

@[reducible] noncomputable def ec99905_2041_1_545 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_354 (ec99905_2041_1_84 e) ec99905_2041_1_70

@[reducible] noncomputable def ec99905_2041_1_547 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_495 e ec99905_2041_1_62

@[reducible] noncomputable def ec99905_2041_1_548 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_433 e ec99905_2041_1_155

@[reducible] noncomputable def ec99905_2041_1_549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_527

@[reducible] noncomputable def ec99905_2041_1_551 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26210205700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) ec99905_2041_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26210205700) ec99905_2041_1_6 (ec99905_2041_1_138 e) ec99905_2041_1_304

@[reducible] noncomputable def ec99905_2041_1_552 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_2041_1_545 e)

@[reducible] noncomputable def ec99905_2041_1_553 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_4 (ec99905_2041_1_138 e) ec99905_2041_1_311

@[reducible] noncomputable def ec99905_2041_1_555 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_2041_1_39 ec99905_2041_1_139 ec99905_2041_1_330

@[reducible] noncomputable def ec99905_2041_1_556 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_20 ec99905_2041_1_88 (ec99905_2041_1_399 e)

@[reducible] noncomputable def ec99905_2041_1_557 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290

@[reducible] noncomputable def ec99905_2041_1_558 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) ec99905_2041_1_19 ec99905_2041_1_139 ec99905_2041_1_320

@[reducible] noncomputable def ec99905_2041_1_559 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_29 (ec99905_2041_1_138 e) ec99905_2041_1_308

@[reducible] noncomputable def ec99905_2041_1_560 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e)

@[reducible] noncomputable def ec99905_2041_1_561 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_18) :=
  ec99905_2041_1_57 ec99905_2041_1_152 ec99905_2041_1_321

@[reducible] noncomputable def ec99905_2041_1_565 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_2041_1_7 ec99905_2041_1_155 ec99905_2041_1_284

@[reducible] noncomputable def ec99905_2041_1_569 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_534 e)

@[reducible] noncomputable def ec99905_2041_1_570 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_549

@[reducible] noncomputable def ec99905_2041_1_575 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_543

@[reducible] noncomputable def ec99905_2041_1_576 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)

@[reducible] noncomputable def ec99905_2041_1_577 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_534 e)

@[reducible] noncomputable def ec99905_2041_1_580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_542

@[reducible] noncomputable def ec99905_2041_1_583 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_545 e)

@[reducible] noncomputable def ec99905_2041_1_589 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_552 e)

@[reducible] noncomputable def ec99905_2041_1_595 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_132 (ec99905_2041_1_517 e)

@[reducible] noncomputable def ec99905_2041_1_598 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_570

@[reducible] noncomputable def ec99905_2041_1_599 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_569 e)

@[reducible] noncomputable def ec99905_2041_1_600 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_132 (ec99905_2041_1_516 e)

@[reducible] noncomputable def ec99905_2041_1_602 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_575

@[reducible] noncomputable def ec99905_2041_1_603 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_580

@[reducible] noncomputable def ec99905_2041_1_613 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_602

@[reducible] noncomputable def ec99905_2041_1_616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_603

@[reducible] noncomputable def ec99905_2041_1_619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_598

@[reducible] noncomputable def ec99905_2041_1_623 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_576 e) (ec99905_2041_1_63 e)

@[reducible] noncomputable def ec99905_2041_1_625 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec99905_2041_1_56 ec99905_2041_1_45 ec99905_2041_1_513

@[reducible] noncomputable def ec99905_2041_1_626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_616

@[reducible] noncomputable def ec99905_2041_1_634 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_619

@[reducible] noncomputable def ec99905_2041_1_635 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)

@[reducible] noncomputable def ec99905_2041_1_636 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_613

@[reducible] noncomputable def ec99905_2041_1_654 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_132 (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)

@[reducible] noncomputable def ec99905_2041_1_655 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_595 e ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_666 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_600 e ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_676 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_495 e (ec99905_2041_1_467 e)

@[reducible] noncomputable def ec99905_2041_1_684 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_495 e (ec99905_2041_1_471 e)

@[reducible] noncomputable def ec99905_2041_1_690 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_654 e)

@[reducible] noncomputable def ec99905_2041_1_691 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_600 e (ec99905_2041_1_138 e)

@[reducible] noncomputable def ec99905_2041_1_692 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_595 e (ec99905_2041_1_138 e)

@[reducible] noncomputable def ec99905_2041_1_697 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_676 e)

@[reducible] noncomputable def ec99905_2041_1_703 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_2041_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_2041_1_38 ec99905_2041_1_530 ec99905_2041_1_271

@[reducible] noncomputable def ec99905_2041_1_704 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) ec99905_2041_1_21 ec99905_2041_1_530 ec99905_2041_1_306

@[reducible] noncomputable def ec99905_2041_1_705 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_684 e)

@[reducible] noncomputable def ec99905_2041_1_707 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99905_2041_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec99905_2041_1_24 ec99905_2041_1_530 ec99905_2041_1_281

@[reducible] noncomputable def ec99905_2041_1_712 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_676 e)

@[reducible] noncomputable def ec99905_2041_1_715 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec99905_2041_1_676 e)

@[reducible] noncomputable def ec99905_2041_1_717 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_692 e)

@[reducible] noncomputable def ec99905_2041_1_719 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_690 e)

@[reducible] noncomputable def ec99905_2041_1_720 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2041_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99905_2041_1_33 ec99905_2041_1_530 ec99905_2041_1_286

@[reducible] noncomputable def ec99905_2041_1_730 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_2041_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) ec99905_2041_1_11 (ec99905_2041_1_545 e) ec99905_2041_1_302

@[reducible] noncomputable def ec99905_2041_1_738 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_102 (ec99905_2041_1_154 e) ec99905_2041_1_561

@[reducible] noncomputable def ec99905_2041_1_740 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_705 e)

@[reducible] noncomputable def ec99905_2041_1_745 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) ec99905_2041_1_78 (ec99905_2041_1_248 e) ec99905_2041_1_558

@[reducible] noncomputable def ec99905_2041_1_746 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) ec99905_2041_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) ec99905_2041_1_37 (ec99905_2041_1_569 e) ec99905_2041_1_313

@[reducible] noncomputable def ec99905_2041_1_747 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_2041_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_2041_1_26 (ec99905_2041_1_583 e) ec99905_2041_1_317

@[reducible] noncomputable def ec99905_2041_1_750 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) ec99905_2041_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) ec99905_2041_1_8 (ec99905_2041_1_569 e) ec99905_2041_1_294

@[reducible] noncomputable def ec99905_2041_1_762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec99905_2041_1_117) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec99905_2041_1_117 ec99905_2041_1_46 ec99905_2041_1_625

@[reducible] noncomputable def ec99905_2041_1_765 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703

@[reducible] noncomputable def ec99905_2041_1_775 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_560 e (ec99905_2041_1_540 e)

@[reducible] noncomputable def ec99905_2041_1_784 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_560 e (ec99905_2041_1_548 e)

@[reducible] noncomputable def ec99905_2041_1_788 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_595 e (ec99905_2041_1_521 e)

@[reducible] noncomputable def ec99905_2041_1_789 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_433 e (ec99905_2041_1_666 e)

@[reducible] noncomputable def ec99905_2041_1_791 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2041_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99905_2041_1_74 ec99905_2041_1_45 ec99905_2041_1_720

@[reducible] noncomputable def ec99905_2041_1_793 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99905_2041_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec99905_2041_1_51 ec99905_2041_1_46 ec99905_2041_1_707

@[reducible] noncomputable def ec99905_2041_1_794 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_188 (ec99905_2041_1_738 e)

@[reducible] noncomputable def ec99905_2041_1_810 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) ec99905_2041_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) ec99905_2041_1_27 (ec99905_2041_1_690 e) ec99905_2041_1_297

@[reducible] noncomputable def ec99905_2041_1_811 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) ec99905_2041_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) ec99905_2041_1_28 (ec99905_2041_1_692 e) ec99905_2041_1_312

@[reducible] noncomputable def ec99905_2041_1_816 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_2041_1_68 (ec99905_2041_1_517 e) ec99905_2041_1_565

@[reducible] noncomputable def ec99905_2041_1_820 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_79 ec99905_2041_1_530 (ec99905_2041_1_553 e)

@[reducible] noncomputable def ec99905_2041_1_824 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_2041_1_60 ec99905_2041_1_530 ec99905_2041_1_555

@[reducible] noncomputable def ec99905_2041_1_825 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_65 ec99905_2041_1_530 (ec99905_2041_1_559 e)

@[reducible] noncomputable def ec99905_2041_1_831 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293

@[reducible] noncomputable def ec99905_2041_1_835 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_119 (ec99905_2041_1_548 e) (ec99905_2041_1_557 e)

@[reducible] noncomputable def ec99905_2041_1_836 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762

@[reducible] noncomputable def ec99905_2041_1_849 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) ec99905_2041_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_119 (ec99905_2041_1_576 e) (ec99905_2041_1_557 e)

@[reducible] noncomputable def ec99905_2041_1_851 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_2041_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) ec99905_2041_1_47 (ec99905_2041_1_165 e) (ec99905_2041_1_747 e)

@[reducible] noncomputable def ec99905_2041_1_857 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793

@[reducible] noncomputable def ec99905_2041_1_859 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791

@[reducible] noncomputable def ec99905_2041_1_873 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) ec99905_2041_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) ec99905_2041_1_72 (ec99905_2041_1_258 e) (ec99905_2041_1_746 e)

@[reducible] noncomputable def ec99905_2041_1_881 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Idle e) (@instFintypeProd (OAI.NumberTheory.Transcendence.Mobile.Layout.B e → OAI.NumberTheory.Transcendence.Mobile.Layout.Z e) (Prod (OAI.NumberTheory.Transcendence.Mobile.Layout.Clock e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e)) (@Pi.instFintype (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (fun (a : OAI.NumberTheory.Transcendence.Mobile.Layout.B e) ↦ OAI.NumberTheory.Transcendence.Mobile.Layout.Z e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) fun (a : OAI.NumberTheory.Transcendence.Mobile.Layout.B e) ↦ ec99905_2041_1_98 e) (@instFintypeProd (OAI.NumberTheory.Transcendence.Mobile.Layout.Clock e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (@Matrix.instFintypeOfDecidableEq (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.Z e) (ec99905_2041_1_98 e)) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e)))

@[reducible] noncomputable def ec99905_2041_1_891 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_712 e) ec99905_2041_1_541

@[reducible] noncomputable def ec99905_2041_1_896 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_230 (ec99905_2041_1_835 e)

@[reducible] noncomputable def ec99905_2041_1_898 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_17 (ec99905_2041_1_881 e)

@[reducible] noncomputable def ec99905_2041_1_900 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.log (ec99905_2041_1_898 e)

@[reducible] noncomputable def ec99905_2041_1_905 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

@[reducible] noncomputable def ec99905_2041_1_906 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_230 (ec99905_2041_1_849 e)

@[reducible] noncomputable def ec99905_2041_1_907 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_898 e)

@[reducible] noncomputable def ec99905_2041_1_910 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_112 (ec99905_2041_1_63 e) (ec99905_2041_1_831 e)

@[reducible] noncomputable def ec99905_2041_1_916 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_66) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_66 (ec99905_2041_1_676 e) (ec99905_2041_1_556 e)

@[reducible] noncomputable def ec99905_2041_1_917 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_907 e)

@[reducible] noncomputable def ec99905_2041_1_919 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec99905_2041_1_120) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec99905_2041_1_120 (ec99905_2041_1_154 e) (ec99905_2041_1_816 e)

@[reducible] noncomputable def ec99905_2041_1_921 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) (ec99905_2041_1_917 e)

@[reducible] noncomputable def ec99905_2041_1_922 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_25 (ec99905_2041_1_907 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_2041_1_923 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) ec99905_2041_1_122) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) ec99905_2041_1_122 ec99905_2041_1_530 (ec99905_2041_1_745 e)

@[reducible] noncomputable def ec99905_2041_1_925 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_2041_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) ec99905_2041_1_55 (ec99905_2041_1_583 e) (ec99905_2041_1_730 e)

@[reducible] noncomputable def ec99905_2041_1_926 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) ec99905_2041_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) ec99905_2041_1_61 (ec99905_2041_1_534 e) (ec99905_2041_1_750 e)

@[reducible] noncomputable def ec99905_2041_1_930 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_226 (ec99905_2041_1_910 e)

@[reducible] noncomputable def ec99905_2041_1_942 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) ec99905_2041_1_116) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) ec99905_2041_1_116 (ec99905_2041_1_248 e) (ec99905_2041_1_873 e)

@[reducible] noncomputable def ec99905_2041_1_948 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)

@[reducible] noncomputable def ec99905_2041_1_949 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_118) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_118 (ec99905_2041_1_494 e) (ec99905_2041_1_820 e)

@[reducible] noncomputable def ec99905_2041_1_961 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)

@[reducible] noncomputable def ec99905_2041_1_962 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)

@[reducible] noncomputable def ec99905_2041_1_967 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) ec99905_2041_1_69) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) ec99905_2041_1_69 (ec99905_2041_1_534 e) (ec99905_2041_1_811 e)

@[reducible] noncomputable def ec99905_2041_1_971 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)

@[reducible] noncomputable def ec99905_2041_1_980 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) ec99905_2041_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) ec99905_2041_1_71 (ec99905_2041_1_576 e) (ec99905_2041_1_810 e)

@[reducible] noncomputable def ec99905_2041_1_981 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18889465931478601255774876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) ec99905_2041_1_12) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18889465931478601255774876) ec99905_2041_1_12 (ec99905_2041_1_917 e) ec99905_2041_1_325

@[reducible] noncomputable def ec99905_2041_1_996 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_2041_1_107) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec99905_2041_1_107 (ec99905_2041_1_583 e) ec99905_2041_1_824

@[reducible] noncomputable def ec99905_2041_1_1009 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)

@[reducible] noncomputable def ec99905_2041_1_1026 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e)

@[reducible] noncomputable def ec99905_2041_1_1029 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_917 e) ec99905_2041_1_537

@[reducible] noncomputable def ec99905_2041_1_1034 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_57 (ec99905_2041_1_506 e) (ec99905_2041_1_922 e)

@[reducible] noncomputable def ec99905_2041_1_1038 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) ec99905_2041_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_112 (ec99905_2041_1_692 e) (ec99905_2041_1_831 e)

@[reducible] noncomputable def ec99905_2041_1_1043 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

@[reducible] noncomputable def ec99905_2041_1_1046 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) ec99905_2041_1_126) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) ec99905_2041_1_126 (ec99905_2041_1_63 e) (ec99905_2041_1_980 e)

@[reducible] noncomputable def ec99905_2041_1_1054 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_131) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_131 (ec99905_2041_1_712 e) (ec99905_2041_1_825 e)

@[reducible] noncomputable def ec99905_2041_1_1069 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_226 (ec99905_2041_1_1038 e)

@[reducible] noncomputable def ec99905_2041_1_1077 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_2041_1_676 e) (ec99905_2041_1_900 e)

@[reducible] noncomputable def ec99905_2041_1_1079 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_1077 e)

@[reducible] noncomputable def ec99905_2041_1_1082 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_2041_1_1077 e)

@[reducible] noncomputable def ec99905_2041_1_1083 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)

@[reducible] noncomputable def ec99905_2041_1_1091 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) (ec99905_2041_1_1079 e)

@[reducible] noncomputable def ec99905_2041_1_1093 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec99905_2041_1_1077 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec99905_2041_1_1096 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_1079 e) ec99905_2041_1_42

@[reducible] noncomputable def ec99905_2041_1_1097 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) ec99905_2041_1_127) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) ec99905_2041_1_127 (ec99905_2041_1_548 e) (ec99905_2041_1_967 e)

@[reducible] noncomputable def ec99905_2041_1_1100 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_245) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_245 (ec99905_2041_1_589 e) (ec99905_2041_1_949 e)

@[reducible] noncomputable def ec99905_2041_1_1103 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2041_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_102 (ec99905_2041_1_456 e) (ec99905_2041_1_1034 e)

@[reducible] noncomputable def ec99905_2041_1_1113 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)

@[reducible] noncomputable def ec99905_2041_1_1124 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_188 (ec99905_2041_1_1103 e)

@[reducible] noncomputable def ec99905_2041_1_1129 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_132 ec99905_2041_1_507 (ec99905_2041_1_1077 e)

@[reducible] noncomputable def ec99905_2041_1_1133 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_1129 e)

@[reducible] noncomputable def ec99905_2041_1_1135 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec99905_2041_1_1133 e)

@[reducible] noncomputable def ec99905_2041_1_1141 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_108 (ec99905_2041_1_907 e) (ec99905_2041_1_916 e)

@[reducible] noncomputable def ec99905_2041_1_1144 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_187) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_187 (ec99905_2041_1_691 e) (ec99905_2041_1_1054 e)

@[reducible] noncomputable def ec99905_2041_1_1150 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) ec99905_2041_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) ec99905_2041_1_15 (ec99905_2041_1_1133 e) ec99905_2041_1_292

@[reducible] noncomputable def ec99905_2041_1_1151 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) ec99905_2041_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) ec99905_2041_1_10 (ec99905_2041_1_1133 e) ec99905_2041_1_336

@[reducible] noncomputable def ec99905_2041_1_1152 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) ec99905_2041_1_52 (ec99905_2041_1_1079 e) ec99905_2041_1_704

@[reducible] noncomputable def ec99905_2041_1_1153 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_278 (ec99905_2041_1_545 e) (ec99905_2041_1_1100 e)

@[reducible] noncomputable def ec99905_2041_1_1170 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_300) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_300 (ec99905_2041_1_534 e) (ec99905_2041_1_1144 e)

@[reducible] noncomputable def ec99905_2041_1_1179 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_210) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_210 (ec99905_2041_1_712 e) (ec99905_2041_1_1141 e)

@[reducible] noncomputable def ec99905_2041_1_1180 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) ec99905_2041_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) ec99905_2041_1_58 (ec99905_2041_1_690 e) (ec99905_2041_1_1150 e)

@[reducible] noncomputable def ec99905_2041_1_1181 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

@[reducible] noncomputable def ec99905_2041_1_1194 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_363 (ec99905_2041_1_548 e) (ec99905_2041_1_1170 e)

@[reducible] noncomputable def ec99905_2041_1_1199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) ec99905_2041_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) ec99905_2041_1_101 (ec99905_2041_1_917 e) (ec99905_2041_1_1152 e)

@[reducible] noncomputable def ec99905_2041_1_1206 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_314) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_314 (ec99905_2041_1_691 e) (ec99905_2041_1_1179 e)

@[reducible] noncomputable def ec99905_2041_1_1212 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)

@[reducible] noncomputable def ec99905_2041_1_1219 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_2041_1_35) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec99905_2041_1_35 (ec99905_2041_1_1129 e) (ec99905_2041_1_1093 e)

@[reducible] noncomputable def ec99905_2041_1_1228 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)

@[reducible] noncomputable def ec99905_2041_1_1231 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_436) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_436 (ec99905_2041_1_540 e) (ec99905_2041_1_1194 e)

@[reducible] noncomputable def ec99905_2041_1_1235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) ec99905_2041_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) ec99905_2041_1_75 (ec99905_2041_1_1079 e) (ec99905_2041_1_1151 e)

@[reducible] noncomputable def ec99905_2041_1_1239 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) ec99905_2041_1_123) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) ec99905_2041_1_123 ec99905_2041_1_42 (ec99905_2041_1_1235 e)

@[reducible] noncomputable def ec99905_2041_1_1242 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_389 (ec99905_2041_1_654 e) (ec99905_2041_1_1206 e)

@[reducible] noncomputable def ec99905_2041_1_1247 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)

@[reducible] noncomputable def ec99905_2041_1_1257 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_362) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_362 (ec99905_2041_1_1133 e) (ec99905_2041_1_1153 e)

@[reducible] noncomputable def ec99905_2041_1_1258 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_464) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_464 (ec99905_2041_1_589 e) (ec99905_2041_1_1231 e)

@[reducible] noncomputable def ec99905_2041_1_1263 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_439) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_439 (ec99905_2041_1_534 e) (ec99905_2041_1_1242 e)

@[reducible] noncomputable def ec99905_2041_1_1266 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_499) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_499 (ec99905_2041_1_545 e) (ec99905_2041_1_1258 e)

@[reducible] noncomputable def ec99905_2041_1_1276 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_525) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_525 (ec99905_2041_1_705 e) (ec99905_2041_1_1266 e)

@[reducible] noncomputable def ec99905_2041_1_1279 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_427) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_427 (ec99905_2041_1_1079 e) (ec99905_2041_1_1257 e)

@[reducible] noncomputable def ec99905_2041_1_1287 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_542) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_542 (ec99905_2041_1_692 e) (ec99905_2041_1_1276 e)

@[reducible] noncomputable def ec99905_2041_1_1289 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_465) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_465 (ec99905_2041_1_1129 e) (ec99905_2041_1_1263 e)

@[reducible] noncomputable def ec99905_2041_1_1294 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_461) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_461 (ec99905_2041_1_917 e) (ec99905_2041_1_1279 e)

@[reducible] noncomputable def ec99905_2041_1_1295 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_509) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_509 (ec99905_2041_1_548 e) (ec99905_2041_1_1289 e)

@[reducible] noncomputable def ec99905_2041_1_1297 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_580) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_580 (ec99905_2041_1_690 e) (ec99905_2041_1_1287 e)

@[reducible] noncomputable def ec99905_2041_1_1301 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_527) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_527 (ec99905_2041_1_540 e) (ec99905_2041_1_1295 e)

@[reducible] noncomputable def ec99905_2041_1_1302 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_511) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_511 (ec99905_2041_1_690 e) (ec99905_2041_1_1294 e)

@[reducible] noncomputable def ec99905_2041_1_1303 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_603) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_603 (ec99905_2041_1_576 e) (ec99905_2041_1_1297 e)

@[reducible] noncomputable def ec99905_2041_1_1306 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_529) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_529 (ec99905_2041_1_576 e) (ec99905_2041_1_1302 e)

@[reducible] noncomputable def ec99905_2041_1_1307 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_549) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_549 (ec99905_2041_1_589 e) (ec99905_2041_1_1301 e)

@[reducible] noncomputable def ec99905_2041_1_1308 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) ec99905_2041_1_616) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) ec99905_2041_1_616 (ec99905_2041_1_63 e) (ec99905_2041_1_1303 e)

@[reducible] noncomputable def ec99905_2041_1_1310 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_543) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_543 ec99905_2041_1_42 (ec99905_2041_1_1306 e)

@[reducible] noncomputable def ec99905_2041_1_1312 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)

@[reducible] noncomputable def ec99905_2041_1_1329 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_570) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_570 (ec99905_2041_1_545 e) (ec99905_2041_1_1307 e)

@[reducible] noncomputable def ec99905_2041_1_1331 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_575) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_575 (ec99905_2041_1_63 e) (ec99905_2041_1_1310 e)

@[reducible] noncomputable def ec99905_2041_1_1334 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_602) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_602 ec99905_2041_1_45 (ec99905_2041_1_1331 e)

@[reducible] noncomputable def ec99905_2041_1_1335 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_598) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_598 (ec99905_2041_1_692 e) (ec99905_2041_1_1329 e)

@[reducible] noncomputable def ec99905_2041_1_1337 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) ec99905_2041_1_613) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) ec99905_2041_1_613 ec99905_2041_1_46 (ec99905_2041_1_1334 e)

@[reducible] noncomputable def ec99905_2041_1_1342 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)

@[reducible] noncomputable def ec99905_2041_1_1359 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) ec99905_2041_1_619) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) ec99905_2041_1_619 (ec99905_2041_1_1077 e) (ec99905_2041_1_1335 e)

@[reducible] noncomputable def ec99905_2041_1_1363 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)

@[reducible] noncomputable def ec99905_2545_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_4 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_2545_1_5 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_2545_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2545_1_2

@[reducible] noncomputable def ec99905_2545_1_17 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_2545_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_7

@[reducible] noncomputable def ec99905_2545_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec99905_2545_1_3

@[reducible] noncomputable def ec99905_2545_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_2545_1_0

@[reducible] noncomputable def ec99905_2545_1_25 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_6 (ec99905_2545_1_4 e)

@[reducible] noncomputable def ec99905_2545_1_29 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_6 (ec99905_2545_1_5 e)

@[reducible] noncomputable def ec99905_2545_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2545_1_16

@[reducible] noncomputable def ec99905_2545_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_2545_1_22

@[reducible] noncomputable def ec99905_2545_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_18

@[reducible] noncomputable def ec99905_2545_1_44 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_29 e)

@[reducible] noncomputable def ec99905_2545_1_45 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_25 e)

@[reducible] noncomputable def ec99905_2545_1_46 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_6 (ec99905_2545_1_17 e)

@[reducible] noncomputable def ec99905_2545_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_37

@[reducible] noncomputable def ec99905_2545_1_55 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_46 e)

@[reducible] noncomputable def ec99905_2545_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_50

@[reducible] noncomputable def ec99905_2545_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec99905_2545_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_2545_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec99905_2545_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_2545_1_66 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_31 (ec99905_2545_1_29 e)

@[reducible] noncomputable def ec99905_2545_1_69 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1) (ec99905_2545_1_46 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804))

@[reducible] noncomputable def ec99905_2545_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_59

@[reducible] noncomputable def ec99905_2545_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_70

@[reducible] noncomputable def ec99905_2545_1_74 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_35 ec99905_2545_1_19 (ec99905_2545_1_17 e)

@[reducible] noncomputable def ec99905_2545_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_72

@[reducible] noncomputable def ec99905_2545_1_76 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2545_1_25 e)

@[reducible] noncomputable def ec99905_2545_1_77 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_66 e ec99905_2545_1_26

@[reducible] noncomputable def ec99905_2545_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_75

@[reducible] noncomputable def ec99905_2545_1_82 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_6 (ec99905_2545_1_74 e)

@[reducible] noncomputable def ec99905_2545_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_78

@[reducible] noncomputable def ec99905_2545_1_93 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_31 ec99905_2545_1_38 (ec99905_2545_1_46 e)

@[reducible] noncomputable def ec99905_2545_1_94 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_76 e ec99905_2545_1_23

@[reducible] noncomputable def ec99905_2545_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_89

@[reducible] noncomputable def ec99905_2545_1_96 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_76 e (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))

@[reducible] noncomputable def ec99905_2545_1_98 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_94 e)

@[reducible] noncomputable def ec99905_2545_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_95

@[reducible] noncomputable def ec99905_2545_1_100 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_93 e)

@[reducible] noncomputable def ec99905_2545_1_102 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_31 (ec99905_2545_1_82 e)

@[reducible] noncomputable def ec99905_2545_1_103 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_35 (ec99905_2545_1_74 e) (ec99905_2545_1_5 e)

@[reducible] noncomputable def ec99905_2545_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_99

@[reducible] noncomputable def ec99905_2545_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_104

@[reducible] noncomputable def ec99905_2545_1_107 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_6 (ec99905_2545_1_103 e)

@[reducible] noncomputable def ec99905_2545_1_108 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) (nat_lit 1) (ec99905_2545_1_100 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6586800))

@[reducible] noncomputable def ec99905_2545_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_106

@[reducible] noncomputable def ec99905_2545_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_107 e)

@[reducible] noncomputable def ec99905_2545_1_113 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_102 e ec99905_2545_1_26

@[reducible] noncomputable def ec99905_2545_1_114 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_102 e (ec99905_2545_1_29 e)

@[reducible] noncomputable def ec99905_2545_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_110

@[reducible] noncomputable def ec99905_2545_1_117 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_114 e)

@[reducible] noncomputable def ec99905_2545_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_115

@[reducible] noncomputable def ec99905_2545_1_120 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_31 (ec99905_2545_1_94 e) (ec99905_2545_1_29 e)

@[reducible] noncomputable def ec99905_2545_1_121 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_66 e (ec99905_2545_1_93 e)

@[reducible] noncomputable def ec99905_2545_1_122 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_107 e) ec99905_2545_1_26

@[reducible] noncomputable def ec99905_2545_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_118

@[reducible] noncomputable def ec99905_2545_1_126 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_121 e)

@[reducible] noncomputable def ec99905_2545_1_128 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_120 e)

@[reducible] noncomputable def ec99905_2545_1_131 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_7 ec99905_2545_1_26 (ec99905_2545_1_108 e)

@[reducible] noncomputable def ec99905_2545_1_134 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec99905_2545_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec99905_2545_1_3 (ec99905_2545_1_93 e) (ec99905_2545_1_69 e)

@[reducible] noncomputable def ec99905_2545_1_138 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_2545_1_107 e) ec99905_2545_1_26

@[reducible] noncomputable def ec99905_2545_1_142 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2545_1_138 e)

@[reducible] noncomputable def ec99905_2545_1_145 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_66 e (ec99905_2545_1_113 e)

@[reducible] noncomputable def ec99905_2545_1_146 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2545_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2545_1_2 (ec99905_2545_1_107 e) ec99905_2545_1_63

@[reducible] noncomputable def ec99905_2545_1_147 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_2545_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_2545_1_0 (ec99905_2545_1_107 e) ec99905_2545_1_61

@[reducible] noncomputable def ec99905_2545_1_154 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_2545_1_21 (ec99905_2545_1_134 e)

@[reducible] noncomputable def ec99905_2545_1_171 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_18 (ec99905_2545_1_55 e) (ec99905_2545_1_131 e)

@[reducible] noncomputable def ec99905_2545_1_191 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_37 ec99905_2545_1_87 (ec99905_2545_1_171 e)

@[reducible] noncomputable def ec99905_2545_1_196 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2545_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2545_1_16 (ec99905_2545_1_138 e) (ec99905_2545_1_146 e)

@[reducible] noncomputable def ec99905_2545_1_197 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_2545_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_2545_1_22 (ec99905_2545_1_138 e) (ec99905_2545_1_147 e)

@[reducible] noncomputable def ec99905_2545_1_199 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e)

@[reducible] noncomputable def ec99905_2545_1_203 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_2545_1_36 (ec99905_2545_1_197 e)

@[reducible] noncomputable def ec99905_2545_1_204 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2545_1_32 (ec99905_2545_1_196 e)

@[reducible] noncomputable def ec99905_2545_1_224 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_59 ec99905_2545_1_12 (ec99905_2545_1_199 e)

@[reducible] noncomputable def ec99905_2545_1_237 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e)

@[reducible] noncomputable def ec99905_2545_1_243 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_72 ec99905_2545_1_13 (ec99905_2545_1_237 e)

@[reducible] noncomputable def ec99905_2545_1_254 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_75 (ec99905_2545_1_142 e) (ec99905_2545_1_243 e)

@[reducible] noncomputable def ec99905_2545_1_257 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_78 (ec99905_2545_1_112 e) (ec99905_2545_1_254 e)

@[reducible] noncomputable def ec99905_2545_1_263 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_89) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_89 ec99905_2545_1_92 (ec99905_2545_1_257 e)

@[reducible] noncomputable def ec99905_2545_1_264 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_95) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_95 ec99905_2545_1_80 (ec99905_2545_1_263 e)

@[reducible] noncomputable def ec99905_2545_1_266 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_99) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_99 (ec99905_2545_1_128 e) (ec99905_2545_1_264 e)

@[reducible] noncomputable def ec99905_2545_1_272 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_104) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_104 (ec99905_2545_1_98 e) (ec99905_2545_1_266 e)

@[reducible] noncomputable def ec99905_2545_1_274 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_106) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_106 (ec99905_2545_1_44 e) (ec99905_2545_1_272 e)

@[reducible] noncomputable def ec99905_2545_1_275 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_110) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_110 (ec99905_2545_1_45 e) (ec99905_2545_1_274 e)

@[reducible] noncomputable def ec99905_2545_1_276 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_115) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_115 (ec99905_2545_1_117 e) (ec99905_2545_1_275 e)

@[reducible] noncomputable def ec99905_2545_1_278 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) ec99905_2545_1_118) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) ec99905_2545_1_118 (ec99905_2545_1_126 e) (ec99905_2545_1_276 e)

@[reducible] noncomputable def ec99905_2545_1_279 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

@[reducible] noncomputable def ec99905_2639_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727636) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_8 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_2639_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_15 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) ec99905_2639_1_16

@[reducible] noncomputable def ec99905_2639_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_2639_1_19

@[reducible] noncomputable def ec99905_2639_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_22

@[reducible] noncomputable def ec99905_2639_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) ec99905_2639_1_3

@[reducible] noncomputable def ec99905_2639_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2639_1_14

@[reducible] noncomputable def ec99905_2639_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_21

@[reducible] noncomputable def ec99905_2639_1_36 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99905_2639_1_18

@[reducible] noncomputable def ec99905_2639_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_2639_1_10

@[reducible] noncomputable def ec99905_2639_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727636) ec99905_2639_1_2

@[reducible] noncomputable def ec99905_2639_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_2639_1_23

@[reducible] noncomputable def ec99905_2639_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_18

@[reducible] noncomputable def ec99905_2639_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) ec99905_2639_1_11

@[reducible] noncomputable def ec99905_2639_1_42 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2639_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2639_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_2639_1_14

@[reducible] noncomputable def ec99905_2639_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) ec99905_2639_1_7

@[reducible] noncomputable def ec99905_2639_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_0

@[reducible] noncomputable def ec99905_2639_1_52 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_17 (ec99905_2639_1_8 e)

@[reducible] noncomputable def ec99905_2639_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) ec99905_2639_1_33

@[reducible] noncomputable def ec99905_2639_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_40

@[reducible] noncomputable def ec99905_2639_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_45

@[reducible] noncomputable def ec99905_2639_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) ec99905_2639_1_29

@[reducible] noncomputable def ec99905_2639_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2639_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2639_1_34

@[reducible] noncomputable def ec99905_2639_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_31

@[reducible] noncomputable def ec99905_2639_1_76 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99905_2639_1_40

@[reducible] noncomputable def ec99905_2639_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_35

@[reducible] noncomputable def ec99905_2639_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) ec99905_2639_1_41

@[reducible] noncomputable def ec99905_2639_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) ec99905_2639_1_44

@[reducible] noncomputable def ec99905_2639_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_2639_1_30

@[reducible] noncomputable def ec99905_2639_1_88 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_52 e)

@[reducible] noncomputable def ec99905_2639_1_109 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2639_1_88 e)

@[reducible] noncomputable def ec99905_2639_1_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec99905_2639_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2639_1_65

@[reducible] noncomputable def ec99905_2639_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_70

@[reducible] noncomputable def ec99905_2639_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_77

@[reducible] noncomputable def ec99905_2639_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_75

@[reducible] noncomputable def ec99905_2639_1_142 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_88 e)

@[reducible] noncomputable def ec99905_2639_1_145 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_2639_1_88 e)

@[reducible] noncomputable def ec99905_2639_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335286009876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335286009876) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335286009876))

@[reducible] noncomputable def ec99905_2639_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec99905_2639_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_131

@[reducible] noncomputable def ec99905_2639_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 787218472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 787218472) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 787218472))

@[reducible] noncomputable def ec99905_2639_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371327016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371327016) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 371327016))

@[reducible] noncomputable def ec99905_2639_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_2639_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_137

@[reducible] noncomputable def ec99905_2639_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1425961000))

@[reducible] noncomputable def ec99905_2639_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12120))

@[reducible] noncomputable def ec99905_2639_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec99905_2639_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec99905_2639_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727656) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335263727656))

@[reducible] noncomputable def ec99905_2639_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727636) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727636) (nat_lit 1) ec99905_2639_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24335263727636))

@[reducible] noncomputable def ec99905_2639_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_153

@[reducible] noncomputable def ec99905_2639_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_169

@[reducible] noncomputable def ec99905_2639_1_216 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_2639_1_32 (ec99905_2639_1_8 e)

@[reducible] noncomputable def ec99905_2639_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_196

@[reducible] noncomputable def ec99905_2639_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_217

@[reducible] noncomputable def ec99905_2639_1_230 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_17 (ec99905_2639_1_216 e)

@[reducible] noncomputable def ec99905_2639_1_231 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @ec99905_2639_1_27 (@ec99905_2639_1_20 (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2639_1_52 e)

@[reducible] noncomputable def ec99905_2639_1_235 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_164 m (ec99905_2639_1_88 e)

@[reducible] noncomputable def ec99905_2639_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_228

@[reducible] noncomputable def ec99905_2639_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) ec99905_2639_1_21 ec99905_2639_1_28 ec99905_2639_1_172

@[reducible] noncomputable def ec99905_2639_1_240 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_230 e)

@[reducible] noncomputable def ec99905_2639_1_241 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_18) :=
  ec99905_2639_1_36 ec99905_2639_1_28 ec99905_2639_1_179

@[reducible] noncomputable def ec99905_2639_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_18) :=
  ec99905_2639_1_36 ec99905_2639_1_24 ec99905_2639_1_179

@[reducible] noncomputable def ec99905_2639_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_0 ec99905_2639_1_25 ec99905_2639_1_170

@[reducible] noncomputable def ec99905_2639_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_236

@[reducible] noncomputable def ec99905_2639_1_251 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_235 e m)

@[reducible] noncomputable def ec99905_2639_1_253 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_62 ec99905_2639_1_99 (ec99905_2639_1_52 e)

@[reducible] noncomputable def ec99905_2639_1_255 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2639_1_235 e m)

@[reducible] noncomputable def ec99905_2639_1_258 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_231 e ec99905_2639_1_32

@[reducible] noncomputable def ec99905_2639_1_263 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_231 e ec99905_2639_1_43

@[reducible] noncomputable def ec99905_2639_1_265 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_253 e)

@[reducible] noncomputable def ec99905_2639_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_248

@[reducible] noncomputable def ec99905_2639_1_271 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_2639_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) ec99905_2639_1_19 (ec99905_2639_1_88 e) ec99905_2639_1_148

@[reducible] noncomputable def ec99905_2639_1_276 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_263 e)

@[reducible] noncomputable def ec99905_2639_1_277 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_258 e)

@[reducible] noncomputable def ec99905_2639_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_270

@[reducible] noncomputable def ec99905_2639_1_300 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_15 (ec99905_2639_1_258 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_2639_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_40) :=
  ec99905_2639_1_76 ec99905_2639_1_24 ec99905_2639_1_241

@[reducible] noncomputable def ec99905_2639_1_327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec99905_2639_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec99905_2639_1_10 ec99905_2639_1_232 ec99905_2639_1_178

@[reducible] noncomputable def ec99905_2639_1_332 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_164 m (ec99905_2639_1_276 e)

@[reducible] noncomputable def ec99905_2639_1_335 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_2639_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_2639_1_23 ec99905_2639_1_252 ec99905_2639_1_166

@[reducible] noncomputable def ec99905_2639_1_336 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @ec99905_2639_1_27 (@ec99905_2639_1_20 (@NPow.toPow Real (@Monoid.toNPow Real (@CommMonoid.toMonoid Real Real.instCommMonoid)))) (ec99905_2639_1_263 e) m

@[reducible] noncomputable def ec99905_2639_1_345 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_336 e m)

@[reducible] noncomputable def ec99905_2639_1_346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_2639_1_117 ec99905_2639_1_314

@[reducible] noncomputable def ec99905_2639_1_347 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_2639_1_336 e m)

@[reducible] noncomputable def ec99905_2639_1_349 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_15 (ec99905_2639_1_332 e m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_2639_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_2639_1_37 ec99905_2639_1_327

@[reducible] noncomputable def ec99905_2639_1_363 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2639_1_39 ec99905_2639_1_335

@[reducible] noncomputable def ec99905_2639_1_372 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) (ec99905_2639_1_345 e m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

@[reducible] noncomputable def ec99905_2639_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99905_2639_1_40) :=
  ec99905_2639_1_76 ec99905_2639_1_252 ec99905_2639_1_244

@[reducible] noncomputable def ec99905_2639_1_379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_45 ec99905_2639_1_252 ec99905_2639_1_245

@[reducible] noncomputable def ec99905_2639_1_384 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec99905_2639_1_258 e) ec99905_2639_1_238

@[reducible] noncomputable def ec99905_2639_1_388 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_62 (ec99905_2639_1_258 e) ec99905_2639_1_256

@[reducible] noncomputable def ec99905_2639_1_390 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_35) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) ec99905_2639_1_35 (ec99905_2639_1_277 e) ec99905_2639_1_239

@[reducible] noncomputable def ec99905_2639_1_391 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_2639_1_384 e)

@[reducible] noncomputable def ec99905_2639_1_394 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_391 e)

@[reducible] noncomputable def ec99905_2639_1_395 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_2639_1_388 e)

@[reducible] noncomputable def ec99905_2639_1_396 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727636) ec99905_2639_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727636) ec99905_2639_1_2 (ec99905_2639_1_336 e m) ec99905_2639_1_184

@[reducible] noncomputable def ec99905_2639_1_397 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2639_1_388 e)

@[reducible] noncomputable def ec99905_2639_1_398 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_2639_1_391 e)

@[reducible] noncomputable def ec99905_2639_1_399 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_388 e)

@[reducible] noncomputable def ec99905_2639_1_400 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_2639_1_394 e)

@[reducible] noncomputable def ec99905_2639_1_401 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_2639_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) ec99905_2639_1_30 (ec99905_2639_1_277 e) (ec99905_2639_1_271 e)

@[reducible] noncomputable def ec99905_2639_1_402 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_2639_1_399 e)

@[reducible] noncomputable def ec99905_2639_1_404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99905_2639_1_117 ec99905_2639_1_378

@[reducible] noncomputable def ec99905_2639_1_411 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727636) ec99905_2639_1_38 (ec99905_2639_1_396 e m)

@[reducible] noncomputable def ec99905_2639_1_420 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_2639_1_81 (ec99905_2639_1_401 e)

@[reducible] noncomputable def ec99905_2639_1_422 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2639_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_42 (ec99905_2639_1_235 e m) (ec99905_2639_1_349 e m)

@[reducible] noncomputable def ec99905_2639_1_424 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_70 (ec99905_2639_1_88 e) ec99905_2639_1_379

@[reducible] noncomputable def ec99905_2639_1_430 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 787218472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) ec99905_2639_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 787218472) ec99905_2639_1_7 (ec99905_2639_1_388 e) ec99905_2639_1_160

@[reducible] noncomputable def ec99905_2639_1_431 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) ec99905_2639_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727656) ec99905_2639_1_3 (ec99905_2639_1_391 e) ec99905_2639_1_183

@[reducible] noncomputable def ec99905_2639_1_432 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335286009876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) ec99905_2639_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335286009876) ec99905_2639_1_11 (ec99905_2639_1_391 e) ec99905_2639_1_146

@[reducible] noncomputable def ec99905_2639_1_434 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371327016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) ec99905_2639_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371327016) ec99905_2639_1_16 (ec99905_2639_1_394 e) ec99905_2639_1_165

@[reducible] noncomputable def ec99905_2639_1_435 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_74 (ec99905_2639_1_422 e m)

@[reducible] noncomputable def ec99905_2639_1_449 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_131) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_131 (ec99905_2639_1_53 m) (ec99905_2639_1_424 e)

@[reducible] noncomputable def ec99905_2639_1_451 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_2639_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_42 (ec99905_2639_1_388 e) (ec99905_2639_1_300 e)

@[reducible] noncomputable def ec99905_2639_1_453 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_2639_1_22 (ec99905_2639_1_332 e m) (ec99905_2639_1_372 e m)

@[reducible] noncomputable def ec99905_2639_1_459 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2639_1_74 (ec99905_2639_1_451 e)

@[reducible] noncomputable def ec99905_2639_1_470 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335263727656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335263727656) ec99905_2639_1_33) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335263727656) ec99905_2639_1_33 (ec99905_2639_1_336 e m) (ec99905_2639_1_431 e)

@[reducible] noncomputable def ec99905_2639_1_472 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12120) ec99905_2639_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12120) ec99905_2639_1_77 (ec99905_2639_1_399 e) (ec99905_2639_1_390 e)

@[reducible] noncomputable def ec99905_2639_1_474 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_2639_1_31 (ec99905_2639_1_258 e) (ec99905_2639_1_453 e m)

@[reducible] noncomputable def ec99905_2639_1_477 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_153) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_153 (ec99905_2639_1_277 e) (ec99905_2639_1_449 e m)

@[reducible] noncomputable def ec99905_2639_1_481 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335263727656) ec99905_2639_1_61 (ec99905_2639_1_470 e m)

@[reducible] noncomputable def ec99905_2639_1_491 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12120) ec99905_2639_1_132 (ec99905_2639_1_472 e)

@[reducible] noncomputable def ec99905_2639_1_497 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 371327016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 371327016) ec99905_2639_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 371327016) ec99905_2639_1_29 (ec99905_2639_1_388 e) (ec99905_2639_1_434 e)

@[reducible] noncomputable def ec99905_2639_1_498 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 787218472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 787218472) ec99905_2639_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 787218472) ec99905_2639_1_44 (ec99905_2639_1_399 e) (ec99905_2639_1_430 e)

@[reducible] noncomputable def ec99905_2639_1_499 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24335286009876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24335286009876) ec99905_2639_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24335286009876) ec99905_2639_1_41 (ec99905_2639_1_394 e) (ec99905_2639_1_432 e)

@[reducible] noncomputable def ec99905_2639_1_509 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 787218472) ec99905_2639_1_80 (ec99905_2639_1_498 e)

@[reducible] noncomputable def ec99905_2639_1_510 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24335286009876) ec99905_2639_1_79 (ec99905_2639_1_499 e)

@[reducible] noncomputable def ec99905_2639_1_514 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 371327016) ec99905_2639_1_72 (ec99905_2639_1_497 e)

@[reducible] noncomputable def ec99905_2639_1_526 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_2639_1_75 (ec99905_2639_1_235 e m) (ec99905_2639_1_474 e m)

@[reducible] noncomputable def ec99905_2639_1_531 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_196) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_196 (ec99905_2639_1_251 e m) (ec99905_2639_1_477 e m)

@[reducible] noncomputable def ec99905_2639_1_539 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_217) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_217 ec99905_2639_1_257 (ec99905_2639_1_531 e m)

@[reducible] noncomputable def ec99905_2639_1_543 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_137) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_2639_1_137 (ec99905_2639_1_394 e) (ec99905_2639_1_526 e m)

@[reducible] noncomputable def ec99905_2639_1_544 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_228) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_228 (ec99905_2639_1_142 e) (ec99905_2639_1_539 e m)

@[reducible] noncomputable def ec99905_2639_1_548 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_236) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_236 ec99905_2639_1_232 (ec99905_2639_1_544 e m)

@[reducible] noncomputable def ec99905_2639_1_553 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_169) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec99905_2639_1_169 (ec99905_2639_1_388 e) (ec99905_2639_1_543 e m)

@[reducible] noncomputable def ec99905_2639_1_554 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_2639_1_202 (ec99905_2639_1_553 e m)

@[reducible] noncomputable def ec99905_2639_1_564 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_248) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_248 (ec99905_2639_1_240 e) (ec99905_2639_1_548 e m)

@[reducible] noncomputable def ec99905_2639_1_565 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) ec99905_2639_1_270) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) ec99905_2639_1_270 (ec99905_2639_1_265 e) (ec99905_2639_1_564 e m)

@[reducible] noncomputable def ec99905_2639_1_568 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

@[reducible] noncomputable def ec99905_2639_1_678 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_235 e m

@[reducible] noncomputable def ec99905_2639_1_684 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_22) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_453 e m

@[reducible] noncomputable def ec99905_2639_1_692 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_435 e m

@[reducible] noncomputable def ec99905_2639_1_694 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_554 e m

@[reducible] noncomputable def ec99905_2639_1_695 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_411 e m

@[reducible] noncomputable def ec99905_2639_1_696 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_332 e m

@[reducible] noncomputable def ec99905_2639_1_700 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec99905_2639_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_474 e m

@[reducible] noncomputable def ec99905_2639_1_701 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_345 e m

@[reducible] noncomputable def ec99905_2639_1_703 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_255 e m

@[reducible] noncomputable def ec99905_2639_1_704 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_347 e m

@[reducible] noncomputable def ec99905_2639_1_706 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_349 e m

@[reducible] noncomputable def ec99905_2639_1_709 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_336 e m

@[reducible] noncomputable def ec99905_3645_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_9 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)

@[reducible] noncomputable def ec99905_3645_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_15 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_21 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_1

@[reducible] noncomputable def ec99905_3645_1_32 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Nat :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)

@[reducible] noncomputable def ec99905_3645_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_10

@[reducible] noncomputable def ec99905_3645_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) ec99905_3645_1_13

@[reducible] noncomputable def ec99905_3645_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) ec99905_3645_1_25

@[reducible] noncomputable def ec99905_3645_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_24

@[reducible] noncomputable def ec99905_3645_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_0

@[reducible] noncomputable def ec99905_3645_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_16

@[reducible] noncomputable def ec99905_3645_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_3645_1_22

@[reducible] noncomputable def ec99905_3645_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) ec99905_3645_1_26

@[reducible] noncomputable def ec99905_3645_1_48 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_3645_1_16

@[reducible] noncomputable def ec99905_3645_1_49 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_6 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) ec99905_3645_1_6

@[reducible] noncomputable def ec99905_3645_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_6

@[reducible] noncomputable def ec99905_3645_1_51 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_3645_1_10

@[reducible] noncomputable def ec99905_3645_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) ec99905_3645_1_14

@[reducible] noncomputable def ec99905_3645_1_62 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_19 (ec99905_3645_1_9 e)

@[reducible] noncomputable def ec99905_3645_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) ec99905_3645_1_36

@[reducible] noncomputable def ec99905_3645_1_70 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99905_3645_1_33

@[reducible] noncomputable def ec99905_3645_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_50

@[reducible] noncomputable def ec99905_3645_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) ec99905_3645_1_53

@[reducible] noncomputable def ec99905_3645_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_42

@[reducible] noncomputable def ec99905_3645_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42

@[reducible] noncomputable def ec99905_3645_1_84 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) ec99905_3645_1_50

@[reducible] noncomputable def ec99905_3645_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_33

@[reducible] noncomputable def ec99905_3645_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) ec99905_3645_1_47

@[reducible] noncomputable def ec99905_3645_1_100 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_3645_1_62 e)

@[reducible] noncomputable def ec99905_3645_1_103 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_62 e)

@[reducible] noncomputable def ec99905_3645_1_112 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_19 (ec99905_3645_1_32 e)

@[reducible] noncomputable def ec99905_3645_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88

@[reducible] noncomputable def ec99905_3645_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80

@[reducible] noncomputable def ec99905_3645_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71

@[reducible] noncomputable def ec99905_3645_1_170 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_112 e)

@[reducible] noncomputable def ec99905_3645_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99905_3645_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec99905_3645_1_15 ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_3645_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26476548))

@[reducible] noncomputable def ec99905_3645_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215545319428))

@[reducible] noncomputable def ec99905_3645_1_192 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640))

@[reducible] noncomputable def ec99905_3645_1_196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862980) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862980))

@[reducible] noncomputable def ec99905_3645_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862984))

@[reducible] noncomputable def ec99905_3645_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9407839477591871325285600))

@[reducible] noncomputable def ec99905_3645_1_207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 110100504))

@[reducible] noncomputable def ec99905_3645_1_290 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_91 ec99905_3645_1_102 (ec99905_3645_1_62 e)

@[reducible] noncomputable def ec99905_3645_1_297 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_3645_1_290 e)

@[reducible] noncomputable def ec99905_3645_1_304 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_297 e)

@[reducible] noncomputable def ec99905_3645_1_310 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_290 e)

@[reducible] noncomputable def ec99905_3645_1_317 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_213 (ec99905_3645_1_62 e) ec99905_3645_1_45

@[reducible] noncomputable def ec99905_3645_1_326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec99905_3645_1_1 ec99905_3645_1_99 ec99905_3645_1_192

@[reducible] noncomputable def ec99905_3645_1_327 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) ec99905_3645_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) ec99905_3645_1_26 (ec99905_3645_1_103 e) ec99905_3645_1_184

@[reducible] noncomputable def ec99905_3645_1_330 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_297 e)

@[reducible] noncomputable def ec99905_3645_1_344 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_317 e)

@[reducible] noncomputable def ec99905_3645_1_352 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Int :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Int.ceil Real Real.instRing Real.linearOrder Real.instFloorRing (ec99905_3645_1_297 e)

@[reducible] noncomputable def ec99905_3645_1_361 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) (nat_lit 1) (ec99905_3645_1_310 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2525680))

@[reducible] noncomputable def ec99905_3645_1_374 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Int :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @Neg.neg Int Int.instNegInt (ec99905_3645_1_352 e)

@[reducible] noncomputable def ec99905_3645_1_375 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_27 (ec99905_3645_1_352 e)

@[reducible] noncomputable def ec99905_3645_1_378 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_375 e)

@[reducible] noncomputable def ec99905_3645_1_379 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_3645_1_375 e)

@[reducible] noncomputable def ec99905_3645_1_388 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_375 e)

@[reducible] noncomputable def ec99905_3645_1_393 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_27 (ec99905_3645_1_374 e)

@[reducible] noncomputable def ec99905_3645_1_399 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_3645_1_393 e)

@[reducible] noncomputable def ec99905_3645_1_405 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_21 (ec99905_3645_1_375 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_3645_1_406 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_15 (ec99905_3645_1_375 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99905_3645_1_417 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) ec99905_3645_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) ec99905_3645_1_47 (ec99905_3645_1_62 e) (ec99905_3645_1_327 e)

@[reducible] noncomputable def ec99905_3645_1_419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99905_3645_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99905_3645_1_22 ec99905_3645_1_282 ec99905_3645_1_175

@[reducible] noncomputable def ec99905_3645_1_420 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) ec99905_3645_1_14) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) ec99905_3645_1_14 (ec99905_3645_1_290 e) ec99905_3645_1_207

@[reducible] noncomputable def ec99905_3645_1_422 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) ec99905_3645_1_0 ec99905_3645_1_282 ec99905_3645_1_206

@[reducible] noncomputable def ec99905_3645_1_425 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec99905_3645_1_426 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_49 (ec99905_3645_1_297 e) ec99905_3645_1_191

@[reducible] noncomputable def ec99905_3645_1_428 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) ec99905_3645_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862980) ec99905_3645_1_25 (ec99905_3645_1_297 e) ec99905_3645_1_196

@[reducible] noncomputable def ec99905_3645_1_429 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec99905_3645_1_430 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_21 (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_3645_1_432 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Int :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (ec99905_3645_1_352 e) ec99905_3645_1_40

@[reducible] noncomputable def ec99905_3645_1_434 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_378 e ec99905_3645_1_111

@[reducible] noncomputable def ec99905_3645_1_440 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) ec99905_3645_1_24 ec99905_3645_1_55 (ec99905_3645_1_361 e)

@[reducible] noncomputable def ec99905_3645_1_445 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_27 (ec99905_3645_1_432 e)

@[reducible] noncomputable def ec99905_3645_1_450 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_445 e)

@[reducible] noncomputable def ec99905_3645_1_451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419

@[reducible] noncomputable def ec99905_3645_1_460 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)

@[reducible] noncomputable def ec99905_3645_1_467 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) ec99905_3645_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) ec99905_3645_1_13 (ec99905_3645_1_375 e) ec99905_3645_1_199

@[reducible] noncomputable def ec99905_3645_1_468 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_51 (ec99905_3645_1_375 e) ec99905_3645_1_183

@[reducible] noncomputable def ec99905_3645_1_470 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)

@[reducible] noncomputable def ec99905_3645_1_473 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) ec99905_3645_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_49 (ec99905_3645_1_375 e) ec99905_3645_1_191

@[reducible] noncomputable def ec99905_3645_1_479 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_3645_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_51 ec99905_3645_1_111 (ec99905_3645_1_406 e)

@[reducible] noncomputable def ec99905_3645_1_482 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_48 ec99905_3645_1_111 (ec99905_3645_1_405 e)

@[reducible] noncomputable def ec99905_3645_1_483 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec99905_3645_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec99905_3645_1_2 ec99905_3645_1_55 (ec99905_3645_1_429 e)

@[reducible] noncomputable def ec99905_3645_1_484 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_3645_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_445 e)

@[reducible] noncomputable def ec99905_3645_1_486 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) ec99905_3645_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) ec99905_3645_1_39 ec99905_3645_1_28 (ec99905_3645_1_440 e)

@[reducible] noncomputable def ec99905_3645_1_487 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) ec99905_3645_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) ec99905_3645_1_53 (ec99905_3645_1_62 e) (ec99905_3645_1_420 e)

@[reducible] noncomputable def ec99905_3645_1_490 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec99905_3645_1_317 e) ec99905_3645_1_270

@[reducible] noncomputable def ec99905_3645_1_494 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_91 (ec99905_3645_1_317 e) ec99905_3645_1_292

@[reducible] noncomputable def ec99905_3645_1_496 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec99905_3645_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec99905_3645_1_31 ec99905_3645_1_282 ec99905_3645_1_326

@[reducible] noncomputable def ec99905_3645_1_497 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ Real.exp (ec99905_3645_1_490 e)

@[reducible] noncomputable def ec99905_3645_1_502 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_494 e)

@[reducible] noncomputable def ec99905_3645_1_503 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → Real :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_497 e)

@[reducible] noncomputable def ec99905_3645_1_509 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_21 (ec99905_3645_1_494 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99905_3645_1_515 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)

@[reducible] noncomputable def ec99905_3645_1_519 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) ec99905_3645_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) ec99905_3645_1_36 ec99905_3645_1_111 (ec99905_3645_1_467 e)

@[reducible] noncomputable def ec99905_3645_1_533 :
    OAI.NumberTheory.Transcendence.Mobile.Layout → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) ec99905_3645_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) ec99905_3645_1_41 (ec99905_3645_1_330 e) ec99905_3645_1_422

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Logs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.apply_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complex logarithms of algebraic numbers
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Complex

/-- Complex logarithms of (nonzero) algebraic numbers; all branches. -/
def logSpace : Submodule ℚ ℂ where
  carrier := {z | exp z ∈ qbar}
  zero_mem' := show exp 0 ∈ qbar by rw [exp_zero]; exact qbar.one_mem
  add_mem' {x y} hx hy :=
    show exp (x + y) ∈ qbar by rw [exp_add]; exact qbar.mul_mem hx hy
  smul_mem' r z hz := by
    change IsIntegral ℚ (exp (r • z))
    apply IsIntegral.of_pow r.den_pos
    rw [← exp_nat_mul, Rat.smul_def, ← mul_assoc,
      show (r.den : ℂ) * r = (r.num : ℂ) by exact_mod_cast r.den_mul_eq_num]
    rw [exp_int_mul]
    exact zpow_mem (show exp z ∈ qbar from hz) _

@[simp] theorem mem_logSpace (z : ℂ) : z ∈ logSpace ↔ exp z ∈ qbar := Iff.rfl

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_ModCyc
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.mem_logSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite cyclotomic characters

We package standard roots of unity `tateRoot n` and additive characters `tateChar n` in
the field `qbar`, and the finite cyclotomic character `modCyc n` of `GQ`.
At n=0 the definitions give the trivial roots and characters.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence

open Complex
open scoped Real

/-- The standard additive character modulo n in the field of algebraic numbers. -/
def tateChar (n : ℕ) : AddChar (ZMod n) qbar :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    { toFun := fun a => ⟨ZMod.stdAddChar a, by
        change IsIntegral ℚ _
        apply IsIntegral.of_pow (NeZero.pos n)
        rw [← AddChar.map_nsmul_eq_pow]
        simp [isIntegral_one]⟩
      map_zero_eq_one' := Subtype.ext ZMod.stdAddChar.map_zero_eq_one
      map_add_eq_mul' := fun a b => Subtype.ext (ZMod.stdAddChar.map_add_eq_mul a b) }

/-- Our primitive root of unity. -/
def tateRoot (n : ℕ) : qbar := tateChar n 1

@[simp] theorem tateChar_one (n : ℕ) : tateChar n 1 = tateRoot n := rfl

theorem coe_tateChar {n : ℕ} [NeZero n] (a : ZMod n) :
    (tateChar n a : ℂ) = ZMod.stdAddChar a := by
  rw [tateChar, dite_eq_right (NeZero.ne n)]
  rfl

theorem coe_tateChar_intCast (n : ℕ) (a : ℤ) :
    (tateChar n (a : ZMod n) : ℂ) = exp (2 * π * I * a / n) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [coe_tateChar, ZMod.stdAddChar_coe]

theorem coe_tateRoot (n : ℕ) :
    (tateRoot n : ℂ) = exp (2 * π * I / n) := by
  simpa using coe_tateChar_intCast n 1

theorem isPrimitiveRoot_tateRoot (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (tateRoot n) n := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ qbar.val.injective
  change IsPrimitiveRoot (tateRoot n : ℂ) n
  rw [coe_tateRoot]
  exact Complex.isPrimitiveRoot_exp n (NeZero.ne _)

theorem tateChar_natCast (n a : ℕ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_nsmul_eq_pow a 1

@[simp] theorem tateChar_ne_zero {n : ℕ} (a : ZMod n) : tateChar n a ≠ 0 := by
  intro h
  simpa [h] using (tateChar n).map_add_eq_mul a (-a)

@[simp] theorem tateRoot_ne_zero (n : ℕ) : tateRoot n ≠ 0 := tateChar_ne_zero _

@[simp] theorem tateChar_pow {n : ℕ} (a : ZMod n) : tateChar n a ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp

@[simp] theorem tateRoot_pow (n : ℕ) : tateRoot n ^ n = 1 := tateChar_pow _

theorem exists_tateChar {n : ℕ} [NeZero n] {z : qbar} (hz : z ^ n = 1) :
    ∃ a : ZMod n, tateChar n a = z := by
  obtain ⟨i, _, rfl⟩ := (isPrimitiveRoot_tateRoot n).eq_pow_of_pow_eq_one hz
  exact ⟨_, tateChar_natCast n i⟩

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_PadicLogarithms_LogData
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Kummer cocycles of logarithms

We bundle logarithms of tuples of algebraic numbers; attach Kummer cocycles at each
finite level, with compatibility across levels; deduce joint openness in the independent,
finite, number field case (`LogData.exists_gal`).
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms


/-- An indexed family of complex logarithms of algebraic numbers in a given field. -/
structure LogData (K : IntermediateField ℚ ℂ) (I : Type*) where
  alpha : I → qbar
  mem (i : I) : (alpha i : ℂ) ∈ K
  ell : I → ℂ
  exp_ell (i : I) : Complex.exp (ell i) = alpha i

namespace LogData

attribute [simp] exp_ell

variable {K : IntermediateField ℚ ℂ} {I : Type*} (L : LogData K I)

theorem ell_mem_logSpace (i : I) : L.ell i ∈ logSpace := by
  rw [mem_logSpace, exp_ell]
  exact (L.alpha i).property

@[simp] theorem alpha_ne_zero (i : I) : L.alpha i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [L.exp_ell i, h]; rfl)

@[simp] theorem gal_alpha (σ : GK K) (i : I) : (σ : GQ) (L.alpha i) = L.alpha i :=
  (mem_GK K).mp σ.property _ (L.mem i)

/-- Chosen n-th roots. -/
def root (n : ℕ) (i : I) : qbar :=
  ⟨Complex.exp (L.ell i / n), by
    rw [← mem_logSpace, div_eq_inv_mul]
    simpa [Rat.smul_def] using logSpace.smul_mem (n : ℚ)⁻¹ (L.ell_mem_logSpace i)⟩

theorem coe_root (n : ℕ) (i : I) :
    (L.root n i : ℂ) = Complex.exp (L.ell i / n) := rfl

@[simp] theorem root_ne_zero (n : ℕ) (i : I) : L.root n i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [← L.coe_root n i, h]; rfl)

@[simp] theorem root_pow (n : ℕ) [NeZero n] (i : I) :
    L.root n i ^ n = L.alpha i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ n = _
  rw [coe_root, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n), exp_ell]

theorem exists_kum (n : ℕ) [NeZero n] (σ : GK K) (i : I) :
    ∃ a, (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  have h : ((σ : GQ) (L.root n i) / L.root n i) ^ n = 1 := by
    rw [div_pow, ← map_pow, root_pow, gal_alpha, div_self (L.alpha_ne_zero i)]
  obtain ⟨a, ha⟩ := exists_tateChar h
  exact ⟨a, by rw [ha, mul_div_cancel₀ _ (L.root_ne_zero n i)]⟩

/-- Kummer cocycle. -/
def kum (n : ℕ) (σ : GK K) (i : I) : ZMod n :=
  if h : n = 0 then 0 else
    have : NeZero n := ⟨h⟩
    (L.exists_kum n σ i).choose

@[simp] theorem kum_level_zero (σ : GK K) : L.kum 0 σ = 0 :=
  funext fun _ => dite_eq_left rfl

/-- Trivial logarithms. -/
def zero (K : IntermediateField ℚ ℂ) (I : Type*) : LogData K I where
  alpha := 1
  mem _ := K.one_mem
  ell := 0
  exp_ell := by simp

variable (K I) in
@[simp] theorem zero_alpha : (zero K I).alpha = 1 := rfl

variable (K I) in
@[simp] theorem zero_ell : (zero K I).ell = 0 := rfl

variable (K I) in
@[simp] theorem zero_root (n : ℕ) : (zero K I).root n = 1 := by
  funext i
  exact Subtype.ext (by simp [coe_root])

end LogData
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end


