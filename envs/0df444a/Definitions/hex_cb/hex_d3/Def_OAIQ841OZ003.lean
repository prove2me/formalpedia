-- Prove2me | Definitions.hex_cb.hex_d3.Def_OAIQ841OZ003
-- name    : OAIQ841OZ003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T11:14:35.400225+00:00
-- url     : https://prove2.me/theorems/cbd32da9-42d9-5c2c-a835-29da82a1d775
-- title:
--   Definitions bundle OAIQ841OZ003 of the split of OpenAI, Algebraic independence of odd zeta values
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 642 declarations of OpenAI's Lean: 190 definitions, 33 inductive types or structures, 27 instances and 392 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Actions`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Actions.Complete`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Match`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.family`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.key`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.move`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.mul`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.cmp`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.et`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.perm`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.point`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Γ`, `OAI.NumberTheory.Transcendence.Curves.Bipartite.Split.Frames`, `OAI.NumberTheory.Transcendence.Curves.Bipartite.Trace`, `OAI.NumberTheory.Transcendence.Curves.Bipartite.Trace.Flat`, `OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim`, `OAI.NumberTheory.Transcendence.Curves.Continuation.Course`, `OAI.NumberTheory.Transcendence.Curves.Continuation.Course.localized`, `OAI.NumberTheory.Transcendence.Curves.Continuation.Course.raw`, `OAI.NumberTheory.Transcendence.Curves.Continuation.Display.Sound.iso`, `OAI.NumberTheory.Transcendence.Curves.Continuation.Display.Sound.system`, `OAI.NumberTheory.Transcendence.Curves.Continuation.Display.page`, `OAI.NumberTheory.Transcendence.Curves.Continuation.Display.paint`, `OAI.NumberTheory.Transcendence.Curves.Continuation.Display.scan`, `OAI.NumberTheory.Transcendence.Curves.Continuation.Passage.eval`, `OAI.NumberTheory.Transcendence.Curves.Continuation.System.BackwardGauge`, `OAI.NumberTheory.Transcendence.Curves.Continuation.System.Control`, `OAI.NumberTheory.Transcendence.Curves.Continuation.System.H`, `OAI.NumberTheory.Transcendence.Curves.Continuation.System.I`, `OAI.NumberTheory.Transcendence.Curves.Continuation.System.along`, `OAI.NumberTheory.Transcendence.Curves.Continuation.System.atoms`, `OAI.NumberTheory.Transcendence.Curves.Continuation.System.full`, `OAI.NumberTheory.Transcendence.Curves.Continuation.System.fullG`, `OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap`, `OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame`, `OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis`, `OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor`, `OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom`, `OAI.NumberTheory.Transcendence.Curves.Cover.Clopen` and 183 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Curves_Continuation_Course`, `Transcendence_Curves_Continuation_Display`, `Transcendence_Curves_Continuation_Localization`, `Transcendence_Curves_Continuation_Passage`, `Transcendence_Curves_Continuation_Spec`, `Transcendence_Curves_Continuation_System`, `Transcendence_Curves_Continuation_Tracing`, `Transcendence_Curves_Cover_Analytic`, `Transcendence_Curves_Cover_BaseChange`, `Transcendence_Curves_Cover_Branch`, `Transcendence_Curves_Cover_Defs`, `Transcendence_Curves_Cover_Different`, `Transcendence_Curves_Cover_Frame`, `Transcendence_Curves_Cover_FrameDefs`, `Transcendence_Curves_Cover_IsChange`, `Transcendence_Curves_Cover_RET`, `Transcendence_Curves_Cover_Splitting`, `Transcendence_Curves_Cover_Tame`, `Transcendence_Curves_Integrals_Frame`, `Transcendence_Curves_Localization_Defs`, `Transcendence_Curves_Localization_Geometry`, `Transcendence_Curves_Paths_ArithmeticBridge`, `Transcendence_Curves_Paths_GalExists`, `Transcendence_Curves_Paths_GalRel`, `Transcendence_Curves_Paths_Graph`, `Transcendence_Curves_Paths_Sheets`, `Transcendence_Curves_Paths_TopRealize`, `Transcendence_Curves_Punctured`, `Transcendence_Curves_RCost_SplitDiagonal`, `Transcendence_Curves_RCost_TaylorSplit`, `Transcendence_Curves_RCost_TracePoly`, `Transcendence_Curves_RCost_Wjets`, `Transcendence_Curves_Taylor_Economy`, `Transcendence_Curves_Taylor_FiberField`, `Transcendence_Curves_Taylor_Growth`, `Transcendence_Curves_Taylor_SpectralKit`, `Transcendence_Curves_Taylor_Transfer`, `Transcendence_Curves_Taylor_TransferProof`, `Transcendence_Curves_Taylor_WindowKit`, `Transcendence_Curves_Taylor_WindowProof`, `Transcendence_Deep_Comonad_Algebra`, `Transcendence_Deep_Comonad_Geom`, `Transcendence_Deep_Lisse_Affine`, `Transcendence_Deep_Lisse_Basic`, `Transcendence_Deep_Lisse_EtGalois`, `Transcendence_Deep_Lisse_Near`, `Transcendence_Deep_Lisse_Operations`, `Transcendence_Deep_Lisse_Paths`, `Transcendence_Deep_Lisse_TopPath`, `Transcendence_Fields_Automorphism`, `Transcendence_Geo_QC_BaseChange`, `Transcendence_Geo_TopSite_Basic`, `Transcendence_Geo_TopSite_Local`, `Transcendence_Geo_TopSite_Reg`, `Transcendence_Geo_TopSite_Total`, `Transcendence_Geo_Topos_GermMap`, `Transcendence_Groups_RSys_Defs`, `Transcendence_LinearAlgebra_SpanMap`, `Transcendence_MumfordTate_Laurent_Puiseux`.
--
--   **Imports.** It imports the bundle `OAIQ841OZ026` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ841OZ008`, `OAIQ841OZ009` and `OAIQ841OZ010`; the statements `OAI_NumberTheory_Transcendence_Compiler_Principle_assembled`, `OAI_NumberTheory_Transcendence_Compiler_Strategy_terminal_of_expands`, `OAI_NumberTheory_Transcendence_Curves_Continuation_ContinuationClaim_assembled`, `OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_Cover_FrameSheets_assembled`, `OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_Cover_HasTransferQual_assembled`, `OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_Perfect_assembled`, `OAI.NumberTheory.Transcendence.Curves.Perfect.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_ProGalois_assembled`, `OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled_s841`, `OAI_NumberTheory_Transcendence_LoopD_Engine_EngineScales_assemblyStep` and `OAI_NumberTheory_Transcendence_LoopD_WorldScales_assemblyStep`; the proofs of `OAI_NumberTheory_Transcendence_Compiler_Strategy_terminal_of_expands`, `OAI_NumberTheory_Transcendence_Curves_CurveTopo_assembled`, `OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled_s841`, `OAI_NumberTheory_Transcendence_Tensor_Sensor_SensorCore_assemblyStep` and `OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assemblyStep_s841`.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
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
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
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
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Definitions.hex_13.hex_ac.Def_OAIQ841OZ026

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Punctured
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_core _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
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

/-! ## Segment homotopies and paths -/
section segments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : Set E}

variable {x y z : s}

lemma segPath_symm (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).symm = segPath y x (by rwa [segment_symm]) := by
  unfold segPath
  rw [← mk_symm]
  apply congrArg mk
  ext b
  exact congrArg (fun p => p b) (Path.segment_symm (x : E) y)

end segments

/-! ## Punctured line -/
variable (A : Finset ℂ)

variable {A}

/-! ## Direct paths -/

variable {x y z : U A}

lemma direct_symm (x y : U A) : (direct x y).symm = direct y x := by
  by_cases h : segment ℝ (x : ℂ) y ⊆ U A
  · rw [direct_eq h, direct_eq (by rwa [segment_symm]), segPath_symm]
  · unfold direct
    rw [dite_eq_right h, dite_eq_right (by rwa [segment_symm])]
    simp

lemma eventually_direct_trans_left (h : segment ℝ (y : ℂ) z ⊆ U A) :
    ∀ᶠ x in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hy, hz⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun x hx => direct_trans hc hsub hx hy hz

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}

/-! ## Quantitative geometry -/

/-- A path class given by `n` steps along edges, allowing stationary
steps. For example, `Short R 0 p` means a constant path based in the core. -/
inductive Short (R : ℝ) {x : U A} : ℕ → {y : U A} → πpath x y → Prop where
| refl (hx : InCore R x) : Short R 0 (.refl x)
| step {n : ℕ} {y z : U A} {p : πpath x y} (hp : Short R n p) (h : Edge R y z) :
    Short R (n + 1) (p.trans (direct y z))

/-! ## Localization packet -/

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {A : Finset ℂ} {ι ι' ι'' : Type*} [Fintype ι] [DecidableEq ι]

/-- Taylor series matrix of frame at center. -/
def System.H (s : System A ι) (x : U A) : Matrix ι ι (PowerSeries ℂ) :=
  Matrix.of fun i j => taylorSeries x (fun z => s.T (direct x (toU A z)) i j)

/-- Taylor series matrix of inverse frame at center. -/
def System.I (s : System A ι) (x : U A) : Matrix ι ι (PowerSeries ℂ) :=
  Matrix.of fun i j => taylorSeries x (fun z => s.T (direct (toU A z) x) i j)

def System.full (s : System A ι) (m t : ℕ) (z : ℕ → U A) :
    Matrix (ι × Fin m) (ι × Fin (len m t)) ℂ :=
  jetMat m (s.I (z t)) *
    ((1 : Matrix ι ι ℂ) ⊗ₖ tau m t (fun i => (z i : ℂ))) *
    jetMat (len m t) (s.H (z 0))

def System.fullG (s : System A ι) (m t : ℕ) (z : ℕ → U A)
    (a : Matrix ι ι' ℂ) (b : Matrix ι'' ι ℂ) :
    Matrix (ι'' × Fin m) (ι' × Fin (len m t)) ℂ :=
  (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * s.full m t z *
    (a ⊗ₖ (1 : Matrix (Fin (len m t)) (Fin (len m t)) ℂ))

variable {m n : ℕ} [Fintype ι'] [DecidableEq ι']

/-- Analytic continuation theorem.

Fix core radius `R` and desired exponent `k` for the low modes. Take a sufficiently
fine subdivision of any fixed finite length. Let accuracy parameter `X` be sufficiently
large. For all depths `m` sufficiently large (polynomial threshold), uniformly over
systems and punctures with the indicated dimension, growth and geometry bounds, we can
model jet continuation by short paths in a slightly larger core. Arbitrary moderately
sized input/output change matrices are allowed.
-/
def ContinuationClaim : Prop :=
  ∀ (R k : ℝ), 100 ≤ R → 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ X : ℝ in atTop, ∀ (m : ℕ) (_ : X^20 ≤ m)
        {A : Finset ℂ} (_ : Geometry A R)
        {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
        (s : System A ι) (z : ℕ → U A) (_ : Chain R δ t z)
        (a : Matrix ι ι' ℂ) (b : Matrix ι'' ι ℂ),
        (Fintype.card ι : ℝ) ≤ Real.exp (m / X^20) →
        (∀ {x y}, Edge (Real.exp (X^20)) x y → MatSmall (m / X^20) (s.T (direct x y))) →
        MatSmall (m / X^20) a →
        MatSmall (m / X^20) b →
        HasModel (C * m) (-X * m) (Fintype.card ι * (m : ℝ) / X) (-k * m)
          {g | ∃ p : πpath (z 0) (z t), Short (4 * R) ⌈X^20⌉₊ p ∧ g = b * s.T p * a}
          ((z 0 : ℂ) - z t) (b * s.T (path t z) * a) (s.fullG m t z a b)

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Geometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma InCore.mono (hx : InCore R x) (hR : 0 < R) (hrs : R ≤ S) : InCore S x where
  norm_le := hx.norm_le.trans hrs
  le_dist ha := (one_div_le_one_div_of_le hR hrs).trans (hx.le_dist ha)

lemma dist_pos_puncture (x : U A) {a : ℂ} (ha : a ∈ A) :
    0 < dist (x : ℂ) a :=
  dist_pos.mpr fun he => x.prop (he.symm ▸ ha)

lemma InCore.ball_subset (hx : InCore R x) : ball (x : ℂ) (1 / R) ⊆ U A :=
  fun _ hz h => (hx.le_dist h).not_gt (mem_ball'.mp hz)

lemma InCore.of_near (hx : InCore R x) {d : ℝ} (hxy : dist x y ≤ d)
    (hn : R + d ≤ S) (hd : 1 / S + d ≤ 1 / R) : InCore S y where
  norm_le := by
    calc
      _ ≤ ‖(x : ℂ)‖ + dist (x : ℂ) y := by
        rw [dist_comm, dist_eq_norm]
        exact norm_le_insert' ..
      _ ≤ R + d := add_le_add hx.norm_le hxy
      _ ≤ _ := hn
  le_dist {a} ha := by
    have h := hd.trans (hx.le_dist ha)
    change dist (x : ℂ) y ≤ d at hxy
    linarith [dist_triangle (x : ℂ) y a]

lemma InCore.of_close (hx : InCore R x) (hR : 1 ≤ R)
    (hxy : dist x y ≤ 1 / R / 2) : InCore (2 * R) y := by
  apply hx.of_near hxy
  · linarith [one_div_le_one_div_of_le one_pos hR]
  · rw [mul_comm 2, ← div_div]; linarith

/-! ## Edges -/

lemma Edge.refl (hx : InCore R x) : Edge R x x := by
  refine ⟨hx, hx, ?_, ?_⟩ <;> intro _ _ <;> rw [dist_self] <;> positivity

lemma Edge.symm (h : Edge R x y) : Edge R y x :=
  ⟨h.target, h.source,
    fun ha => (dist_comm y x).trans_le (h.right ha),
    fun ha => (dist_comm y x).trans_le (h.left ha)⟩

lemma Edge.mono (h : Edge R x y) (hR : 0 < R) (hrs : R ≤ S) : Edge S x y :=
  ⟨h.source.mono hR hrs, h.target.mono hR hrs, h.left, h.right⟩

lemma Edge.of_dist (hx : InCore R x) (hy : InCore R y)
    (hxy : dist x y ≤ 1 / R / 2) : Edge R x y :=
  ⟨hx, hy,
    fun ha => hxy.trans (by gcongr; exact hx.le_dist ha),
    fun ha => hxy.trans (by gcongr; exact hy.le_dist ha)⟩

lemma Edge.of_close (hx : InCore R x) (hR : 1 ≤ R)
    (hxy : dist x y ≤ 1 / R / 4) : Edge (2 * R) x y := by
  have hr := one_pos.trans_le hR
  exact .of_dist (hx.mono hr (by linarith)) (hx.of_close hR (by
      linarith [one_div_pos.mpr hr]))
    (by rw [mul_comm 2, ← div_div]; linarith)

lemma mem_bubble {t : ℂ} :
    t ∈ bubble x ↔ ∀ a ∈ A, dist (x : ℂ) t < dist (x : ℂ) a := by
  simp only [bubble, mem_iInter, mem_ball']

lemma convex_bubble (x : U A) : Convex ℝ (bubble x) :=
  convex_iInter fun _ => convex_iInter fun _ => convex_ball ..

lemma self_mem_bubble (x : U A) : (x : ℂ) ∈ bubble x :=
  mem_bubble.mpr fun _ ha => (dist_self _).trans_lt (dist_pos_puncture x ha)

lemma bubble_subset (x : U A) : bubble x ⊆ U A :=
  fun _ ht ha => lt_irrefl _ (mem_bubble.mp ht _ ha)

lemma Edge.mem_bubble (h : Edge R x y) : (y : ℂ) ∈ bubble x :=
  Kernel.mem_bubble.mpr fun _ ha =>
    (h.left ha).trans_lt (half_lt_self (dist_pos_puncture x ha))

lemma Edge.segment_subset (h : Edge R x y) :
    segment ℝ (x : ℂ) y ⊆ U A :=
  ((convex_bubble x).segment_subset (self_mem_bubble x) h.mem_bubble).trans (bubble_subset x)

/-! ## Short paths -/

variable {n m : ℕ} {p : πpath x y}

lemma Short.target (hp : Short R n p) : InCore R y := by
  cases hp with
  | refl hx => exact hx
  | step _ h => exact h.target

lemma Edge.short (h : Edge R x y) : Short R 1 (direct x y) := by
  simpa only [refl_trans] using (Short.refl h.source).step h

lemma Short.trans (hp : Short R n p) {q : πpath y z} (hq : Short R m q) :
    Short R (n + m) (p.trans q) := by
  induction hq with
  | refl _ => simpa only [trans_refl, Nat.add_zero] using hp
  | step _ h ih =>
    rw [← trans_assoc, ← Nat.add_assoc]
    exact ih.step h

lemma Short.mono_length (hp : Short R n p) (hnm : n ≤ m) : Short R m p := by
  induction m, hnm using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih =>
    simpa only [direct_refl, trans_refl] using ih.step (Edge.refl hp.target)

lemma Short.mono_radius (hp : Short R n p) (hR : 0 < R) (hrs : R ≤ S) : Short S n p := by
  induction hp with
  | refl hx => exact Short.refl (hx.mono hR hrs)
  | step _ h ih => exact ih.step (h.mono hR hrs)

lemma Short.mono (hp : Short R n p) (hR : 0 < R) (hrs : R ≤ S) (hnm : n ≤ m) : Short S m p :=
  (hp.mono_length hnm).mono_radius hR hrs

/-! Inclusion of punctured lines -/

/-! ## A relative motion criterion -/

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_System
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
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

theorem mul_symm (p : πpath x y) : s.T p * s.T p.symm = 1 := by
  rw [← s.trans, symm_trans, s.refl]

theorem symm_mul (p : πpath x y) : s.T p.symm * s.T p = 1 := by
  rw [← s.trans, trans_symm, s.refl]

theorem forward_mul_backward (x : U A) (w : ℂ) :
    s.forward x w * s.backward x w = 1 := by
  simpa [forward, backward, direct_symm] using s.mul_symm (direct x (toU A w))

theorem backward_mul_forward (x : U A) (w : ℂ) :
    s.backward x w * s.forward x w = 1 := by
  simpa [forward, backward, direct_symm] using s.symm_mul (direct x (toU A w))

theorem forward_center (x : U A) : AnalyticAt ℂ (s.forward x) (x : ℂ) :=
  analyticAt_op_iff.mpr (s.analytic x)

theorem backward_center (x : U A) : AnalyticAt ℂ (s.backward x) (x : ℂ) :=
  analyticAt_op_iff.mpr (s.analytic_rev x)

theorem forward_germ (h : segment ℝ (x : ℂ) y ⊆ U A) :
    s.forward x =ᶠ[𝓝 (y : ℂ)] (fun w => s.forward y w * s.T (direct x y)) := by
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans h)] with w hw
  rw [forward, forward, ← s.trans, hw]

theorem backward_germ (h : segment ℝ (x : ℂ) y ⊆ U A) :
    s.backward x =ᶠ[𝓝 (y : ℂ)] (fun w => s.T (direct y x) * s.backward y w) := by
  rw [segment_symm] at h
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans_left h)] with w hw
  rw [backward, backward, ← s.trans, hw]

theorem analytic_forward {w : ℂ} (h : segment ℝ (x : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.forward x) w := by
  let y : U A := ⟨w, h (right_mem_segment ..)⟩
  exact ((s.forward_center y).op_mul analyticAt_const).congr (s.forward_germ (y := y) h).symm

theorem analytic_backward {w : ℂ} (h : segment ℝ (x : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.backward x) w := by
  let y : U A := ⟨w, h (right_mem_segment ..)⟩
  exact (analyticAt_const.op_mul (s.backward_center y)).congr (s.backward_germ (y := y) h).symm

/-- A log operator-norm bound on all edges at radius `R`. -/
def Control (R b : ℝ) : Prop :=
  ∀ ⦃x y : U A⦄, Edge R x y → ‖s.T (direct x y)‖ ≤ exp b

end System

/-! ## Chains -/

variable {z : ℕ → U A} {R δ : ℝ} {t i : ℕ}

open Path.Homotopic.Quotient

theorem path_step (z : ℕ → U A) (i : ℕ) :
    path (i+1) z = (path i z).trans (direct (z i) (z (i+1))) := by
  induction i generalizing z with
  | zero => simp [path]
  | succ i ih =>
    rw [path, ih, ← trans_assoc]
    rfl

theorem Chain.edge (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i < t) :
    Edge R (z i) (z (i+1)) :=
  .of_dist (hz.inCore hi.le) (hz.inCore hi) ((hz.dist_le hi).trans hδ)

theorem Chain.short (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i ≤ t) :
    Short R i (path i z) := by
  induction i with
  | zero => exact Short.refl (hz.inCore hi)
  | succ i ih =>
    rw [path_step]
    exact (ih (Nat.le_of_succ_le hi)).step (hz.edge hδ hi)

namespace System

variable (s : System A ι)

/-- Backward-localization ingredient:
the forward frame along the chain, analytically extending `forward (z 0)`. -/
def along (z : ℕ → U A) (i : ℕ) (w : ℂ) : Matrix ι ι ℂ :=
  s.forward (z i) w * s.T (path i z)

theorem along_germ (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i < t) :
    s.along z i =ᶠ[𝓝 (z (i+1) : ℂ)] s.along z (i+1) := by
  filter_upwards [s.forward_germ (hz.edge hδ hi).segment_subset] with w hw
  rw [along, along, hw, path_step, s.trans, Matrix.mul_assoc]

theorem analytic_along {w : ℂ} (h : segment ℝ (z i : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.along z i) w :=
  (s.analytic_forward h).op_mul analyticAt_const

end System

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Localization
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A backward-localizing polynomial

Apply the kernel theorem to transports **into** a fixed point `x`.

This yields a low-degree polynomial `P` that "converts" short transports
ending at variable points `w` into approximate combinations of transports
ending at `x`. We can also invert such a converted matrix, for the
direct transport `x ⟶ w` when `w` is sufficiently close.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open scoped Pointwise

variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {x y z w : U A} {R X Y : ℝ} {t m h : ℕ}

namespace System
variable (s : System A ι)

def atoms (R : ℝ) (n : ℕ) (x y : U A) : Set (Matrix ι ι ℂ) :=
  {g | ∃ p : πpath x y, Short R n p ∧ g = s.T p}

lemma mul_atoms {i j k : ℕ} (hk : i + j ≤ k) :
    ∀ a ∈ s.atoms R j y z, ∀ b ∈ s.atoms R i x y, a * b ∈ s.atoms R k x z := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
  exact ⟨_, (hp.trans hq).mono_length hk, (s.trans ..).symm⟩

structure BackwardGauge (R X : ℝ) (t m : ℕ) (x : U A) where
  /-- The backward-localization polynomial -/
  P : ℂ → Matrix ι ι ℂ
  d : ℕ
  poly : Poly d P
  degree : (t : ℝ) * d ≤ m / X
  /-- Path length budgets -/
  L : ℕ
  J : ℕ
  length : L + J ≤ ⌈X^20⌉₊
  raw {y w : U A} {p : πpath y w} :
    Short R (t+1) p → ‖s.T p‖ ≤ exp m
  localize {y w : U A} {p : πpath y w} :
    Short R (t+1) p →
      HullApprox (s.atoms R L y x) m (4 * X * m) (P w * s.T p)
  invert {w : U A} :
    Edge R x w → dist x w ≤ 1 / overhead R →
      IsUnit (P w * s.forward x w) ∧
      HullApprox (s.atoms R J x x) m (4 * X * m) (P w * s.forward x w)⁻¹

end System
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Cover
variable {L : Line k}

variable (A : Cover L)

variable {M : Type*} [CommRing M]

variable {A} {B : Cover L}

/-- Identity cover. -/
def unit (L : Line k) : Cover L where carrier := L.R

/-- Bundle a finite étale algebra over the coordinate ring; the k- and
polynomial actions are by composition. -/
def ofRing (L : Line k) (A : Type) [CommRing A] [Algebra L.R A]
    [Module.Finite L.R A] [Algebra.Etale L.R A] : Cover L := by
  letI := Algebra.compHom A (algebraMap k L.R)
  letI := Algebra.compHom A (algebraMap k[X] L.R)
  exact {
    carrier := A
    tower := .of_algebraMap_eq fun _ => rfl
    towerPoly := .of_algebraMap_eq fun _ => rfl }

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Passage
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The jet argument

In `Passage.eval`, a matrix function `f` is applied on long jets at a point,
then the result is approximately continued along a chain to shorter jets,
and `g` is applied at the endpoint. We prove:

* Accuracy (`low`) on the low input modes (the jets of low-degree input
  polynomials). The expression approximates the intended matrix, namely
  `g` times the continuation of `f` (assumed constant as a germ).
* A hull bound (`hull`) based only on hull bounds at the two endpoints.
  It behaves well through the long-jet continuation operation. Necessary
  slack in log precision costs only order jet length.
* Polynomial change of gauge affects only low rank (`lowRank`).

This allows two passages to be compared: one suited to arithmetic application,
another with the hull property for the right atom sets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open MumfordTate.L MatrixApprox
open Real (log)

variable {ι : Type} [Fintype ι] {k p : ℝ} {t m : ℕ}

variable {S S' : Set (Matrix ι ι ℂ)}

variable {z : ℕ → ℂ}

namespace Passage
variable {T : Matrix ι ι ℂ} (a : Passage k t m p z S T)

variable [DecidableEq ι]

def eval : Matrix (Fin m × ι) (Fin (len m t) × ι) ℂ :=
  germJet m (z t) a.g *
    (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) *
    germJet (len m t) (z 0) (a.f 0)

end Passage
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Course
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two passages along a chain

Here are our two versions of the analytic continuation algorithm as
`Passage`s:

* The raw passage, using the given analytic frames.
* The localized passage, using the backward-localizing polynomial.

They may be compared by the rank lemma from `Passage`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open MatrixApprox

variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {R k X : ℝ} {t m : ℕ} {z : ℕ → U A}

/-- A chain with the quantitative closeness and geometry for continuation. -/
structure Course (R k : ℝ) (t : ℕ) (z : ℕ → U A) : Prop where
  radius : 1 ≤ R
  large : overhead (4 * R) ≤ k
  chain : Chain R (exp (-1000*k)) t z

namespace Course
variable (c : Course R k t z) {i : ℕ}
include c

lemma pos : 0 < R := one_pos.trans_le c.radius

lemma four : 4 * R ≤ overhead (4 * R) := overhead_ge (by linarith [c.radius])

lemma large' : 1 ≤ k := by linarith [c.radius, c.four, c.large]

lemma small : exp (-k) ≤ 1 / overhead (4 * R) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith [c.four, c.pos]) (by linarith [Real.add_one_le_exp k, c.large])

lemma close : exp (-k) ≤ 1 / R / 4 :=
  c.small.trans (by
    rw [div_div, mul_comm R]
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) c.pos) c.four)

lemma spacing : exp (-1000*k) ≤ 1 / R / 2 :=
  (Real.exp_le_exp.mpr (show -1000*k ≤ -k by linarith [c.large'])).trans
    (c.close.trans (by linarith [Real.exp_pos (-k), c.close]))

lemma disk_edge (hi : i ≤ t) {w : ℂ} (hw : w ∈ disk k (z i)) :
    ∃ y : U A, w = y ∧ Edge (4 * R) (z i) y ∧ dist (z i) y ≤ 1 / overhead (4 * R) := by
  have hz := c.chain.inCore hi
  have hd := mem_closedBall.mp hw
  let y : U A := ⟨w, hz.ball_subset (mem_ball.mpr (by
    linarith [Real.exp_pos (-k), c.close]))⟩
  have h : dist (z i) y ≤ exp (-k) := dist_comm y (z i) ▸ hd
  exact ⟨y, rfl, (Edge.of_close hz c.radius (h.trans c.close)).mono
    (by linarith [c.pos]) (by linarith [c.pos]), h.trans c.small⟩

variable {s : System A ι}

lemma short_along (hi : i ≤ t) {w : U A} (hw : Edge (4 * R) (z i) w) :
    ∃ p : πpath (z 0) w, Short (4 * R) (t+1) p ∧ s.along z i w = s.T p :=
  ⟨_, ((c.chain.short c.spacing hi).mono c.pos (by linarith [c.pos]) hi).step hw,
    by rw [System.along, s.forward_coe, s.trans]⟩

def raw (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ)) Set.univ (s.T (path t z)) where
  f := s.along z
  g := s.backward (z t)
  germ _ hi := s.along_germ c.chain c.spacing hi
  last := .of_forall fun w => by
    rw [System.along, ← Matrix.mul_assoc, s.backward_mul_forward, Matrix.one_mul]
  Sf := Set.univ
  Sg := Set.univ
  mul _ _ _ _ := Set.mem_univ _
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    exact ⟨s.analytic_along he.segment_subset, eqn.symm ▸
      HullApprox.of_mem (Set.mem_univ _) (Nat.cast_nonneg _) (g.raw hp)⟩
  disk_g w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge le_rfl hw
    refine ⟨s.analytic_backward he.segment_subset, ?_⟩
    rw [s.backward_coe]
    exact .of_mem (Set.mem_univ _) (Nat.cast_nonneg _)
      (g.raw (he.symm.short.mono_length (Nat.le_add_left ..)))

lemma gauge_end (g : s.BackwardGauge (4 * R) X t m (z t)) :
    s.backward (z t) =ᶠ[𝓝 (z t : ℂ)] fun w =>
      (g.P w * s.forward (z t) w)⁻¹ * g.P w := by
  filter_upwards [disk_mem (k := k) (z t)] with w hw
  obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
  have hu := (isUnit_iff_isUnit_det _).mp (g.invert he hd).1
  rw [← Matrix.one_mul (s.backward (z t) y), ← nonsing_inv_mul _ hu,
    Matrix.mul_assoc, Matrix.mul_assoc, s.forward_mul_backward, Matrix.mul_one]

def localized (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ))
      (s.atoms (4 * R) ⌈X^20⌉₊ (z 0) (z t)) (s.T (path t z)) where
  f i w := g.P w * s.along z i w
  g w := (g.P w * s.forward (z t) w)⁻¹
  germ i hi := by
    filter_upwards [s.along_germ c.chain c.spacing hi] with w hw
    rw [hw]
  last := by
    filter_upwards [c.gauge_end g] with w hw
    rw [← Matrix.mul_assoc, ← hw, System.along, ← Matrix.mul_assoc,
      s.backward_mul_forward, Matrix.one_mul]
  Sf := s.atoms (4 * R) g.L (z 0) (z t)
  Sg := s.atoms (4 * R) g.J (z t) (z t)
  mul := s.mul_atoms g.length
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    refine ⟨(g.poly.analyticAt _).op_mul (s.analytic_along he.segment_subset), ?_⟩
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    dsimp only
    rw [eqn]
    exact g.localize hp
  disk_g w hw := by
    obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
    obtain ⟨hu, ha⟩ := g.invert he hd
    exact ⟨((g.poly.analyticAt _).op_mul (s.analytic_forward he.segment_subset)).op_inv hu, ha⟩

end Course
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Display
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Display

variable {ι : U A → Type*} {S : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (D : Display ι S)

def paint {x y : U A} (p : πpath x y) : Matrix S S ℂ :=
  (D.chart y).change (D.chart x) (D.move p)

variable {H H' : Type*} {x y : U A}

/-- Taylor matrix of the selected columns. -/
def page (r : H → ι x) : Matrix S H (PowerSeries ℂ) :=
  .of fun i j => taylorSeries x fun z =>
    (D.write (toU _ z) * D.move (direct x (toU _ z))) i (r j)

/-- Taylor matrix of the selected rows. -/
def scan (r : H → ι x) : Matrix H S (PowerSeries ℂ) :=
  .of fun i j => taylorSeries x fun z =>
    (D.move (direct (toU _ z) x) * D.read (toU _ z)) (r i) j

variable [∀ x, DecidableEq (ι x)]

namespace Sound
variable {D} (h : D.Sound)
include h

lemma paint_trans {z} (p : πpath x y) (q : πpath y z) :
    D.paint (p.trans q) = D.paint q * D.paint p := by
  rw [paint, h.trans]
  exact Coord.change_mul ..

lemma paint_analytic (i j) :
    AnalyticAt ℂ (fun z => D.paint (direct x (toU _ z)) i j) (x : ℂ) :=
  analyticAt_matrix_mul _ (fun _ => D.read x)
    (h.analytic x) (fun _ _ => analyticAt_const) i j

variable [DecidableEq S]

lemma paint_refl (x : U A) : D.paint (.refl x) = 1 := by
  rw [paint, h.refl, Coord.change_one]

def iso (p : πpath x y) : GL S ℂ where
  val := D.paint p
  inv := D.paint p.symm
  val_inv := by rw [← h.paint_trans, Path.Homotopic.Quotient.symm_trans, h.paint_refl]
  inv_val := by rw [← h.paint_trans, Path.Homotopic.Quotient.trans_symm, h.paint_refl]

def system : System A S where
  T := D.paint
  refl := h.paint_refl
  trans := h.paint_trans
  analytic _ := h.paint_analytic
  analytic_rev x i j := by
    simp_rw [← direct_symm x]
    exact analyticAt_GL_inv (fun z => h.iso (direct x (toU _ z))) h.paint_analytic i j

end Sound
end Display

/-! ## Wreath product displays -/

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Tracing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {p : πpath x y} {z : ℕ → U A}

lemma Traces.source (h : Traces p t z) : z 0 = x :=
  h.choose

lemma Traces.target (h : Traces p t z) : z t = y :=
  h.choose_spec.choose

/-! ## Sampling a path -/

/-! ## Perturbation -/

/-! ## Simultaneous tracing -/

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_IsChange
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar extension along an explicit ring hom

We give a convenient version of the universal property, as bijectivity
on solutions, with the base map as explicit data instead of an instance.
This makes composing, working with several maps at once (e.g. several
embeddings of number fields), and applying this universal property
particularly easy. We relate to the usual tensor product.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct Module

variable {R S T K A B C : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing K]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra S B] [Algebra T C]

namespace IsChange

variable {σ : R →+* S} {f : A →+* B} (h : IsChange σ f)

section Tensor
variable [Algebra R S]

variable (h : IsChange (algebraMap R S) f)

theorem of_tensorEquiv (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = f a) :
    IsChange (algebraMap R S) f := by
  have : f = e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom :=
    DFunLike.ext _ _ fun a => (he a).symm
  rw [this]
  exact (ofEquiv e).comp (tensor R S A)

end Tensor

section Basis
variable {ι : Type*}

theorem basis_repr (b : Basis ι R A) (a : A) (i : ι) :
    (h.basis b).repr (f a) i = σ (b.repr a i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_repr, LinearEquiv.trans_apply]
  have : h'.tensorEquiv.toLinearEquiv.symm (f a) = 1 ⊗ₜ[R] a := by
    apply h'.tensorEquiv.toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((tensor R S A).compare_apply h' _).symm
  rw [this, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

theorem of_basis (b : Basis ι R A) (c : Basis ι S B)
    (comm : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r)) (hc : ∀ i, f (b i) = c i) :
    IsChange σ f := by
  let := σ.toAlgebra
  let u : S ⊗[R] A →ₐ[S] B :=
    { (tensor R S A).lift (algebraMap S B) f comm with
      commutes' := (tensor R S A).lift_algebraMap _ _ _ }
  have hu (a : A) : u (1 ⊗ₜ[R] a) = f a := (tensor R S A).lift_apply _ _ comm a
  have e : u.toLinearMap = ((b.baseChange S).equiv c (Equiv.refl _)).toLinearMap := by
    refine (b.baseChange S).ext fun i => ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Basis.baseChange_apply]
    exact (hu _).trans (hc _)
  have bij : Function.Bijective u := by
    change Function.Bijective u.toLinearMap
    rw [e]
    exact ((b.baseChange S).equiv c (Equiv.refl _)).bijective
  exact of_tensorEquiv (AlgEquiv.ofBijective u bij) hu

end Basis

include h in
theorem injective [Module.Free R A] (hi : Function.Injective σ) :
    Function.Injective f := by
  let b := Module.Free.chooseBasis R A
  intro x y e
  apply b.repr.injective
  ext i
  apply hi
  rw [← h.basis_repr, ← h.basis_repr, e]

end IsChange

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_BaseChange
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Base change on covers

`A.map σ` is an explicit change of base. `Cover.Change σ A B` allows more
flexibility: specify a cartesian square between any covers of lines related
by the given homomorphism of ground fields. This keeps maps and compositions
available without having to transport along equalities of lines.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Polynomial Module TensorProduct

variable {k K E : Type} [Field k] [Field K] [Field E]
  {S : Type} [CommRing S]

variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}

namespace Cover

variable {A : Cover L} {B : Cover M} {C : Cover N}

namespace Change

instance instRingHomClassCarrier : RingHomClass (Change σ A B) A B where
  map_zero e := map_zero e.toRingHom
  map_add e := map_add e.toRingHom
  map_one e := map_one e.toRingHom
  map_mul e := map_mul e.toRingHom

variable (e : Change σ A B)

theorem smul (r : k) (a : A) : e (r • a) = σ r • e a := e.isChange.smul r a

theorem basis_repr {ι : Type*} (b : Basis ι L.R A) (a : A) (i : ι) :
    (e.basis b).repr (e a) i = e.line.hom (b.repr a i) :=
  e.isChangeR.basis_repr b a i

end Change
end Cover
end OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Polynomial TensorProduct

variable {k K : Type} [Field k] [Field K]
  {L : Line k} {M : Line K} {σ : k →+* K} (A : Cover L)

/-! ## Tensor construction -/

/-! Given a k-algebra base change in the unstructured sense
(provided as `hf` below), make it a cover of the base-changed line. -/

section Tensor

variable (K) [Algebra k K]

def tensor : Cover (L.map (algebraMap k K)) :=
  A.ofChange (L.change (algebraMap k K)) (IsChange.tensor k K A)

end Tensor

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Splitting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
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

namespace IsChange

variable {f : A →+* B} (h : IsChange σ f)

theorem leftMulMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R A) (a : A) :
    Algebra.leftMulMatrix (h.basis b) (f a) = (Algebra.leftMulMatrix b a).map σ := by
  ext i j
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, h.basis_apply, ← map_mul,
    h.basis_repr, Algebra.leftMulMatrix_eq_repr_mul]

include h
variable [Module.Free R A] [Module.Finite R A]

theorem trace (a : A) : σ (Algebra.trace R A a) = Algebra.trace S B (f a) := by
  classical
  let b := Free.chooseBasis R A
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace (h.basis b),
    h.leftMulMatrix]
  simp [Matrix.trace]

theorem charpoly [Module.Free S B] [Module.Finite S B] (a : A) :
    (Algebra.lmul R A a).charpoly.map σ = (Algebra.lmul S B (f a)).charpoly := by
  classical
  let b := Free.chooseBasis R A
  rw [← LinearMap.charpoly_toMatrix _ b,
    ← LinearMap.charpoly_toMatrix _ (h.basis b),
    ← Algebra.leftMulMatrix_apply, ← Algebra.leftMulMatrix_apply,
    h.leftMulMatrix, Matrix.charpoly_map]

end IsChange

namespace Sol

variable {I J : Type}

namespace IsSplitting

variable {x : I → Sol σ A} (h : IsSplitting x)

theorem of_basis (b : Basis J R A) (c : Basis J S (I → S))
    (hc : ∀ j i, c j i = x i (b j)) : IsSplitting x :=
  IsChange.of_basis b c (by intro; ext; exact Sol.commutes ..) (fun j => funext fun i => (hc j i).symm)

include h in
theorem reindex (e : J ≃ I) : IsSplitting (fun j => x (e j)) := by
  have he := IsChange.ofEquiv (AlgEquiv.piCongrLeft' S (fun _ : I => S) e.symm)
  exact he.comp h.isChange

variable [Fintype I]

theorem leftMulMatrix_pi [DecidableEq I] (a : I → S) :
    Algebra.leftMulMatrix (Pi.basisFun S I) a = Matrix.diagonal a := by
  ext
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp [Pi.single_apply, Matrix.diagonal_apply]

theorem iff_isUnit_det [DecidableEq I] (b : Basis I R A) :
    IsSplitting x ↔ IsUnit (Matrix.of fun i j => x i (b j)).det := by
  let v : I → I → S := fun j i => x i (b j)
  let c := Pi.basisFun S I
  have hv : Matrix.of (fun i j => x i (b j)) = c.toMatrix v := by
    ext; simp [c, Basis.toMatrix_apply, v]
  rw [hv]
  change IsSplitting x ↔ IsUnit (c.det v)
  constructor
  · intro h'
    have : v = h'.basis b := by ext; simp [v]
    rw [this]
    exact c.isUnit_det _
  · intro h'
    obtain ⟨hl, hs⟩ := c.is_basis_iff_det.mpr h'
    exact of_basis b (.mk hl hs.ge) (by simp [v])

variable [Module.Free R A] [Module.Finite R A]
include h

theorem trace (a : A) : σ (Algebra.trace R A a) = ∑ i, x i a := by
  classical
  rw [h.isChange.trace, Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.trace_diagonal]
  rfl

theorem charpoly (a : A) :
    (Algebra.lmul R A a).charpoly.map σ = ∏ i, (X - C (x i a)) := by
  classical
  rw [h.isChange.charpoly,
    ← LinearMap.charpoly_toMatrix _ (Pi.basisFun S I),
    ← Algebra.leftMulMatrix_apply, leftMulMatrix_pi, Matrix.charpoly_diagonal]
  rfl

end IsSplitting

section Field
variable [Module.Free R A] [Module.Finite R A]

namespace IsSplitting

variable {x : I → Sol τ A} [Fintype I]

theorem of_injective (hi : Function.Injective x) (hc : Fintype.card I = finrank R A) :
    IsSplitting x := by
  classical
  have : Nontrivial R := τ.domain_nontrivial
  let b := (Module.finBasis R A).reindex (Fintype.equivFinOfCardEq hc).symm
  rw [iff_isUnit_det b, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact (linearIndependent b).comp x hi

end IsSplitting

open TensorProduct

variable [Algebra.Etale R A] [IsAlgClosed K]

theorem isSplitting (τ : R →+* K) : IsSplitting (fun x : Sol τ A => x) := by
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact .of_injective (fun _ _ h => h) (card τ)

theorem exists_isSplitting [Fintype I] (b : Basis I R A) (τ : R →+* K) :
    ∃ x : I → Sol τ A, IsSplitting x := by
  have : Nontrivial R := τ.domain_nontrivial
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact ⟨_, (isSplitting τ).reindex (Fintype.equivOfCardEq
    (by rw [card τ, finrank_eq_card_basis b]))⟩

end Field
end Sol

open scoped Matrix
variable {I J : Type}

theorem Sol.IsSplitting.discr [Fintype I] [DecidableEq I]
    [Module.Free R A] [Module.Finite R A]
    {x : I → Sol σ A} (h : Sol.IsSplitting x) (v : I → A) :
    σ (Algebra.discr R v) = (Matrix.of fun i j => x i (v j)).det ^ 2 := by
  rw [Algebra.discr_def, RingHom.map_det, sq]
  let M := Matrix.of fun i j => x i (v j)
  have : σ.mapMatrix (Algebra.traceMatrix R v) = Mᵀ * M := by
    ext i j
    change σ (Algebra.traceMatrix R v i j) = _
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h.trace, Matrix.mul_apply, M]
  rw [this, Matrix.det_mul, Matrix.det_transpose]

namespace EtaleTrace

theorem isUnit_of_map_ne_zero (r : R)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (τ : R →+* K), τ r ≠ 0) :
    IsUnit r := by
  by_contra hn
  obtain ⟨m,hm,le⟩ :=
    Ideal.exists_le_maximal (Ideal.span {r}) (mt Ideal.span_singleton_eq_top.mp hn)
  let := Ideal.Quotient.field m
  let K := AlgebraicClosure (R ⧸ m)
  apply h K ((algebraMap (R ⧸ m) K).comp (Ideal.Quotient.mk m))
  have : Ideal.Quotient.mk m r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span rfl))
  simp [this]

theorem isUnit_discr [Algebra.Etale R A] [Fintype I] [DecidableEq I] (b : Basis I R A) :
    IsUnit (Algebra.discr R b) := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  refine isUnit_of_map_ne_zero _ fun K _ _ τ => ?_
  obtain ⟨x,h⟩ := Sol.exists_isSplitting b τ
  rw [h.discr]
  exact ((Sol.IsSplitting.iff_isUnit_det b).mp h).pow 2 |>.ne_zero

theorem dual_iff [DecidableEq I] (b c : Basis I R A) :
    Dual b c ↔ ∀ i j, Algebra.trace R A (b i * c j) = if i = j then 1 else 0 := by
  constructor
  · intro h i j; rw [h (b i) j, Basis.repr_self, Finsupp.single_apply]
  · intro h a i
    have H : Algebra.traceForm R A (c i) = b.coord i := by
      refine b.ext fun j => ?_
      rw [Algebra.traceForm_apply, mul_comm, h]
      simp [Finsupp.single_apply]
    rw [mul_comm, ← Algebra.traceForm_apply, H]
    rfl

theorem exists_dual_of_discr [Fintype I] [DecidableEq I]
    (b : Basis I R A) (h : IsUnit (Algebra.discr R b)) :
    ∃ c : Basis I R A, Dual b c := by
  have hM : IsUnit (LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R A)).det := by
    have eq : LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R A) =
        Algebra.traceMatrix R b := by
      ext i j
      rw [LinearMap.toMatrix_apply, Algebra.traceMatrix_apply]
      simp [Algebra.traceForm_apply, mul_comm]
    rw [eq, ← Algebra.discr_def]
    exact h
  let e := LinearEquiv.ofIsUnitDet hM
  refine ⟨b.dualBasis.map e.symm, fun a i => ?_⟩
  rw [mul_comm, ← Algebra.traceForm_apply, Basis.map_apply]
  change e _ a = _
  rw [LinearEquiv.apply_symm_apply]
  simp

theorem exists_dual [Finite I] [Algebra.Etale R A] (b : Basis I R A) :
    ∃ c : Basis I R A, Dual b c := by
  classical
  let := Fintype.ofFinite I
  exact exists_dual_of_discr b (isUnit_discr b)

def dual [Finite I] [Algebra.Etale R A] (b : Basis I R A) : Basis I R A :=
  (exists_dual b).choose

theorem dual_spec [Finite I] [Algebra.Etale R A] (b : Basis I R A) :
    Dual b (dual b) :=
  (exists_dual b).choose_spec

namespace Dual

variable {b c : Basis I R A} (d : Dual b c)
include d

theorem change {f : A →+* B} (h : IsChange σ f) [Finite I] :
    Dual (h.basis b) (h.basis c) := by
  classical
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  rw [dual_iff] at *
  intro i j
  rw [h.basis_apply, h.basis_apply, ← map_mul, ← h.trace, d]
  split <;> simp

open KaehlerDifferential

end Dual

end EtaleTrace

namespace Sol.IsSplitting

variable [Fintype I] {x : I → Sol σ A} (h : Sol.IsSplitting x)
  {b c : Basis J R A} (d : EtaleTrace.Dual b c)

include h d

theorem repr (v : I → S) (j : J) [Finite J] :
    (h.basis b).repr v j = ∑ i, v i * x i (c j) := by
  classical
  rw [basis,
    ← (d.change h.isChange).trace, Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.trace_diagonal]
  simp [Pi.mul_apply, evalMap_apply]

theorem coord [DecidableEq J] [Finite J] (j j' : J) :
    ∑ i, x i (b j) * x i (c j') = if j = j' then 1 else 0 := by
  simp only [← h.basis_apply b]
  rw [← h.repr d, Basis.repr_self, Finsupp.single_apply]

end Sol.IsSplitting

end OAI.NumberTheory.Transcendence

/-! ## Specialization to covers -/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Module Polynomial

variable {k K : Type} [Field k] [Field K] {L : Line k} (A : Cover L)
  {S : Type} [CommRing S] {ι : k →+* S} {z : S}
  {I J : Type}

def traceDual (b : Basis J L.R A) : Basis J L.R A :=
  letI := Module.Finite.finite_basis b
  EtaleTrace.dual b

theorem dual (b : Basis J L.R A) : EtaleTrace.Dual b (A.traceDual b) :=
  letI := Module.Finite.finite_basis b
  EtaleTrace.dual_spec b

theorem fiber_algebraMap (p : A.Fiber ι z) (hz : IsUnit (L.d.eval₂ ι z)) (r : L.R) :
    p.val (algebraMap L.R A r) = L.eval ι z hz r :=
  (A.fiberEquiv _ hz p).commutes _

variable {A}

namespace IsSplitting

variable {x : I → A.Fiber ι z} (h : A.IsSplitting x)

include h

variable [Fintype I]

theorem charpoly (a : A) :
    (A.charpoly a).map (L.eval ι z h.good).toRingHom = ∏ i, (X - C ((x i).val a)) :=
  h.sol.charpoly a

theorem coord [DecidableEq J] (b : Basis J L.R A) (j j' : J) :
    ∑ i, (x i).val (b j) * (x i).val (A.traceDual b j') =
      if j = j' then 1 else 0 :=
  letI := Module.Finite.finite_basis b
  h.sol.coord (A.dual b) _ _

end IsSplitting

section Field
variable (A) (τ : k →+* K) (z : K)

variable {A τ z}

theorem IsSplitting.of_injective [Fintype I] {x : I → A.Fiber τ z}
    (hz : L.d.eval₂ τ z ≠ 0)
    (hi : Function.Injective x) (hc : Fintype.card I = A.deg) :
    A.IsSplitting x :=
  ⟨hz.isUnit, .of_injective ((A.fiberEquiv z hz.isUnit).injective.comp hi) hc⟩

theorem isSplitting_of_card (hz : L.d.eval₂ τ z ≠ 0)
    (hc : Fintype.card (A.Fiber τ z) = A.deg) :
    A.IsSplitting (fun p : A.Fiber τ z => p) :=
  .of_injective hz (fun _ _ h => h) hc

variable (A) [IsAlgClosed K]

theorem isSplitting (hz : L.d.eval₂ τ z ≠ 0) : A.IsSplitting (fun p : A.Fiber τ z => p) :=
  isSplitting_of_card hz (A.card_fiber hz)

end Field

variable (A)

theorem aeval_charpoly (a : A) : aeval a (A.charpoly a) = 0 := by
  have h : Algebra.lmul L.R A (aeval a (A.charpoly a)) = 0 := by
    rw [← aeval_algHom_apply]
    exact LinearMap.aeval_self_charpoly _
  simpa using DFunLike.congr_fun h 1

theorem eval₂_charpoly (p : A.Pt ι) (a : A) :
    (A.charpoly a).eval₂ (A.res p).toRingHom (p a) = 0 := by
  have := congrArg p.toRingHom (A.aeval_charpoly a)
  rw [aeval_def, hom_eval₂, map_zero] at this
  exact this

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_RET
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.U_locPathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.U_pathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- Algebraicity of clopens, also with descent to an algebraically
closed field. -/
class Clopen : Prop where
  exists_idempotent {k : Type} [Field k] [IsAlgClosed k] {L : Line k}
    (A : Cover L) (ι : k →+* ℂ) (S : Set (A.Pt ι)) (h : IsClopen S) :
    ∃ a : A, IsIdempotentElem a ∧ ∀ p : A.Pt ι, p a = 1 ↔ p ∈ S

class RET : Prop where
  /-- Full faithfulness. -/
  full {k : Type} [Field k] [IsAlgClosed k] {L : Line k} {A B : Cover L}
    {ι : k →+* ℂ}
    (g : B.Pt ι → A.Pt ι) (hc : Continuous g) (hg : ∀ p, A.z (g p) = B.z p) :
    ∃! f : A →ₐ[L.R] B, pull f = g
  /-- Essential surjectivity, after *some* finite extension. -/
  ess_surj_finite {k : Type} [Field k] [Algebra k ℂ]
    (L : Line k) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles (algebraMap k ℂ))) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ K : IntermediateField k ℂ, FiniteDimensional k K ∧
    ∃ A : Cover (L.map (algebraMap k K)), ∃ e : X ≃ₜ A.Pt (algebraMap K ℂ),
      ∀ x, A.z (e x) = p x

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Analytic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Cover
variable {L : Line k} (A : Cover L) (ι : k →+* ℂ)

variable {ι}

lemma analyticAt_eval {s : ℂ → A.Pt ι} {x : ℂ} (hs : ContinuousAt s x)
    (hz : AnalyticAt ℂ (A.z ∘ s) x) (a : A) :
    AnalyticAt ℂ (fun w => s w a) x :=
  ((Sol.regAt_apply _ a).comp ((A.regAt_z_iff hs).mp (holAt_iff.mpr hz))).analyticAt

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_FrameDefs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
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

theorem mul_mem_Bdd {m n : ℤ} {a b : L.R} (ha : a ∈ L.Bdd m) (hb : b ∈ L.Bdd n) :
    a * b ∈ L.Bdd (m+n) := by
  obtain ⟨p, hp, rfl⟩ := L.mem_Bdd.mp ha
  obtain ⟨q, hq, rfl⟩ := L.mem_Bdd.mp hb
  rw [← map_mul, L.algebraMap_mem_Bdd]
  intro h
  specialize hp (left_ne_zero_of_mul h)
  specialize hq (right_ne_zero_of_mul h)
  have := natDegree_mul_le (p := p) (q := q)
  omega

theorem mem_Bdd_poly {n : ℤ} {a : L.R} :
    a ∈ L.Bdd n ↔ algebraMap k[X] L.R (L.poly a) = a ∧ L.poly a ∈ degreeLT k (n+1).toNat := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [show L.emb.toLinearMap p = algebraMap k[X] L.R p from rfl, L.poly_algebraMap]
    exact ⟨rfl,hp⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨_,h₂,h₁⟩

theorem algebraMap_poly {n : ℤ} {a : L.R} (h : a ∈ L.Bdd n) :
    algebraMap k[X] L.R (L.poly a) = a := (L.mem_Bdd_poly.mp h).1

end Line

namespace Cover

variable {L : Line k} (A : Cover L)

open HahnSeries
open scoped LaurentSeries

theorem W_mono : Monotone A.W := fun _ _ h _ ha =>
  ⟨ha.1, fun K _ ι e p hp => le_trans (WithTop.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))) (ha.2 K ι e p hp)⟩

variable {A} {m n : ℤ} {a b : A}

theorem mul_mem_W (ha : a ∈ A.W m) (hb : b ∈ A.W n) : a*b ∈ A.W (m+n) :=
  ⟨A.reg.mul_mem ha.1 hb.1, fun K _ ι e p hp => by
    rw [map_mul, orderTop_mul, neg_add, add_mul, WithTop.coe_add]
    exact add_le_add (ha.2 K ι e p hp) (hb.2 K ι e p hp)⟩

variable (A)

theorem one_mem_W : (1 : A) ∈ A.W 0 :=
  ⟨A.reg.one_mem, by intros; simp⟩

theorem t_mem_W : A.t ∈ A.W 1 :=
  ⟨by rw [t_eq]; exact A.reg.algebraMap_mem _, fun K _ ι e p hp => by
    rw [← z, hp, orderTop_single one_ne_zero]
    simp⟩

theorem t_pow_mem_W (i : ℕ) : A.t^i ∈ A.W i := by
  induction i with
  | zero => simpa using A.one_mem_W
  | succ i ih => simpa [pow_succ] using mul_mem_W ih A.t_mem_W

theorem polynomial_mem_W {f : k[X]} (h : f ≠ 0 → (f.natDegree : ℤ) ≤ n) :
    algebraMap k[X] A f ∈ A.W n := by
  by_cases hf : f = 0
  · simp [hf]
  specialize h hf
  rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine (A.W n).sum_mem fun i hi => ?_
  rw [map_mul, map_pow, ← A.t_eq, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
  exact (A.W n).smul_mem _ (A.W_mono
    (show (i : ℤ) ≤ n by rw [Finset.mem_range] at hi; omega) (A.t_pow_mem_W i))

theorem algebraMap_mem_W {r : L.R} (hr : r ∈ L.Bdd n) :
    algebraMap L.R A r ∈ A.W n := by
  obtain ⟨f,h,rfl⟩ := L.mem_Bdd.mp hr
  rw [← IsScalarTower.algebraMap_apply]
  exact A.polynomial_mem_W h

variable {A}

theorem smul_mem_W {r : L.R} (hr : r ∈ L.Bdd m) (ha : a ∈ A.W n) :
    r • a ∈ A.W (m+n) := by
  rw [Algebra.smul_def]
  exact mul_mem_W (A.algebraMap_mem_W hr) ha

theorem map_mem_reg {B : Cover L} (f : A →ₐ[L.R] B) (ha : a ∈ A.reg) :
    f a ∈ B.reg := IsIntegral.map f ha

theorem map_mem_W {B : Cover L} (f : A →ₐ[L.R] B) (ha : a ∈ A.W n) :
    f a ∈ B.W n :=
  ⟨map_mem_reg f ha.1, fun K _ ι e p hp =>
    ha.2 K ι e (pull f p) (by simpa only [z_pull])⟩

variable (A)

namespace Frame

variable {A} {ι : Type} (F : A.Frame ι)

theorem mem_W (i : ι) : F i ∈ A.W (F.wt i) := by
  refine F.mem_W_iff.mpr fun j => ?_
  by_cases hij : i = j
  · simp [hij, L.mem_Bdd]
    exact ⟨1, by simp⟩
  · simp [hij]

/-- Polynomial coordinates (use only on regular elements). -/
def coordPoly (i : ι) : A →ₗ[k] k[X] :=
  L.poly ∘ₗ (F.coord i).restrictScalars k

theorem algebraMap_coordPoly (ha : a ∈ A.reg) (i : ι) :
    algebraMap k[X] L.R (F.coordPoly i a) = F.repr a i := by
  obtain ⟨p,h⟩ := F.mem_reg_iff.mp ha i
  change algebraMap k[X] L.R (L.poly (F.repr a i)) = _
  rw [← h, L.poly_algebraMap]

theorem coordPoly_mem (ha : a ∈ A.W n) (i : ι) :
    F.coordPoly i a ∈ degreeLT k (n - F.wt i + 1).toNat :=
  (L.mem_Bdd_poly.mp (F.mem_W_iff.mp ha i)).2

theorem sum_coordPoly [Fintype ι] (ha : a ∈ A.reg) :
    ∑ i, F.coordPoly i a • F i = a := by
  simp_rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, F.algebraMap_coordPoly ha]
  exact F.toBasis.sum_repr _

theorem coordPoly_smul_self [DecidableEq ι] (p : k[X]) (i j : ι) :
    F.coordPoly i (p • F j) = if j = i then p else 0 := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  change L.poly (F.repr _ i) = _
  simp only [map_smul, repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split <;> simp

namespace BuildBasis
section
open scoped Classical
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [Finite ι] (b : ι → M) (c : M →ₗ[R] (ι → R))
  (hc : Function.Injective c) (h : ∀ i, c (b i) = Pi.single i 1)

include hc h

def basis : Basis ι R M :=
  Basis.ofEquivFun <| .ofBijective c ⟨hc, by
    let := Fintype.ofFinite ι
    intro v
    refine ⟨∑ i, v i • b i, ?_⟩
    simp only [map_sum, map_smul, h]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]⟩

end
end BuildBasis

include F in theorem finiteIndex : Finite ι := Module.Finite.finite_basis F.toBasis

theorem coordPoly_injective {a b : A} (ha : a ∈ A.reg) (hb : b ∈ A.reg)
    (h : ∀ i, F.coordPoly i a = F.coordPoly i b) : a = b := by
  let := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [← F.sum_coordPoly ha, ← F.sum_coordPoly hb]
  simp_rw [h]

variable (n)

abbrev WIdx := Σ i : ι, Fin (n - F.wt i + 1).toNat

def WVec (s : F.WIdx n) : A.W n :=
  ⟨A.t ^ (s.2 : ℕ) * F s.1, by
    have h := s.2.isLt
    exact A.W_mono (show (s.2.val : ℤ) + F.wt s.1 ≤ n by omega)
      (mul_mem_W (A.t_pow_mem_W _) (F.mem_W _))⟩

def WCoord : A.W n →ₗ[k] (F.WIdx n → k) :=
  LinearMap.pi fun s =>
    (Polynomial.lcoeff k s.2 ∘ₗ F.coordPoly s.1) ∘ₗ (A.W n).subtype

theorem WCoord_injective : Function.Injective (F.WCoord n) := by
  intro a b h
  refine Subtype.ext (F.coordPoly_injective a.property.1 b.property.1 fun i => ?_)
  ext j
  by_cases hj : j < (n - F.wt i + 1).toNat
  · exact congrFun h ⟨i,j,hj⟩
  have hzero (a : A.W n) : (F.coordPoly i a).coeff j = 0 :=
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp (F.coordPoly_mem a.2 i))
      (Nat.cast_le.mpr (not_lt.mp hj)))
  rw [hzero, hzero]

open scoped Classical in
theorem WCoord_WVec (s : F.WIdx n) :
    F.WCoord n (F.WVec n s) = Pi.single s 1 := by
  rcases s with ⟨i,j⟩
  funext ⟨i',j'⟩
  change (F.coordPoly i' (A.t ^ (j : ℕ) * F i)).coeff j' = _
  rw [A.t_eq, ← map_pow, ← Algebra.smul_def, F.coordPoly_smul_self]
  by_cases h : i = i'
  · subst i'
    simp [coeff_X_pow, Pi.single_apply, Fin.ext_iff]
  · simp [h, Ne.symm h]

def WBasis : Basis (F.WIdx n) k (A.W n) :=
  letI := F.finiteIndex
  BuildBasis.basis (F.WVec n) _ (F.WCoord_injective n) fun s => by
    rw [F.WCoord_WVec]
    funext i
    simp only [Pi.single_apply]
    congr

include F in theorem finite_W : Module.Finite k (A.W n) :=
  letI := F.finiteIndex
  Module.Finite.of_basis (F.WBasis n)

end Frame
end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_Laurent_Puiseux
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers_1 _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Puiseux theorem in characteristic zero

We expand a DVR with section of its residue field into power series, correct
the parameter so a given element expands to a pure power, and apply this at
a prime above the parameter in a finite extension of the Laurent series field.
-/

section
noncomputable section

namespace LaurentSeries
attribute [scoped instance low] HahnSeries.powerSeriesAlgebra
end LaurentSeries

namespace OAI.NumberTheory.Transcendence.MumfordTate.Puiseux
open PowerSeries Function
open scoped LaurentSeries

/-- Expansion at a regular parameter, with chosen residue section. -/
theorem exists_expansion {k R : Type*} [CommRing k] [CommRing R] (i : k →+* R)
    (r : R →+* k) (hri : ∀ a, r (i a) = a)
    {t : R} (ht : IsLeftRegular t) (hr : ∀ x, r x = 0 ↔ t ∣ x) :
    ∃ f : R →+* k⟦X⟧, (∀ a, f (i a) = C a) ∧ (∀ x, constantCoeff (f x) = r x) ∧ f t = X := by
  have h (x : R) : ∃ y, x = i (r x) + t * y := by
    obtain ⟨y, hy⟩ := (hr (x - i (r x))).mp (by rw [map_sub, hri, sub_self])
    exact ⟨y, by rw [← hy, add_sub_cancel]⟩
  have decomp (x : R) : ∃ a y, x = i a + t * y := ⟨r x, h x⟩
  choose D hD using h
  let f (x : R) := mk fun n => r (D^[n] x)
  have cc (x : R) : constantCoeff (f x) = r x :=
    by rw [← coeff_zero_eq_constantCoeff, coeff_mk, iterate_zero_apply]
  have step (a : k) (x : R) : f (i a + t * x) = C a + X * f x := by
    have rt : r (i a + t * x) = a :=
      by rw [map_add, hri, (hr _).mpr (dvd_mul_right t x), add_zero]
    have d : x = D (i a + t * x) := by
      have := hD (i a + t * x)
      rw [rt] at this
      exact ht (add_left_cancel this)
    ext (_ | n)
    · simp [coeff_zero_eq_constantCoeff, cc, rt]
    · rw [coeff_mk, iterate_succ_apply, ← d, map_add, coeff_succ_X_mul, coeff_mk, coeff_C,
          ite_eq_right (Nat.succ_ne_zero n), zero_add]
  have add (x y : R) : f (x+y) = f x + f y := by
    ext n; rw [map_add]
    induction n generalizing x y with
    | zero => rw [coeff_zero_eq_constantCoeff, cc, cc, cc, map_add]
    | succ n ih =>
      obtain ⟨a, x, rfl⟩ := decomp x
      obtain ⟨b, y, rfl⟩ := decomp y
      rw [add_add_add_comm, ← map_add, ← mul_add, step, step, step]
      simpa only [map_add, coeff_succ_X_mul, coeff_C, ite_eq_right (Nat.succ_ne_zero n), zero_add]
        using ih x y
  have zero : f 0 = 0 := by simpa using add 0 0
  have const (a : k) : f (i a) = C a := by simpa [zero] using step a 0
  have one : f 1 = 1 := by simpa using const 1
  have mul (x y : R) : f (x*y) = f x * f y := by
    ext n
    induction n generalizing x y with
    | zero => rw [coeff_zero_eq_constantCoeff, map_mul, cc, cc, cc, map_mul]
    | succ n ih =>
      obtain ⟨a, x, rfl⟩ := decomp x
      obtain ⟨b, y, rfl⟩ := decomp y
      rw [step, step, mulAux, mulAux (C a), ← map_mul, step, map_mul]
      rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, add, map_add, map_add,
          ih, ih, const, step]
  refine ⟨{ toFun := f, map_zero' := zero, map_one' := one, map_add' := add,
            map_mul' := mul }, const, cc, ?_⟩
  change f t = X
  simpa [one] using step 0 1

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

open IsDiscreteValuationRing IsLocalRing in
/-- A DVR with residue section, into power series, prescribing a
pure-power expansion for a nonzero element of the maximal ideal. -/
theorem exists_expansion_dvr {D : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    (i : K →+* D) (r : D →+* K) (hri : ∀ a, r (i a) = a)
    {x : D} (hx0 : x ≠ 0) (hx : r x = 0) :
    ∃ (e : ℕ+) (g : D →+* K⟦X⟧), Injective g ∧ (∀ a, g (i a) = C a) ∧ g x = X ^ (e : ℕ) := by
  have hk := ker_eq_maximalIdeal r (fun a => ⟨_, hri a⟩)
  obtain ⟨t, ht⟩ := exists_irreducible D
  obtain ⟨f, hf, -, hft⟩ := exists_expansion i r hri (t := t)
    (mul_right_injective₀ ht.ne_zero)
    (fun _ => by rw [← RingHom.mem_ker, hk, ht.maximalIdeal_eq, Ideal.mem_span_singleton])
  obtain ⟨e, u, he⟩ := eq_unit_mul_pow_irreducible hx0 ht
  have he0 : 0 < e := Nat.pos_of_ne_zero (by
    rintro rfl; rw [he, pow_zero, mul_one] at hx
    exact (u.isUnit.map r).ne_zero hx)
  obtain ⟨v, hv, hve⟩ := exists_root_unit (u.isUnit.map f) he0
  -- second parameter change: the expansion in v * X
  obtain ⟨g, hg, -, hgX⟩ := exists_expansion C constantCoeff constantCoeff_C (t := v * X)
    (mul_right_injective₀ (mul_ne_zero hv.ne_zero X_ne_zero))
    (fun _ => by rw [← Ideal.mem_span_singleton, Ideal.span_singleton_mul_left_unit hv,
      Ideal.mem_span_singleton, X_dvd_iff])
  have h : g.comp f x = X ^ e := by
    rw [he, RingHom.comp_apply, map_mul f, map_pow, hft, ← hve, ← mul_pow, map_pow, hgX]
  refine ⟨⟨e, he0⟩, g.comp f, ?_, fun a => by rw [RingHom.comp_apply, hf, hg], h⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hn
  have hkm := eq_maximalIdeal (Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) hn)
  rw [← RingHom.mem_ker, hk, ← hkm, RingHom.mem_ker, h] at hx
  exact pow_ne_zero e X_ne_zero hx

/-- Expand a Dedekind extension at a prime over X. -/
theorem exists_expansion_integral (B : Type*) [CommRing B] [IsDedekindDomain B]
    [Algebra K⟦X⟧ B] [Algebra.IsIntegral K⟦X⟧ B] (hi : Injective (algebraMap K⟦X⟧ B)) :
    ∃ (e : ℕ+) (f : B →+* K⟦X⟧), Injective f ∧
      ∀ x, f (algebraMap K⟦X⟧ B x) = expand e e.pos.ne' x := by
  let i := algebraMap K⟦X⟧ B
  obtain ⟨r, hr⟩ := extends_point B hi constantCoeff
  let P := RingHom.ker r
  have : P.IsPrime := RingHom.ker_isPrime _
  have hx0 : i X ≠ 0 := (map_ne_zero_iff i hi).mpr X_ne_zero
  have hx : r (i X) = 0 := (hr X).trans constantCoeff_X
  have hp : P ≠ ⊥ := by
    intro h
    have : i X ∈ P := hx
    rw [h] at this; exact hx0 this
  let D := Localization.AtPrime P
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hp D
  let j := algebraMap B D
  have hj : Injective j := IsLocalization.injective D P.primeCompl_le_nonZeroDivisors
  let s : D →+* K := IsLocalization.lift (g := r)
    (fun y : P.primeCompl => isUnit_iff_ne_zero.mpr y.2)
  have hs (y) : s (j y) = r y := IsLocalization.lift_eq _ _
  obtain ⟨e, g, hg, hC, hX⟩ := exists_expansion_dvr (j.comp (i.comp C)) s
    (fun a => (hs _).trans ((hr _).trans (constantCoeff_C a)))
    ((map_ne_zero_iff j hj).mpr hx0) ((hs _).trans hx)
  refine ⟨e, g.comp j, hg.comp hj, series_ext ((g.comp j).comp i)
    (expand e e.pos.ne').toRingHom (fun a => (hC a).trans (expand_C ..).symm)
    (hX.trans (expand_X ..).symm) ?_⟩
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, expand_X]
  exact dvd_pow_self _ e.pos.ne'

/-- A finite extension of the Laurent series field embeds after a root extraction. -/
theorem exists_expand_lift (K L : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [Algebra K⸨X⸩ L] [FiniteDimensional K⸨X⸩ L] :
    ∃ (e : ℕ+) (φ : L →+* K⸨X⸩), φ.comp (algebraMap K⸨X⸩ L) =
      (LaurentSeries.expand e).toRingHom := by
  let i := algebraMap K⟦X⟧ K⸨X⸩
  let j := algebraMap K⸨X⸩ L
  let : Algebra K⟦X⟧ L := (j.comp i).toAlgebra
  have : IsScalarTower K⟦X⟧ K⸨X⸩ L := .of_algebraMap_eq fun _ => rfl
  have hi : Injective i := IsFractionRing.injective ..
  let B := integralClosure K⟦X⟧ L
  have := IsIntegralClosure.isDedekindDomain K⟦X⟧ K⸨X⸩ L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension K⟦X⟧ K⸨X⸩ L B
  have hb : Injective (algebraMap K⟦X⟧ B) :=
    fun _ _ h => hi (j.injective (congrArg (algebraMap B L) h))
  obtain ⟨e, g, hg, h⟩ := exists_expansion_integral B hb
  have hg' : Injective (i.comp g) := hi.comp hg
  refine ⟨e, IsFractionRing.lift hg', IsLocalization.ringHom_ext
    (nonZeroDivisors K⟦X⟧) (RingHom.ext fun x => ?_)⟩
  change (IsFractionRing.lift hg') (algebraMap B L (algebraMap K⟦X⟧ B x)) = _
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, h]
  exact (LaurentSeries.expand_coe e x).symm

/-- Newton–Puiseux splitting. -/
theorem splits (P : Polynomial K⸨X⸩) :
    ∃ e : ℕ+, (P.map (LaurentSeries.expand e).toRingHom).Splits := by
  obtain ⟨e, φ, h⟩ := exists_expand_lift K P.SplittingField
  exact ⟨e, by rw [← h, ← Polynomial.map_map]; exact (Polynomial.SplittingField.splits P).map φ⟩

open Polynomial
open scoped TensorProduct

/-- Pull back a finite unramified algebra to a Laurent series field, then
split it as a product after a root extraction. -/
theorem splits_tensor {R : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    [Module.Finite R A] [Algebra.FormallyUnramified R A] (f : R →+* K⸨X⸩) :
    ∃ e : ℕ+,
      letI := ((LaurentSeries.expand e).toRingHom.comp f).toAlgebra
      ∃ n : ℕ, Nonempty ((K⸨X⸩ ⊗[R] A) ≃ₐ[K⸨X⸩] (Fin n → K⸨X⸩)) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  have : Nontrivial R := f.domain_nontrivial
  choose p hp hr using fun x : A => Algebra.IsIntegral.isIntegral (R := R) x
  let P := ∏ x ∈ s, p x
  have hm : P.Monic := monic_prod_of_monic _ _ (fun x _ => hp x)
  obtain ⟨e, he⟩ := splits (P.map f)
  refine ⟨e, ?_⟩
  let := ((LaurentSeries.expand e).toRingHom.comp f).toAlgebra
  rw [map_map] at he
  change (P.map (algebraMap R K⸨X⸩)).Splits at he
  refine equiv_pi (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs)
    (hm.map _).ne_zero he ?_
  rintro _ ⟨x, hx, rfl⟩
  change aeval (Algebra.TensorProduct.includeRight (A := K⸨X⸩) (R := R) x) _ = 0
  rw [aeval_map_algebraMap, aeval_algHom_apply]
  have h : aeval x P = 0 := by
    unfold P; rw [map_prod]
    exact Finset.prod_eq_zero hx (hr x)
  rw [h, map_zero]

end OAI.NumberTheory.Transcendence.MumfordTate.Puiseux
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Branch
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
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
open Polynomial hiding C expand

variable {k K F : Type} [Field k] [Field K] [Field F]

namespace Line
variable (L : Line k) (ι : k →+* K) (x : Option K) (e : ℕ+)

theorem subst_poly (f : k[X]) :
    L.subst ι x e (algebraMap k[X] L.R f) =
      f.eval₂ (C.comp ι) (coord x e) := by
  rw [L.sol_poly, subst_t]

theorem injective_subst : Function.Injective (L.subst ι x e) := by
  change Function.Injective (L.subst ι x e).toRingHom
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers L.d)]
  intro f g
  constructor
  · exact congrArg _
  · contrapose!
    intro h
    rw [← sub_ne_zero, ← map_sub, ← map_sub, Sol.coe_toRingHom, subst_poly]
    exact eval₂_coord_ne _ _ _ (sub_ne_zero.mpr fun he => h (congrArg _ he))

theorem expand_subst (d : ℕ+) (r : L.R) :
    expand d (L.subst ι x e r) = L.subst ι x (d*e) r := by
  have h : (expand d).toRingHom.comp (L.subst ι x e).toRingHom =
      (L.subst ι x (d*e)).toRingHom :=
    L.hom_ext (by simp) (by simp [expand_coord])
  exact DFunLike.congr_fun h r

variable (f : k[X])

theorem coeff_subst_some (y : K) (n : ℕ) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).coeff ((n : ℤ) * e) =
      (taylor y (f.map ι)).coeff n := by
  rw [subst_poly, eval₂_coord_some, coeff_eval₂_single _ (by positivity)]

theorem coeff_subst_some_ne (y : K) {i : ℤ} (hi : ∀ n : ℕ, i ≠ (n : ℤ) * e) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).coeff i = 0 := by
  rw [subst_poly, eval₂_coord_some, coeff_eval₂_single_ne _ hi]

theorem coeff_subst_none (n : ℕ) :
    (L.subst ι none e (algebraMap k[X] L.R f)).coeff (-(n : ℤ) * e) = ι (f.coeff n) := by
  rw [subst_poly, coord_none, ← eval₂_map, neg_mul, ← mul_neg,
    coeff_eval₂_single _ (neg_ne_zero.mpr (by positivity)), coeff_map]

theorem coeff_subst_none_ne {i : ℤ} (hi : ∀ n : ℕ, i ≠ -(n : ℤ) * e) :
    (L.subst ι none e (algebraMap k[X] L.R f)).coeff i = 0 := by
  rw [subst_poly, coord_none, ← eval₂_map]
  exact coeff_eval₂_single_ne _ (by simpa only [mul_neg, neg_mul] using hi)

theorem subst_poly_eq_zero :
    L.subst ι x e (algebraMap k[X] L.R f) = 0 ↔ f = 0 := by
  simp [(L.injective_subst ι x e).eq_iff' (map_zero _), L.injective.eq_iff' (map_zero _)]

theorem order_of_coeff {s : K⸨X⸩} {j : ℤ} (h : s.coeff j ≠ 0)
    (h' : ∀ i < j, s.coeff i = 0) :
    s.order = j :=
  le_antisymm ((hasOrder_order s).le h) <|
    (hasOrder_iff_of_ne_zero (by rintro rfl; simp at h)).mp (hasOrder_iff.mpr h')

theorem order_subst_some (y : K) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).order =
      (rootMultiplicity y (f.map ι) : ℤ) * e := by
  by_cases hf : f = 0
  · simp [hf]
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  apply order_of_coeff
  · rw [coeff_subst_some]
    exact trailingCoeff_nonzero_iff_nonzero.mpr
      (mt (taylor_eq_zero _ _).mp (Polynomial.map_ne_zero hf))
  · intro i hi
    by_cases he : ∃ n : ℕ, i = (n : ℤ) * e
    · obtain ⟨n,rfl⟩ := he
      rw [coeff_subst_some]
      exact coeff_eq_zero_of_lt_natTrailingDegree <|
        Int.ofNat_lt.mp ((mul_lt_mul_iff_left₀ (by positivity)).mp hi)
    · exact L.coeff_subst_some_ne ι e f y (not_exists.mp he)

theorem order_subst_none :
    (L.subst ι none e (algebraMap k[X] L.R f)).order =
      -(f.natDegree : ℤ) * e := by
  by_cases hf : f = 0
  · simp [hf]
  apply order_of_coeff
  · rw [coeff_subst_none]
    exact (_root_.map_ne_zero ι).mpr (leadingCoeff_ne_zero.mpr hf)
  · intro i hi
    by_cases he : ∃ n : ℕ, i = -(n : ℤ) * e
    · obtain ⟨n,rfl⟩ := he
      rw [coeff_subst_none, coeff_eq_zero_of_natDegree_lt, map_zero]
      exact Int.ofNat_lt.mp <| neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ (by positivity)).mp hi)
    · exact L.coeff_subst_none_ne ι e f (not_exists.mp he)
theorem hasOrder_subst_some (y : K) :
    HasOrder (L.subst ι (some y) e (algebraMap k[X] L.R f)) 0 :=
  (hasOrder_order _).mono (by rw [order_subst_some]; positivity)

theorem hasOrder_subst_none_iff (n : ℤ) :
    HasOrder (L.subst ι none e (algebraMap k[X] L.R f)) (-n * e) ↔
      algebraMap k[X] L.R f ∈ L.Bdd n := by
  by_cases hf : f = 0
  · simp [hf, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero (mt (L.subst_poly_eq_zero ι none e f).mp hf),
    order_subst_none, algebraMap_mem_Bdd, imp_iff_right hf,
    mul_le_mul_iff_left₀ (by positivity), neg_le_neg_iff]

theorem hasOrder_subst_none {r : L.R} {n : ℤ} (h : r ∈ L.Bdd n) :
    HasOrder (L.subst ι none e r) (-n * e) := by
  obtain ⟨_,_,rfl⟩ := L.mem_Bdd.mp h
  exact (L.hasOrder_subst_none_iff ..).mpr h

theorem polynomial_of_subst {r : L.R} (hd : (L.d.map ι).Splits)
    (h : ∀ y : K, L.d.eval₂ ι y = 0 → ∃ e : ℕ+, HasOrder (L.subst ι (some y) e r) 0) :
    ∃ f : k[X], algebraMap k[X] L.R f = r := by
  classical
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr]⟩
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d r
  rw [← _root_.map_pow] at hf
  suffices L.d^n ∣ f by
    obtain ⟨g, rfl⟩ := this
    rw [_root_.map_mul, _root_.map_pow, mul_comm] at hf
    exact ⟨g, (mul_left_cancel₀ (pow_ne_zero _ L.d_unit.ne_zero) hf).symm⟩
  have hn := pow_ne_zero n L.ne
  have hn' := Polynomial.map_ne_zero (f := ι) hn
  rw [← Polynomial.map_dvd_map' ι]
  apply Splits.dvd_of_roots_le_roots (by rw [Polynomial.map_pow]; exact hd.pow _) hn'
  rw [Multiset.le_iff_count]
  intro y
  rw [count_roots,count_roots]
  by_cases hy : L.d.eval₂ ι y = 0
  · obtain ⟨e,he⟩ := h y hy
    rw [← Int.ofNat_le, ← mul_le_mul_iff_left₀ (show 0 < (e : ℤ) by positivity),
      ← L.order_subst_some, ← L.order_subst_some, ← hf, _root_.map_mul]
    have hr' : L.subst ι (some y) e r ≠ 0 := by
      rw [← map_zero (L.subst ..)]
      exact (L.injective_subst ..).ne hr
    rw [order_mul hr' (mt (L.subst_poly_eq_zero ..).mp hn)]
    exact le_add_of_nonneg_left ((hasOrder_iff_of_ne_zero hr').mp he)
  · refine le_trans (not_lt.mp (mt (rootMultiplicity_pos hn').mp ?_)) (Nat.zero_le _)
    rw [IsRoot, eval_map, eval₂_pow]
    exact pow_ne_zero _ hy

end Line

namespace Cover

variable {L : Line k} (A : Cover L)
  (ι : k →+* K) (x : Option K) (e : ℕ+)

/-- All branches defined over K, with ramification dividing e. -/
def Unwinds : Prop :=
  Fintype.card (A.Branch ι x e) = A.deg


def branchEquiv :
    A.Branch ι x e ≃ Sol (L.subst ι x e).toRingHom A :=
  A.fiberEquiv _ (Line.eval₂_coord_ne x e ι L.ne).isUnit

open scoped TensorProduct in
theorem exists_unwinds [CharZero K] [IsAlgClosed K] :
    ∃ e, A.Unwinds ι x e := by
  obtain ⟨e,h⟩ := MumfordTate.Puiseux.splits_tensor A (L.subst ι x 1).toRingHom
  have E : (expand e).toRingHom.comp (L.subst ι x 1).toRingHom =
      (L.subst ι x e).toRingHom :=
    DFunLike.ext _ _ fun r => (L.expand_subst _ _ _ _ _).trans (by simp)
  rw [E] at h
  refine ⟨e, ?_⟩
  let := (L.subst ι x e).toRingHom.toAlgebra
  have : Algebra.IsFiniteSplit K⸨X⸩ (K⸨X⸩ ⊗[L.R] A) := ⟨h⟩
  let := Fintype.ofEquiv _ (A.branchEquiv ι x e)
  rw [Unwinds, Fintype.card_congr (A.branchEquiv ι x e)]
  exact Sol.card_of_finiteSplit

variable {A ι x e}

theorem Unwinds.card (h : A.Unwinds ι x e) :
    Fintype.card (A.Branch ι x e) = A.deg := h

theorem Unwinds.isSplitting (h : A.Unwinds ι x e) :
    A.IsSplitting (fun p : A.Branch ι x e => p) :=
  isSplitting_of_card (Line.eval₂_coord_ne x e ι L.ne) h

theorem Unwinds.charpoly (h : A.Unwinds ι x e) (a : A) :
    (A.charpoly a).map (L.subst ι x e).toRingHom =
      ∏ p : A.Branch ι x e, (X - Polynomial.C (p.val a)) :=
  h.isSplitting.charpoly a

namespace Branch

variable (p : A.Branch ι x e)

theorem algebraMap_apply (r : L.R) :
    p.val (algebraMap L.R A r) = L.subst ι x e r :=
  A.fiber_algebraMap p _ r

theorem poly (f : k[X]) :
    p.val (algebraMap k[X] A f) = f.eval₂ (C.comp ι) (Line.coord x e) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, p.algebraMap_apply, Line.subst_poly]

theorem smul (r : L.R) (a : A) :
    p.val (r • a) = L.subst ι x e r * p.val a := by
  rw [Algebra.smul_def, map_mul, algebraMap_apply]

end Branch

namespace Unwinds
variable (h : A.Unwinds ι x e)
include h

theorem ext {a b : A} (hab : ∀ p : A.Branch ι x e, p.val a = p.val b) : a = b :=
  h.isSplitting.sol.isChange.injective (L.injective_subst ι x e) (funext hab)

end Unwinds

namespace Change
variable {M : Line F} {B : Cover M}
  {σ : k →+* F} (u : Change σ A B)
  (τ : F →+* K)

include u in
theorem unwinds_iff :
    B.Unwinds τ x e ↔ A.Unwinds (τ.comp σ) x e := by
  rw [Unwinds, Unwinds, Fintype.card_congr (u.branch τ x e), u.deg]

end Change

theorem mem_W_iff {a : A} {n : ℤ} :
    a ∈ A.W n ↔ a ∈ A.reg ∧
      ∀ (K : Type) [Field K] (ι : k →+* K) (e : ℕ+) (p : A.Branch ι none e),
      HasOrder (p.val a) (-n * e) :=
  ⟨fun h => ⟨h.1, fun K _ ι e p => h.2 K ι e p.val p.property⟩,
   fun h => ⟨h.1, fun K _ ι e p hp => h.2 K ι e ⟨p,hp⟩⟩⟩

end Cover

namespace Initial
/-! Initial coefficients of a product of linear factors commute with
specialization after rescaling. -/

variable {I : Type*}

theorem prod_aux (s : Finset I) {r : I → K⸨X⸩} {n : ℤ}
    (hr : ∀ i ∈ s, HasOrder (r i) n) (j : ℕ) :
    let a := (∏ i ∈ s, (X - Polynomial.C (r i))).coeff j
    let d := ((s.card : ℤ)-j)*n
    HasOrder a d ∧ a.coeff d =
      (∏ i ∈ s, (X - Polynomial.C ((r i).coeff n))).coeff j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    cases j <;> simp [Polynomial.coeff_one,hasOrder_zero,hasOrder_one]
  | @insert i s hi ih =>
    dsimp only
    have h := hr i (Finset.mem_insert_self ..)
    specialize ih (fun k hk => hr k (Finset.mem_insert_of_mem hk))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, sub_mul, sub_mul (a := (X : K[X])),
      Polynomial.coeff_sub, Polynomial.coeff_sub (R := K), coeff_C_mul, coeff_C_mul,
      Finset.card_insert_of_notMem hi]
    rw [show (((s.card + 1 : ℕ) : ℤ) - j) * n = n + ((s.card : ℤ)-j)*n by push_cast; ring]
    rw [HahnSeries.coeff_sub, h.coeff_mul_add (ih j).1, (ih j).2, sub_left_inj]
    constructor
    · refine HasOrder.sub ?_ (h.mul (ih j).1)
      cases j with
      | zero => simp [hasOrder_zero]
      | succ j =>
        rw [coeff_X_mul]; push_cast
        rw [show n + ((s.card : ℤ)- (j+1))*n = ((s.card : ℤ)-j)*n by ring]
        exact (ih j).1
    · cases j with
      | zero => simp
      | succ j =>
        rw [coeff_X_mul, coeff_X_mul]; push_cast
        rw [show n + ((s.card : ℤ)- (j+1))*n = ((s.card : ℤ)-j)*n by ring]
        exact (ih j).2

theorem bound_root {P : K⸨X⸩[X]} (hP : P.Monic) {d : ℕ} (hd : P.natDegree = d)
    {n : ℤ} (hc : ∀ i ≤ d, HasOrder (P.coeff (d-i)) ((i : ℤ) * n))
    {r : K⸨X⸩} (hr : P.eval r = 0) :
    HasOrder r n := by
  by_cases hz : r = 0
  · exact hz.symm ▸ hasOrder_zero n
  rw [hasOrder_iff_of_ne_zero hz]
  by_contra! hl
  rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul, hd] at hr
  have h : HasOrder (r ^ d) ((d : ℤ)*r.order+1) := by
    rw [eq_neg_of_add_eq_zero_right hr]
    refine HasOrder.neg (hasOrder_sum fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have h := hc (d-j) (by omega)
    rw [Nat.sub_sub_self hj.le, Int.ofNat_sub hj.le] at h
    refine (h.mul ((hasOrder_order _).pow _)).mono ?_
    have := mul_lt_mul_of_pos_left hl (show 0 < (d : ℤ)-j by omega)
    rw [sub_mul] at this
    omega
  rw [hasOrder_iff_of_ne_zero (pow_ne_zero _ hz), order_pow, nsmul_eq_mul] at h
  omega

end Initial

namespace Cover

variable {L : Line k} {A : Cover L} {ι : k →+* K} {x : Option K} {e : ℕ+}
  {a : A} {n : ℤ}

theorem Unwinds.initial (h : A.Unwinds ι x e)
    (ha : ∀ p : A.Branch ι x e, HasOrder (p.val a) n)
    (i : ℕ) (hi : i ≤ A.deg) :
    let c := L.subst ι x e ((A.charpoly a).coeff (A.deg-i))
    HasOrder c ((i : ℤ) * n) ∧ c.coeff ((i : ℤ) * n) =
      (∏ p : A.Branch ι x e, (X - Polynomial.C ((p.val a).coeff n))).coeff (A.deg-i) := by
  have hf := Initial.prod_aux Finset.univ (fun p _ => ha p) (A.deg-i)
  rw [← h.charpoly, coeff_map, Finset.card_univ, h.card,
    Int.ofNat_sub hi, sub_sub_cancel] at hf
  exact hf

theorem Branch.hasOrder_of_charpoly (p : A.Branch ι x e)
    (hc : ∀ i ≤ A.deg,
      HasOrder (L.subst ι x e ((A.charpoly a).coeff (A.deg-i))) ((i : ℤ) * n)) :
    HasOrder (p.val a) n := by
  refine Initial.bound_root ((A.monic_charpoly a).map (L.subst ι x e).toRingHom)
    (d := A.deg) ?_ ?_ ?_
  · rw [(A.monic_charpoly a).natDegree_map, natDegree_charpoly]
  · simpa only [coeff_map, Sol.coe_toRingHom] using hc
  · rw [eval_map, ← show (A.res p.val) = L.subst ι x e from
      L.sol_ext (p.t.trans (L.subst_t ..).symm)]
    exact A.eval₂_charpoly p.val a
theorem Unwinds.hasOrder_iff (h : A.Unwinds ι x e) :
    (∀ p : A.Branch ι x e, HasOrder (p.val a) n) ↔
      ∀ i ≤ A.deg,
        HasOrder (L.subst ι x e ((A.charpoly a).coeff (A.deg-i))) ((i : ℤ) * n) :=
  ⟨fun ha i hi => (h.initial ha i hi).1,
   fun hc p => p.hasOrder_of_charpoly hc⟩

theorem Branch.hasOrder_none (p : A.Branch ι none e) (ha : a ∈ A.W n) :
    HasOrder (p.val a) (-n * e) :=
  ((mem_W_iff).mp ha).2 K ι e p

theorem Branch.hasOrder_some {x : K} (p : A.Branch ι (some x) e) (ha : a ∈ A.reg) :
    HasOrder (p.val a) 0 := by
  obtain ⟨f,hf,h⟩ := ha
  let g := (L.subst ι (some x) e).toRingHom.comp (algebraMap k[X] L.R)
  refine Initial.bound_root (hf.map g) rfl ?_ ?_
  · intro i hi
    rw [mul_zero, coeff_map]
    exact L.hasOrder_subst_some ..
  · have hg : g = p.val.toRingHom.comp (algebraMap k[X] A) :=
      DFunLike.ext _ _ fun r => by
        simp [g, p.poly, Line.subst_poly]
    rw [eval_map, hg, ← Sol.coe_toRingHom, ← hom_eval₂, h, map_zero]

theorem reg_of_charpoly
    (hc : ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ (algebraMap k[X] L.R).range) :
    a ∈ A.reg := by
  have : A.charpoly a ∈ lifts (algebraMap k[X] L.R) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    by_cases hj : j ≤ A.deg
    · rw [← Nat.sub_sub_self hj]
      exact hc _ (Nat.sub_le ..)
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj)]
      exact ⟨0,map_zero _⟩
  obtain ⟨f,hf⟩ := this
  change f.map _ = _ at hf
  refine ⟨f, L.injective.monic_map_iff.mpr ?_, ?_⟩
  · rw [hf]
    exact A.monic_charpoly a
  · rw [← aeval_def, ← aeval_map_algebraMap L.R, hf]
    exact A.aeval_charpoly a
theorem mem_W_of_charpoly
    (hc : ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ L.Bdd (i*n)) :
    a ∈ A.W n := by
  refine mem_W_iff.mpr ⟨reg_of_charpoly (fun i hi => ⟨_,L.algebraMap_poly (hc i hi)⟩), ?_⟩
  intro K _ ι e p
  refine p.hasOrder_of_charpoly fun i hi => ?_
  rw [← mul_assoc, mul_neg]
  exact L.hasOrder_subst_none _ _ (hc i hi)

theorem charpoly_reg_of_branch
    (hd : (L.d.map ι).Splits)
    (h : ∀ y, L.d.eval₂ ι y = 0 → ∃ e, A.Unwinds ι (some y) e ∧
      ∀ p : A.Branch ι (some y) e, HasOrder (p.val a) 0) :
    ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ (algebraMap k[X] L.R).range := by
  intro i hi
  refine L.polynomial_of_subst ι hd fun y hy => ?_
  obtain ⟨e,he,h⟩ := h y hy
  exact ⟨e, by simpa using he.hasOrder_iff.mp h i hi⟩

theorem reg_of_branch
    (hd : (L.d.map ι).Splits)
    (h : ∀ y, L.d.eval₂ ι y = 0 → ∃ e, A.Unwinds ι (some y) e ∧
      ∀ p : A.Branch ι (some y) e, HasOrder (p.val a) 0) :
    a ∈ A.reg :=
  reg_of_charpoly (charpoly_reg_of_branch hd h)

variable [CharZero k]

theorem reg_iff_charpoly :
    a ∈ A.reg ↔
      ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ (algebraMap k[X] L.R).range := by
  refine ⟨fun ha => ?_, reg_of_charpoly⟩
  let ι := algebraMap k (AlgebraicClosure k)
  refine charpoly_reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y _ => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
  exact ⟨e,he,fun p => p.hasOrder_some ha⟩

theorem algebraMap_chi (ha : a ∈ A.reg) (i : ℕ) :
    algebraMap k[X] L.R (A.chi a i) = (A.charpoly a).coeff (A.deg-i) := by
  obtain ⟨f,hf⟩ := reg_iff_charpoly.mp ha (min i A.deg) (min_le_right ..)
  rw [show A.deg - min i A.deg = A.deg - i by omega] at hf
  rw [chi, ← hf, Line.poly_algebraMap]

theorem Unwinds.bdd (h : A.Unwinds ι none e) (ha : a ∈ A.reg)
    (hp : ∀ p : A.Branch ι none e, HasOrder (p.val a) (-n * e)) :
    ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ L.Bdd (i*n) := by
  intro i hi
  rw [← algebraMap_chi ha, ← L.hasOrder_subst_none_iff ι e, algebraMap_chi ha]
  rw [← mul_neg, mul_assoc]
  exact h.hasOrder_iff.mp hp i hi

theorem Unwinds.mem_W_iff (h : A.Unwinds ι none e) :
    a ∈ A.W n ↔ a ∈ A.reg ∧
      ∀ p : A.Branch ι none e, HasOrder (p.val a) (-n * e) :=
  ⟨fun ha => ⟨ha.1, fun p => p.hasOrder_none ha⟩,
   fun ha => mem_W_of_charpoly <| h.bdd ha.1 ha.2⟩

theorem Unwinds.zero (h : A.Unwinds ι none e) (ha : a ∈ A.reg)
    (hp : ∀ p : A.Branch ι none e, HasOrder (p.val a) 1) :
    a = 0 := by
  refine h.ext fun p => ?_
  rw [map_zero]
  refine eq_zero_of_forall_hasOrder fun n => p.hasOrder_of_charpoly fun i hi => ?_
  have h' := h.hasOrder_iff.mp hp i hi
  rcases i.eq_zero_or_pos with rfl | hi'
  · simpa using h'
  rw [← algebraMap_chi ha] at h' ⊢
  by_cases h₀ : A.chi a i = 0
  · simp [h₀, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero (mt (L.subst_poly_eq_zero ..).mp h₀),
    Line.order_subst_none, neg_mul] at h'
  have := show 0 ≤ ((A.chi a i).natDegree : ℤ)*e by positivity
  omega

theorem W_neg (A : Cover L) (hn : n < 0) :
    A.W n = ⊥ := by
  obtain ⟨e,h⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  exact le_bot_iff.mp fun a ha =>
    h.zero ha.1 fun p => (p.hasOrder_none ha).mono
      (Int.add_one_le_iff.mpr (mul_pos (by omega) (by positivity)))

theorem reg_iff_exists_W :
    a ∈ A.reg ↔ ∃ n : ℕ, a ∈ A.W n := by
  refine ⟨fun ha => ?_, by rintro ⟨n,hn⟩; exact hn.1⟩
  let ι := algebraMap k (AlgebraicClosure k)
  obtain ⟨e,h⟩ := A.exists_unwinds ι none
  obtain ⟨n,hn⟩ := exists_forall_hasOrder (fun p : A.Branch ι none e => p.val a)
  exact ⟨(-n).toNat, h.mem_W_iff.mpr ⟨ha, fun p => (hn p).mono (by
    rw [neg_mul, neg_le]
    exact le_trans (Int.self_le_toNat _)
      (le_mul_of_one_le_right (by positivity) (by have := e.pos; omega)))⟩⟩

omit [CharZero k] in
theorem exists_d_pow_smul_reg (a : A) :
    ∃ n : ℕ, L.d^n • a ∈ A.reg := by
  have h := Algebra.IsIntegral.isIntegral (R := L.R) a
  obtain ⟨⟨_,n,rfl⟩,ha⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers L.d) a h
  exact ⟨n,ha⟩
namespace Change
variable {M : Line K} {B : Cover M}
  (u : Change ι A B)

theorem reg_iff :
    u a ∈ B.reg ↔ a ∈ A.reg := by
  have : CharZero K := charZero_of_injective_ringHom ι.injective
  let τ := algebraMap K (AlgebraicClosure K)
  constructor
  · intro ha
    refine reg_of_branch (ι := τ.comp ι) (IsAlgClosed.splits _) fun y _ => ?_
    obtain ⟨e,h⟩ := A.exists_unwinds (τ.comp ι) (some y)
    refine ⟨e,h,fun p => ?_⟩
    rw [← u.branch_symm_apply]
    exact Branch.hasOrder_some _ ha
  · intro ha
    refine reg_of_branch (ι := τ) (IsAlgClosed.splits _) fun y _ => ?_
    obtain ⟨e,h⟩ := B.exists_unwinds τ (some y)
    exact ⟨e,h,fun p => (u.branch τ _ _ p).hasOrder_some ha⟩
theorem W_iff :
    u a ∈ B.W n ↔ a ∈ A.W n := by
  have : CharZero K := charZero_of_injective_ringHom ι.injective
  let τ := algebraMap K (AlgebraicClosure K)
  obtain ⟨e,h⟩ := B.exists_unwinds τ none
  rw [h.mem_W_iff, ((u.unwinds_iff τ).mp h).mem_W_iff, u.reg_iff,
    ← (u.branch τ none e).forall_congr_right]
  rfl

end Change
end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Fields_Automorphism
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

variable [IsAlgClosed E]

theorem exists_extend_adjoin {s : Set E} (h : s.Finite) (f : adjoin F s →ₐ[F] E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : adjoin F s, σ x = f x := by
  apply exists_extend f
  left
  rw [trdeg_adjoin_eq_cRk]
  exact (Matroid.cRk_le_cardinalMk _ _).trans_lt (mk_lt_aleph0_iff.mpr h.to_subtype)

theorem exists_auto_ai [Finite I] {a' : I → E}
    (ha : AlgebraicIndependent F a) (ha' : AlgebraicIndependent F a') :
    ∃ σ : E ≃ₐ[F] E, ∀ i, σ (a i) = a' i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha ha'
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_range a)
    ((adjoin F (range a')).val.comp e.toAlgHom)
  exact ⟨σ, fun i => (hσ ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩).trans (he i)⟩

theorem exists_auto_transcendental {x y : E} (hx : Transcendental F x)
    (hy : Transcendental F y) :
    ∃ σ : E ≃ₐ[F] E, σ x = y := by
  obtain ⟨σ, hσ⟩ := exists_auto_ai (algebraicIndependent_iff_transcendental.mpr hx)
    (algebraicIndependent_iff_transcendental.mpr hy)
  exact ⟨σ, hσ 0⟩

variable (F)

theorem fixed_iff [CharZero F] (x : E) :
    (∀ σ : E ≃ₐ[F] E, σ x = x) ↔ x ∈ (⊥ : IntermediateField F E) := by
  refine ⟨fun h => ?_, ?_⟩
  · have ha : IsAlgebraic F x := by
      by_contra hx
      have hy : Transcendental F (x + 1) :=
        fun h' => hx (by simpa using h'.sub isAlgebraic_one)
      obtain ⟨σ, hσ⟩ := exists_auto_transcendental hx hy
      have := hσ.symm.trans (h σ)
      simp at this
    have huniq (f : F⟮x⟯ →ₐ[F] E) : f = F⟮x⟯.val := by
      obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_singleton x) f
      apply adjoin_algHom_ext
      intro y hy
      obtain rfl : y = x := hy
      exact (hσ ⟨y, mem_adjoin_simple_self _ _⟩).symm.trans (h σ)
    have : Unique (F⟮x⟯ →ₐ[F] E) := ⟨⟨_⟩, huniq⟩
    have he : F⟮x⟯ = ⊥ := by
      rw [← IntermediateField.finrank_eq_one_iff, adjoin.finrank ha.isIntegral,
        ← card_algHom_adjoin_integral (K := E) F ha.isIntegral
          (minpoly.irreducible ha.isIntegral).separable (IsAlgClosed.splits _)]
      exact Nat.card_unique
    exact he ▸ mem_adjoin_simple_self F x
  · rintro ⟨y, rfl⟩ σ
    exact σ.commutes y

end OAI.NumberTheory.Transcendence.Fields
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_QC_BaseChange
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semilinear scalar extension

`OAI.NumberTheory.Transcendence.IsBC σ f`: the module map `f` (even just given as a function)
exhibits base change along the ring hom `σ`.

This is a thin wrapper around the usual `IsBaseChange` condition, to ease
work with *varying* ring maps (e.g., to target stalks, different embeddings
of a number field, etc.). There is no need for an `Algebra` instance, nor
an action of the smaller ring on the target. Compositions, extensionality,
lifts, etc., work without mentioning tensor products or restricted scalars.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct

universe u v w

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

namespace IsBC

variable {σ : R →+* S} {f : M → N}

section Algebra
variable [alg : Algebra R S]

variable [Module R N] [IsScalarTower R S N]

theorem isBaseChange {f : M →ₗ[R] N} (h : IsBC (algebraMap R S) f) :
    IsBaseChange S f :=
  IsBaseChange.of_equiv _ h.equiv_apply

end Algebra

protected theorem map_add (h : IsBC σ f) (x y : M) : f (x + y) = f x + f y := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, ← he y, tmul_add, map_add]

protected theorem map_smul (h : IsBC σ f) (r : R) (x : M) :
    f (r • x) = σ r • f x := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, tmul_smul, ← IsScalarTower.algebraMap_smul S r, map_smul]
  rfl

/-- `f` as a semilinear map. -/
def linearMap (h : IsBC σ f) : M →ₛₗ[σ] N where
  toFun := f
  map_add' := h.map_add
  map_smul' := h.map_smul

@[simp] theorem linearMap_apply (h : IsBC σ f) (x : M) : h.linearMap x = f x := rfl

/-- Induct on elements of the target, writing them as sums of s-multiples of f x. -/
@[elab_as_elim]
theorem induction (h : IsBC σ f) (motive : N → Prop)
    (smul : ∀ (s : S) x, motive (s • f x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (y : N) : motive y := by
  let := σ.toAlgebra
  have h' : IsBC (algebraMap R S) f := h
  obtain ⟨z, rfl⟩ := h'.equiv.surjective y
  induction z with
  | zero => rw [map_zero]; simpa using smul 0 (Classical.arbitrary _)
  | tmul s x => rw [equiv_tmul]; exact smul s x
  | add _ _ ih jh => rw [map_add]; exact add _ _ ih jh

section Lift
variable {P : Type*} [AddCommMonoid P] [Module S P]

theorem exists_lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    ∃ u : N →ₗ[S] P, ∀ x, u (f x) = g x := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  let := Module.compHom P σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  have : IsScalarTower R S P := IsScalarTower.of_compHom R S P
  let f' : M →ₗ[R] N := ⟨⟨f, h.map_add⟩, h.map_smul⟩
  let g' : M →ₗ[R] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  have bc : IsBaseChange S f' := isBaseChange (f := f') h
  exact ⟨bc.lift g', bc.lift_eq g'⟩

/-- Universal property: extend a semilinear map to a linear one. -/
def lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  (h.exists_lift g).choose

@[simp] theorem lift_apply (h : IsBC σ f) (g : M →ₛₗ[σ] P) (x : M) :
    h.lift g (f x) = g x :=
  (h.exists_lift g).choose_spec x

end Lift

end IsBC

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_LinearAlgebra_SpanMap
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The span of an image

* `Submodule.spanMap`: send a submodule through a semilinear map and
  take the span. Like `map`, left adjoint to `comap`, but without
  surjectivity of the ring hom.
* In particular, extending scalars on subspaces under a
  `OAI.NumberTheory.Transcendence.IsBC` map.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IsBC

open Function Submodule
open scoped TensorProduct

section

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {σ : R →+* S} {f : M →ₛₗ[σ] N}

variable [Algebra R S] {f : M → N}

/-- Extract a component along a linear form on the coefficient extension. -/
def extract (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) : N →+ M :=
  let g := (TensorProduct.lid R M).toLinearMap.comp (l.rTensor M)
  g.toAddMonoidHom.comp h.equiv.symm.toLinearMap.toAddMonoidHom

lemma extract_smul_apply (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) (s : S) (x : M) :
    h.extract l (s • f x) = l s • x := by
  change (TensorProduct.lid R M) ((l.rTensor M) (h.equiv.symm (s • f x))) = _
  rw [← h.equiv_tmul, LinearEquiv.symm_apply_apply]
  rfl

lemma extract_apply_apply (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) (x : M) :
    h.extract l (f x) = l 1 • x := by
  simpa only [one_smul] using h.extract_smul_apply l 1 x

variable {f : M →ₛₗ[algebraMap R S] N}

lemma extract_mem (h : IsBC (algebraMap R S) f)
    {p : Submodule R M} {y : N} (hy : y ∈ p.spanMap f)
    (l : S →ₗ[R] R) :
    h.extract l y ∈ p := by
  suffices ∀ s : S, h.extract l (s • y) ∈ p from (one_smul S y ▸ this 1)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    intro s
    rw [extract_smul_apply]
    exact p.smul_mem _ hx
  | zero => simp
  | add _ _ _ _ ih jh =>
    intro s
    rw [smul_add, _root_.map_add]
    exact p.add_mem (ih s) (jh s)
  | smul _ _ _ ih =>
    intro s
    rw [smul_smul]
    exact ih _

end

section

variable {K L : Type*} [Field K] [Field L]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable {N : Type*} [AddCommGroup N] [Module L N]
variable {σ : K →+* L} {f : M →ₛₗ[σ] N}

lemma apply_mem_spanMap_iff (h : IsBC σ f) {p : Submodule K M} {x : M} :
    f x ∈ p.spanMap f ↔ x ∈ p := by
  refine ⟨fun hx => ?_, mem_spanMap_of_mem f⟩
  let := σ.toAlgebra
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have ex := h.extract_mem hx l
  rwa [extract_apply_apply, hl, one_smul] at ex

variable {M' : Type*} [AddCommGroup M'] [Module K M']
variable {N' : Type*} [AddCommGroup N'] [Module L N']
variable {g : M' →ₛₗ[σ] N'}
variable {a : M →ₗ[K] M'} {a' : N →ₗ[L] N'}

lemma apply_mem_span_image_iff {f : M → N} (h : IsBC σ f) {x} {s : Set M} :
    f x ∈ Submodule.span L (f '' s) ↔ x ∈ Submodule.span K s := by
  rw [show f = (h.linearMap : M → N) from rfl, ← spanMap_span]
  exact (show IsBC σ h.linearMap from h).apply_mem_spanMap_iff

end
end OAI.NumberTheory.Transcendence.IsBC
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Frame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Existence of frames

We prove the splitting theorem surprisingly directly. Use a single fiber at a
finite point x that has not been removed. Evaluation is defined using raw
coordinates of an auxiliary basis (the fiber need not split over k). Lift an
evaluation basis as cheaply as possible for the W filtration. Each section in
W(n) now has its evaluation reproduced by sections of weight at most n;
the difference divides by (t-x) into W(n-1). So these lifts generate, with
the required bounds.
Frames and W spaces are absolute under scalar extension. For that we
descend invariant subspaces under automorphisms of an algebraically closed
extension. In detail, W(n) after base change is a finite-dimensional space,
separated by coordinates in any basis changed from downstairs. It is carried
to itself when these coordinates are moved by automorphisms. A pivot basis
therefore has fixed coordinates; these descend by the characteristic zero
fixed-field theorem.

Main API (in `Cover`):

* `A.frame`, `A.exists_frame_mem`: latter chooses a frame within prescribed
  spanning sets for each W(n). Another construction: `frame_of_specialization`.
* `A.finite_W`, `A.finrank_W_le`.
* `Change.frame`, `Change.span_W`, `Change.isBC_W`, `Change.isChange_reg`.
  For instance `(u.isBC_W n).basis b` base changes a basis of `A.W n`.
* `divide_d`: recognition of d times all sections of a given twist, from
  local orders at all punctures (including infinity).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial Module

variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}
  {a : A} {n : ℤ}
open LaurentSeries

lemma cancel_order {K : Type} [Field K] {s t : K⸨X⸩} (hs : s ≠ 0)
    {n m : ℤ} (h : HasOrder (s*t) n) (h' : s.order + m ≤ n) :
    HasOrder t m := by
  by_cases ht : t = 0
  · simp [ht, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero ht]
  rw [hasOrder_iff_of_ne_zero (mul_ne_zero hs ht), HahnSeries.order_mul hs ht] at h
  exact le_of_add_le_add_left (h'.trans h)

theorem reg_of_smul {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d)
    (ha : f • a ∈ A.reg) : a ∈ A.reg := by
  let ι := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,h⟩ := A.exists_unwinds ι (some y)
  refine ⟨e,h,fun p => ?_⟩
  have hz : f.eval₂ ι y ≠ 0 := by
    have hh : IsCoprime (f.eval₂ ι y) (L.d.eval₂ ι y) := hf.map (eval₂RingHom ι y)
    rw [hy, isCoprime_zero_right] at hh
    exact hh.ne_zero
  have ho := p.hasOrder_some ha
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at ho
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp hne) ho ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero (by simpa [IsRoot, eval_map] using hz)]
  simp
omit [CharZero k] in
theorem smul_W_iff {f : k[X]} (hf : f ≠ 0) (ha : a ∈ A.reg) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  constructor
  · intro h
    refine mem_W_iff.mpr ⟨ha, fun K _ ι e p => ?_⟩
    have ho := p.hasOrder_none h
    rw [Branch.smul] at ho
    exact cancel_order (mt (L.subst_poly_eq_zero ..).mp hf) ho
      (by rw [Line.order_subst_none]; exact le_of_eq (by ring))
  · intro h
    simpa using smul_mem_W ((L.algebraMap_mem_Bdd (p := f)).mpr (fun _ => le_rfl)) h

theorem smul_coprime_W_iff {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) :=
  ⟨fun h => (smul_W_iff hne (reg_of_smul hne hf h.1)).mp h,
   fun h => (smul_W_iff hne h.1).mpr h⟩

theorem X_sub_C_W_iff {x : k} (hx : L.d.eval x ≠ 0) :
    (X - C x) • a ∈ A.W n ↔ a ∈ A.W (n-1) := by
  rw [smul_coprime_W_iff (X_sub_C_ne_zero _)
      ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hx)),
    natDegree_X_sub_C, Int.ofNat_one]

variable {I : Type}

section
variable (b : Basis I L.R A) (wt : I → ℕ)
  (hb : ∀ i, b i ∈ A.W (wt i))
  (h : ∀ n (a : A), a ∈ A.W n → ∀ i, b.repr a i ∈ L.Bdd (n-wt i))

/-- Construct a frame by bounding coordinates of sections. -/
def Frame.ofBasis : A.Frame I where
  toBasis := b
  wt := wt
  mem_reg_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a
    constructor
    · intro ha i
      obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
      exact ⟨_,L.algebraMap_poly (h _ a hn i)⟩
    · intro ha
      rw [← b.sum_repr a]
      refine A.reg.sum_mem fun i _ => ?_
      obtain ⟨p,hp⟩ := ha i
      rw [← hp, IsScalarTower.algebraMap_smul]
      exact A.reg.smul_mem (hb i).1 _
  mem_W_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a n
    refine ⟨h _ _, fun ha => ?_⟩
    rw [← b.sum_repr a]
    exact (A.W n).sum_mem fun i _ => by simpa using smul_mem_W (ha i) (hb i)

@[simp] theorem Frame.ofBasis_toBasis : (Frame.ofBasis b wt hb h).toBasis = b := rfl

@[simp] theorem Frame.ofBasis_wt : (Frame.ofBasis b wt hb h).wt = wt := rfl

end

variable [Fintype I]

theorem frame_of_generation (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ n (a : A), a ∈ A.W n →
      ∃ c : I → L.R, (∀ i, c i ∈ L.Bdd (n-wt i)) ∧ ∑ i, c i • g i = a) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  have hs : ⊤ ≤ Submodule.span L.R (Set.range g) := by
    intro a _
    obtain ⟨m,ha⟩ := exists_d_pow_smul_reg a
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
    obtain ⟨c,_,hc⟩ := h _ _ hn
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, _root_.map_pow] at hc
    rw [← Submodule.smul_mem_iff_of_isUnit _ (L.d_unit.pow m), ← hc]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let b := basisOfTopLeSpanOfCardEqFinrank g hs hcard
  have hb : ⇑b = g := coe_basisOfTopLeSpanOfCardEqFinrank ..
  rw [← hb] at hg h ⊢
  refine ⟨Frame.ofBasis b wt hg ?_, fun _ => rfl, rfl⟩
  intro n a ha i
  obtain ⟨c,hc,rfl⟩ := h n a ha
  classical
  simpa [Finsupp.single_apply] using hc i

/-- It suffices for sections to generate after reduction modulo one ordinary fiber. -/
theorem frame_of_specialization {x : k} (hx : L.d.eval x ≠ 0)
    (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ (n : ℕ) (a : A), a ∈ A.W n →
      ∃ c : I → k, (∀ i, n < wt i → c i = 0) ∧
        ∃ b : A, a - ∑ i, c i • g i = (X - C x) • b) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  refine frame_of_generation g wt hcard hg ?_
  intro n
  induction n using (measure (fun n : ℤ => (n+1).toNat)).wf.induction with
  | h n ih =>
    intro a ha
    rcases lt_or_ge n 0 with hn|hn
    · rw [A.W_neg hn, Submodule.mem_bot] at ha
      exact ⟨0, by simp [ha]⟩
    lift n to ℕ using hn
    obtain ⟨c,hc,b,hb⟩ := h n a ha
    have hb' : b ∈ A.W ((n:ℤ)-1) := by
      rw [← X_sub_C_W_iff hx, ← hb]
      refine (A.W n).sub_mem ha ((A.W n).sum_mem fun i _ => ?_)
      rcases le_or_gt (wt i) n with hi|hi
      · exact (A.W n).smul_mem _ (A.W_mono (Int.ofNat_le.mpr hi) (hg i))
      · simp [hc i hi]
    have lt : ((n:ℤ)-1+1).toNat < ((n:ℤ)+1).toNat := by omega
    obtain ⟨d,hd,hd'⟩ := ih ((n:ℤ)-1) lt b hb'
    refine ⟨fun i => algebraMap k[X] L.R (X-C x) * d i + algebraMap k L.R (c i), fun i => ?_, ?_⟩
    · apply Submodule.add_mem
      · have hf : algebraMap k[X] L.R (X-C x) ∈ L.Bdd 1 := by simp [-map_sub]
        convert L.mul_mem_Bdd hf (hd i) using 2
        all_goals try with_reducible_and_instances rfl
        omega
      · rcases le_or_gt (wt i) n with hi|hi
        · rw [IsScalarTower.algebraMap_apply k k[X] L.R, Polynomial.algebraMap_eq]
          simp [hi]
        · simp [hc i hi]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, IsScalarTower.algebraMap_smul]
      rw [← Finset.smul_sum, hd', ← hb, sub_add_cancel]
end OAI.NumberTheory.Transcendence.Curves.Cover

namespace OAI.NumberTheory.Transcendence

open Module

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Fintype I]

/-- Given sets of generators of different costs in the natural numbers,
one can choose a basis among them such that each generator uses only
basis vectors of no higher cost. -/
theorem exists_basis_weighted (s : ℕ → Set V)
    (hs : Submodule.span k (⋃ n, s n) = ⊤)
    (hI : Fintype.card I = finrank k V) :
    ∃ (b : Basis I k V) (w : I → ℕ), (∀ i, b i ∈ s (w i)) ∧
      ∀ n, ∀ x ∈ s n, ∀ i, n < w i → b.repr x i = 0 := by
  classical
  have hex : ∃ N, ∃ (b : Basis I k V) (w : I → ℕ),
      (∀ i, b i ∈ s (w i)) ∧ ∑ i, w i = N := by
    obtain ⟨t,ht,hsp,hli⟩ := exists_linearIndependent k (⋃ n, s n)
    let b := Basis.mk hli (by rw [Subtype.range_coe, hsp, hs])
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite t
    let e : I ≃ t := Fintype.equivOfCardEq (hI.trans (finrank_eq_card_basis b))
    choose w hw using fun i => Set.mem_iUnion.mp (ht (e i).property)
    exact ⟨_,b.reindex e.symm,w, by simpa [b], rfl⟩
  obtain ⟨b,w,hb,hw⟩ := Nat.find_spec hex
  refine ⟨b,w,hb,fun n x hx i hi => ?_⟩
  by_contra hne
  have : Nonempty I := ⟨i⟩
  have hli := b.linearIndependent.update i x
    ⟨1, one_mem _, b.repr x, mem_nonZeroDivisors_of_ne_zero hne, by simp⟩
  have hlt : ∑ j, Function.update w i n j < ∑ j, w j := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, by simpa⟩
    by_cases hj : j = i
    · simpa [hj] using hi.le
    · simp [hj]
  rw [hw] at hlt
  refine Nat.find_min hex hlt ⟨Basis.mk hli
    (hli.span_eq_top_of_card_eq_finrank hI).ge, Function.update w i n, fun j => ?_, rfl⟩
  by_cases hj : j = i
  · simpa [hj]
  · simpa [hj] using hb j

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial Module

variable {k : Type} [Field k] {L : Line k} (A : Cover L)

namespace Eval

variable {x : k} (hx : L.d.eval x ≠ 0)

def point : Sol (RingHom.id k) L.R :=
  L.eval _ _ hx.isUnit

theorem point_poly (f : k[X]) :
    point hx (algebraMap k[X] L.R f) = f.eval x := by
  erw [point, Line.sol_poly, Line.eval_t]
  rfl

theorem dvd_of_point {r : L.R} (h : point hx r = 0) :
    algebraMap k[X] L.R (X - C x) ∣ r := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d r
  have hd : X - C x ∣ f :=
    dvd_iff_isRoot.mpr (by rw [IsRoot, ← point_poly hx, ← hf, _root_.map_mul, h, zero_mul])
  rw [← (L.d_unit.pow n).dvd_mul_right, hf]
  exact _root_.map_dvd _ hd

def eval : A →ₗ[k] (Fin A.deg → k) where
  toFun a i := point hx (A.basis.repr a i)
  map_add' a b := funext fun i => by simp
  map_smul' r a := funext fun i => by
    simp only [← IsScalarTower.algebraMap_smul (R := k) L.R r a, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    simp
theorem eval_poly_smul (f : k[X]) (a : A) :
    eval A hx (f • a) = f.eval x • eval A hx a := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  funext i
  change point hx (A.basis.repr (_ • a) i) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, _root_.map_mul, point_poly]
  rfl

theorem surj : Function.Surjective (eval A hx) := by
  intro v
  exact ⟨∑ i, algebraMap k L.R (v i) • A.basis i, funext fun j => by
    change point hx (A.basis.repr (∑ i, algebraMap k L.R (v i) • A.basis i) j) = _
    simp only [map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    simp [Finsupp.single_apply, apply_ite (point hx)]⟩

theorem kernel {a : A} (h : eval A hx a = 0) :
    ∃ b : A, a = (X - C x) • b := by
  choose r hr using fun i => dvd_of_point hx (r := A.basis.repr a i) (congrFun h i)
  exact ⟨∑ i, r i • A.basis i, by
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Finset.smul_sum]
    simp_rw [← mul_smul, ← hr]
    rw [Basis.sum_repr]⟩
variable [CharZero k]

theorem exists_lift (v : Fin A.deg → k) :
    ∃ n : ℕ, ∃ a ∈ A.W n, eval A hx a = v := by
  obtain ⟨a,ha⟩ := surj A hx v
  obtain ⟨m,hm⟩ := exists_d_pow_smul_reg a
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hm
  exact ⟨n,_, (A.W n).smul_mem ((L.d.eval x)^m)⁻¹ hn, by
    rw [map_smul, eval_poly_smul, ha, eval_pow, inv_smul_smul₀ (pow_ne_zero _ hx)]⟩

end Eval

variable [CharZero k]

theorem exists_frame_mem (s : ℕ → Set A)
    (hs : ∀ n : ℕ, Submodule.span k (s n) = A.W n) :
    ∃ F : A.Frame (Fin A.deg), ∀ i, F i ∈ s (F.wt i) := by
  obtain ⟨x,hx⟩ : ∃ x, L.d.eval x ≠ 0 := by
    by_contra! h
    have : Infinite k := Infinite.of_injective _ Nat.cast_injective
    exact L.ne (Polynomial.funext fun x => by simp [h])
  let E := Eval.eval A hx
  have hall : Submodule.span k (⋃ n, E '' s n) = ⊤ := by
    refine top_unique fun v _ => ?_
    obtain ⟨n,a,ha,rfl⟩ := Eval.exists_lift A hx v
    apply Submodule.span_mono (Set.subset_iUnion _ n)
    rw [← Submodule.map_span, hs]
    exact ⟨a,ha,rfl⟩
  obtain ⟨b,w,hb,hmin⟩ := exists_basis_weighted (I := Fin A.deg) _ hall (by simp)
  choose g hg hg' using hb
  have hw (i) : g i ∈ A.W (w i) := by
    rw [← hs]
    exact Submodule.subset_span (hg i)
  obtain ⟨F,hF,hwt⟩ := frame_of_specialization hx g w (by simp) hw (by
    intro n a ha
    refine ⟨b.repr (E a), fun i hi => ?_, Eval.kernel A hx ?_⟩
    · have hk : A.W n ≤ LinearMap.ker (b.coord i ∘ₗ E) := by
        rw [← hs, Submodule.span_le]
        exact fun y hy => hmin n (E y) ⟨y,hy,rfl⟩ i hi
      exact hk ha
    · change E _ = _
      simp [hg'])
  exact ⟨F,by simpa only [hF,hwt]⟩
theorem exists_frame : Nonempty (A.Frame (Fin A.deg)) :=
  (A.exists_frame_mem (fun n => A.W n) (by simp)).nonempty

def frame : A.Frame (Fin A.deg) := A.exists_frame.some

theorem finite_W (n : ℤ) : Module.Finite k (A.W n) :=
  A.frame.finite_W n

end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {I : Type*}


/-- Choose a basis with pivot coordinates in a separating family. -/
theorem exists_basis_pivot (f : I → Dual K V)
    (h : ∀ x : V, (∀ i, f i x = 0) → x = 0) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (p : Fin (finrank K V) → I),
      ∀ x j, b.repr x j = f (p j) x := by
  have hbot : (Submodule.span K (Set.range f)).dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun x hx => h x fun i =>
      (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
  have htop : Submodule.span K (Set.range f) = ⊤ := by
    have := congrArg Submodule.dualAnnihilator hbot
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.dualAnnihilator_bot] at this
  obtain ⟨d,w,hd,-⟩ := exists_basis_weighted (k := K) (I := Fin (finrank K V))
    (fun _ => Set.range f) (by simpa [Set.iUnion_const]) (by simp [Subspace.dual_finrank_eq])
  choose p hp using hd
  refine ⟨d.dualBasis.map (evalEquiv K V).symm,p,fun x j => ?_⟩
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Basis.dualBasis_repr, hp]
  rfl

theorem span_fixed_coordinates {S : Type*} (g : S → K →+* K)
    (f : I → Dual K V) (h : ∀ x : V, (∀ i, f i x = 0) → x = 0)
    (hg : ∀ s x, ∃ y, ∀ i, g s (f i x) = f i y) :
    Submodule.span K {x | ∀ s i, g s (f i x) = f i x} = ⊤ := by
  obtain ⟨b,p,hp⟩ := exists_basis_pivot f h
  apply top_unique
  rw [← b.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨j,rfl⟩ s i
  obtain ⟨y,hy⟩ := hg s (b j)
  have : y = b j := by
    apply b.repr.injective
    ext l
    rw [hp y, ← hy, ← hp]
    simp [Finsupp.single_apply]
  rw [hy,this]

end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence
open scoped TensorProduct
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B] {σ : R →+* S} {f : A →+* B}

theorem IsChange.isBC (h : IsChange σ f) : IsBC σ f := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .of_equiv h.tensorEquiv.toLinearEquiv (by simp)

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Curves
open Module Polynomial
variable {k K E : Type} [Field k] [Field K] [Field E]
  {L : Line k} {M : Line K} {N : Line E}
  {σ : k →+* K} {τ : k →+* E}

theorem Line.Change.of_factor
    (u : Change σ L M) (v : Change τ L N)
    (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ M N :=
  ⟨by rw [u.d, Polynomial.map_map, h, v.d]⟩

namespace Cover.Change
variable {A : Cover L} {B : Cover M} {D : Cover N}
  (u : Change σ A B)

def ofFactor (v : Change τ A D) (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ B D :=
  let g := B.changeTo (u.line.of_factor v.line ρ h)
  (ofEquiv (((g.comp u).ofEq h).compare v)).comp g

@[simp] theorem ofFactor_apply (v : Change τ A D) (ρ : K →+* E) (h) (a : A) :
    u.ofFactor v ρ h (u a) = v a :=
  compare_apply ..

def kBasis {I : Type*} (b : Basis I k A) : Basis I K B := u.isChange.basis b

@[simp] theorem kBasis_apply {I : Type*} (b : Basis I k A) (i : I) :
    u.kBasis b i = u (b i) := u.isChange.basis_apply ..

theorem kBasis_repr {I : Type*} (b : Basis I k A) (a : A) (i : I) :
    (u.kBasis b).repr (u a) i = σ (b.repr a i) := u.isChange.basis_repr ..
theorem ofFactor_repr {I : Type*} (b : Basis I k A)
    (v : Change τ A D) (ρ : K →+* E) (h) (z : B) (i : I) :
    (v.kBasis b).repr (u.ofFactor v ρ h z) i = ρ ((u.kBasis b).repr z i) := by
  have he : (u.ofFactor v ρ h).kBasis (u.kBasis b) = v.kBasis b :=
    DFunLike.ext _ _ (by simp)
  rw [← he, kBasis_repr]

theorem mem_range_iff {I : Type*} (b : Basis I k A) (z : B) :
    z ∈ Set.range u ↔ ∀ i, (u.kBasis b).repr z i ∈ Set.range σ := by
  constructor
  · rintro ⟨a,rfl⟩ i; exact ⟨_,(u.kBasis_repr b a i).symm⟩
  · intro h
    choose c hc using h
    let d := (u.kBasis b).repr z
    refine ⟨∑ i ∈ d.support, c i • b i, ?_⟩
    simp only [map_sum, u.smul, hc, ← u.kBasis_apply]
    exact (u.kBasis b).linearCombination_repr z
variable [CharZero k] (n : ℤ)

theorem span_W_of_closed [IsAlgClosed K] :
    Submodule.span K (u '' (A.W n : Set A)) = B.W n := by
  let := σ.toAlgebra
  have := charZero_of_injective_ringHom σ.injective
  have := B.finite_W n
  let b := Basis.ofVectorSpace k A
  let c := u.kBasis b
  let g (s : K ≃ₐ[k] K) : K →+* K := s.toAlgHom.toRingHom
  let f := fun i => (c.coord i) ∘ₗ (B.W n).subtype
  have h := span_fixed_coordinates g f (fun x hx =>
    Subtype.ext (c.repr.injective (by ext i; simpa [f] using hx i))) (by
      intro s x
      let v := u.ofFactor u (g s) (DFunLike.ext _ _ s.commutes)
      exact ⟨⟨v x.val, v.W_iff.mpr x.property⟩, fun i => (u.ofFactor_repr ..).symm⟩)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact u.W_iff.mpr hx
  rw [← Submodule.map_subtype_top (B.W n), ← h, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := (u.mem_range_iff b x).mpr
    fun i => (Fields.fixed_iff k _).mp fun s => hx s i
  exact ⟨a, u.W_iff.mp (ha.symm ▸ x.property), ha⟩
omit [CharZero k] in
theorem isBC : IsBC σ u := u.isChange.isBC

theorem span_W :
    Submodule.span K (u '' (A.W n : Set A)) = B.W n := by
  let v := B.change (algebraMap K (AlgebraicClosure K))
  have := charZero_of_injective_ringHom σ.injective
  ext b
  rw [← v.isBC.apply_mem_span_image_iff, ← Set.image_comp]
  change _ ∈ Submodule.span _ ((v.comp u) '' _) ↔ _
  rw [(v.comp u).span_W_of_closed, v.W_iff]

def WMap : A.W n →ₛₗ[σ] B.W n :=
  u.isBC.linearMap.restrict fun _ h => u.W_iff.mpr h

@[simp] theorem WMap_apply (a : A.W n) : (u.WMap n a : B) = u a := rfl

def frame {I : Type} (F : A.Frame I) : B.Frame I :=
  haveI := charZero_of_injective_ringHom σ.injective
  .ofBasis (u.basis F.toBasis) F.wt
    (fun i => by rw [u.basis_apply, u.W_iff]; exact F.mem_W _)
    (by
      intro m z hz i
      rw [← u.span_W m] at hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a,ha,rfl⟩ := hx
        rw [u.basis_repr]
        obtain ⟨p,hp,he⟩ := L.mem_Bdd.mp (F.mem_W_iff.mp ha i)
        rw [← he, u.line.hom_poly, M.algebraMap_mem_Bdd, natDegree_map]
        exact fun h => hp fun hz => h (by simp [hz])
      | zero => simp
      | add => simp only [map_add, Finsupp.add_apply]; exact Submodule.add_mem _ ‹_› ‹_›
      | smul c x _ ih =>
        rw [← IsScalarTower.algebraMap_smul M.R c x, map_smul, Finsupp.smul_apply,
          IsScalarTower.algebraMap_smul]
        exact Submodule.smul_mem _ _ ih)

variable {I : Type} (F : A.Frame I)

@[simp] theorem frame_toBasis : (u.frame F).toBasis = u.basis F.toBasis := rfl

@[simp] theorem frame_apply (i : I) : u.frame F i = u (F i) := u.basis_apply ..

@[simp] theorem frame_wt : (u.frame F).wt = F.wt := rfl

def regHom : A.reg →+* B.reg where
  toFun a := ⟨u a,u.reg_iff.mpr a.2⟩
  map_zero' := Subtype.ext (map_zero u)
  map_one' := Subtype.ext (map_one u)
  map_add' _ _ := Subtype.ext (map_add u _ _)
  map_mul' _ _ := Subtype.ext (map_mul u _ _)

@[simp] theorem regHom_apply (a : A.reg) :
    (u.regHom a : B) = u a := rfl

end Cover.Change

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Different
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tame different bounds

At a finite point, a frame evaluates on branches to give a matrix with
regular entries; when all branches defined, we prove its inverse has entries of order >−1. Similarly
at infinity after the frame weight shift. Orders here are relative to the base
coordinate: multiply by the ramification index in Laurent series.

The key is that the reduction of the evaluation matrix modulo the local
base parameter is injective on **constant** vectors by our frame properties.
Averaging rotations then lets us recognize constant terms of regular vectors,
controlling the inverse matrix.

Multiplying the trace-dual basis by d therefore makes it regular at all
finite points, with a controlled twist at infinity. This forces each weight
to be at most deg d.
We apply the results locally at zero to the cusp algebra, in particular
to show integrality of idempotents against any frame. Then we analyze
differentiation: a primitive whose derivative has at most a simple pole
is regular, in a sense normalized to the punctured line. The resulting
dimension count will give a lower bound on the number of independent periods.

* `Frame.traceDual_some`, `Frame.traceDual_none`,
  `Frame.d_traceDual_W`, `Frame.wt_le`
* `Frame.local_order_iff`, `Frame.branch_order_iff`
* `Cusp.evalBranch`, `Frame.order_cusp_iff`, `Frame.mulMat_idempotent`
* `LaurentSeries.euler` log-parameter derivative
* `Branch.euler_apply`, `d_delta_mem`, `smul_delta_mem_iff`,
  `finrank_W_sub`, `irregularity_le`
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open HahnSeries LaurentSeries

open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {I : Type}

namespace Frame

variable (F : A.Frame I) {x : Option K} {e : ℕ+}

/-- Relative pole at the local point for the given basis vector. -/
def shift (x : Option K) (i : I) : ℤ :=
  match x with
  | some _ => 0
  | none => F.wt i

def localEntry (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (F.shift x i * e) 1 * p.val (F i)

def localDual (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (-(F.shift x i * e)) 1 * p.val (A.traceDual F.toBasis i)

end Frame
open TensorProduct Module
variable {e : ℕ+}

namespace Cusp

def overfield (ι : k →+* K) (e : ℕ+) : k⸨X⸩ →+* K⸨X⸩ :=
  (expand e).toRingHom.comp (mapHom ι)

@[simp] theorem overfield_apply (v : k⸨X⸩) :
    overfield ι e v = expand e (mapHom ι v) := rfl

end Cusp

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Tame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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
variable (L : Line k) {ι : k →+* ℂ}

lemma meromorphicAt_eval {s : ℂ → Sol ι L.R} {a : ℂ}
    (h : MeromorphicAt (fun z => s z L.t) a) (r : L.R) :
    MeromorphicAt (fun z => s z r) a := by
  obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj (Submonoid.powers L.d) r
  have aux (p : k[X]) : MeromorphicAt (fun z => s z (algebraMap k[X] L.R p)) a := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | monomial n c =>
      simp only [L.sol_poly, eval₂_monomial]
      exact (MeromorphicAt.const _ _).mul (h.pow n)
  refine ((aux p).div (aux q)).congr (.of_forall fun z => ?_)
  have : IsUnit (algebraMap k[X] L.R (q : k[X])) := IsLocalization.map_units L.R q
  exact ((eq_div_iff (this.map (s z)).ne_zero).mpr (by rw [← map_mul, he])).symm

end Line

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalRel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurvePolynomial _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.comp_map _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.ofContinuousMap_map _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply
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

theorem Conj.one (x : Sol ι A) : Conj 1 x x := fun _ => rfl

theorem Conj.inv (h : Conj σ x x') : Conj (σ⁻¹) x' x := by
  intro a; rw [← h]; exact σ.symm_apply_apply _

theorem Conj.trans (h : Conj σ x x') (h' : Conj τ x' x'') :
    Conj (τ * σ) x x'' :=
  fun a => (congrArg τ (h a)).trans (h' a)

end Sol
namespace Curves

/-! ## Finite étale algebras -/

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y z : Sol ι A} {x' y' z' : Sol ι' A}

namespace FinEt

variable (B : FinEt k A)

def fiberIso (ι : k →+* ℂ) :
    (Covering.action (B.proj_finCovering ι).covering).Iso (B.action ι) :=
  (Covering.action (B.proj_finCovering ι).covering).renameIso B.fiberEquiv

theorem lc (x y : Sol ι A) (u : B.Fiber x) :
    IsLocallyConstant (fun p : ProPath x y => B.tr p u) :=
  (B.action ι).lc u

theorem proj_point (u : B.Fiber x) : B.proj ι (B.point u) = x :=
  ((B.fiberEquiv x).symm u).property

theorem tr_eq_iff (p : ProPath x y) (u : B.Fiber x) (v : B.Fiber y) :
    B.tr p u = v ↔ ∃ q : ProPath (B.point u) (B.point v),
      q.map (B.proj ι) = p.cast (B.proj_point u) (B.proj_point v) := by
  have := (B.proj_finCovering ι).finite x
  rw [← ((B.fiberIso ι).symm.e y).injective.eq_iff, tr, ← (B.fiberIso ι).symm.proAct,
    Covering.proAct_eq_iff]
  rfl

theorem tr_natural {k₂ A₂ : Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂] (D : FinEt k₂ A₂)
    {ι₂ : k₂ →+* ℂ} (f : C(Sol ι A, Sol ι₂ A₂))
    (φ : A₂ →+* A) (hf : ∀ x a, f x a = x (φ a))
    (ψ : D →+* B) (hψ : ∀ a, ψ (algebraMap A₂ D a) = algebraMap A B (φ a))
    (p : ProPath x y) (u : B.Fiber x) (v : D.Fiber (f x)) (h : ∀ b, v b = u (ψ b)) (b : D) :
    D.tr (p.map f) v b = B.tr p u (ψ b) := by
  let r x (u : B.Fiber x) : D.Fiber (f x) :=
    ⟨u.toRingHom.comp ψ, fun a => by simp [hψ, hf]⟩
  let g : C(Sol ι B, Sol ι₂ D) :=
    ⟨fun a => D.point (r (B.proj ι a) (B.fiberEquiv _ ⟨a,rfl⟩)),
      (Sol.continuous_iff _).mpr fun d => Sol.continuous_apply (ψ d)⟩
  have hg a : D.proj ι₂ (g a) = f (B.proj ι a) := D.proj_point _
  obtain ⟨q,hq⟩ := (B.tr_eq_iff p u _).mp rfl
  rw [show v = r x u from Sol.ext h]
  have e : D.tr (p.map f) (r x u) = r y (B.tr p u) := by
    refine (D.tr_eq_iff ..).mpr ⟨q.map g, ?_⟩
    erw [← ProPath.map_comp, ProPath.map_congr q
      (f := (D.proj ι₂).comp g) (g := f.comp (B.proj ι)) hg, ProPath.map_comp,
      hq, ProPath.map_cast, ProPath.cast_cast]
    rfl
  exact DFunLike.congr_fun e b

theorem tr_comp {B D : FinEt k A} (f : D →ₐ[A] B) (p : ProPath x y) (u : B.Fiber x) :
    D.tr p (u.comp f) = (B.tr p u).comp f := by
  have h := B.tr_natural D (.id _) (.id _) (fun _ _ => rfl) _ (f.commutes) p u
    (u.comp f) (fun _ => rfl)
  rw [ProPath.map_id] at h
  exact Sol.ext h

end FinEt

/-! ## Conjugate profinite paths -/

namespace ProPath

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

end ProPath

end Curves

/-! ## Algebraic endpoints -/

namespace Sol

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' : R →+* ℂ} {x : Sol ι A} {σ : Gal(ℂ/ℚ)}

def Algebraic (x : Sol ι A) : Prop :=
  ∀ a, x a ∈ qbar

theorem algebraic_integral [Algebra.IsIntegral R A]
    (h : ∀ r, ι r ∈ qbar) (x : Sol ι A) : x.Algebraic := by
  let := ι.toAlgebra
  let := (ι.codRestrict qbar h).toAlgebra
  have : IsScalarTower R qbar ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro a
  have : IsIntegral R (x a) :=
    (Algebra.IsIntegral.isIntegral a).map (equivAlgHom x)
  exact mem_algebraicClosure_iff.mpr ((this.tower_top (A := qbar)).isAlgebraic.restrictScalars ℚ)

theorem Algebraic.continuous_conj {X : Type*} [TopologicalSpace X] (hx : x.Algebraic)
    (g : X → Gal(ℂ/ℚ)) (hc : Continuous (galRes ∘ g))
    (h : ∀ t r, g t (ι r) = ι' r) :
    Continuous (fun t => Sol.conj (g t) (h t) x) := by
  refine (continuous_iff _).mpr (fun a => continuous_iff_continuousAt.mpr fun t => ?_)
  refine tendsto_nhds_of_eventually_eq ?_
  let u : qbar := ⟨x a,hx a⟩
  exact ((hc.tendsto t).eventually (eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic u) _)).mono (fun s e => by
      simpa only [Function.comp_apply, coe_galRes, conj_apply] using congrArg Subtype.val e)

end Sol
namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

theorem FinEt.algebraic (B : FinEt k A) (hx : x.Algebraic) (u : B.Fiber x) :
    Sol.Algebraic u :=
  Sol.algebraic_integral hx u

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Injective Surjective)

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m)

/-! ## Morphisms, subobjects, subquotients -/

/-! ## Tensor operations -/

/-- Direct sum. -/
@[simps]
def sum : RSys K I (n ⊕ m) where
  P := glSum (X.P, Y.P)
  T i := glSum (X.T i, Y.T i)

/-! ## Other operations -/

/-! ## Predicates on systems -/

/-! ## Groups, torsors -/

end RSys

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Frame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Groups Matrix Drive

/-- Path frame. -/
structure PathFrame (K : IntermediateField ℚ ℂ) (A : Type)
    [CommRing A] [Algebra K A] (α : Type) where
  x : Sol (RingHom.id K) A
  y : Sol (RingHom.id K) A
  b : PathBasis (Sol (algebraMap K ℂ) A) α
  ω : α → Ω[A⁄K]
  basis : IsFormBasis ω

variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {A : Type} [CommRing A] [Algebra K A] {α : Type}

namespace PathFrame

variable (F : PathFrame K A α)

abbrev xc : Sol (algebraMap K ℂ) A := F.x.extend (algebraMap K ℂ)

abbrev yc : Sol (algebraMap K ℂ) A := F.y.extend (algebraMap K ℂ)

end PathFrame

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalExists
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply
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

namespace Sol

variable {R A B K K' : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing K] [CommRing K']
  [Algebra R A] [Algebra R B] {ι : R →+* K}

def tensorLift (a : Sol ι A) (b : Sol ι B) : Sol ι (A ⊗[R] B) :=
  letI := ι.toAlgebra
  equivAlgHom.symm (Algebra.TensorProduct.lift
    (equivAlgHom a) (equivAlgHom b) (fun _ _ => .all _ _))

@[simp] theorem tensorLift_tmul (a : Sol ι A) (b : Sol ι B) (x : A) (y : B) :
    tensorLift a b (x ⊗ₜ[R] y) = a x * b y := by
  let := ι.toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => .all _ _) _ _

@[simp] theorem tensorLift_comp_left (a : Sol ι A) (b : Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeLeft = a := by
  ext x; simp

@[simp] theorem tensorLift_comp_right (a : Sol ι A) (b : Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeRight = b := by
  ext x; simp

end Sol

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Comonad_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra structures on Godement germs

The Godement comonad operates on algebraic structures. This file gives
instances for rings, modules and some related structures.

Only *germ scalars* get module instances. For constant scalars one may
restrict along the map into germ scalars (not an instance: these can
overlap when constant scalars happen to be a germ type themselves).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site.G

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*} {R : S.pt → Type*}
variable {U : S.Obj} {p : S.pt}

section
variable [∀ q, SMul (R q) (A q)]

@[simp] theorem dup_smul (a : G R p) (b : G A p) :
    (a • b).dup = a.dup • b.dup :=
  dup_map₂ (fun _ => (· • ·)) a b

end

section
variable [∀ q, Inv (A q)]

@[to_additive] instance instInv : Inv (G A p) := ⟨map (fun _ => (·⁻¹))⟩

@[to_additive] theorem global_inv (s : ∀ q, A q) (p : S.pt) :
    global (fun q => (s q)⁻¹) p = (global s p)⁻¹ := rfl

@[to_additive] theorem germ_inv (s : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => (s q y)⁻¹) x = (germ s x)⁻¹ := rfl

@[to_additive (attr := simp)] theorem extract_inv (a : G A p) :
    (a⁻¹).extract = (a.extract)⁻¹ :=
  extract_map (fun _ => (·⁻¹)) a

@[to_additive (attr := simp)] theorem dup_inv (a : G A p) :
    (a⁻¹).dup = (a.dup)⁻¹ :=
  dup_map (fun _ => (·⁻¹)) a

end

@[to_additive] instance instSemigroup [∀ q, Semigroup (A q)] : Semigroup (G A p) where
  mul_assoc a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, mul_assoc]

@[to_additive] instance instCommSemigroup [∀ q, CommSemigroup (A q)] : CommSemigroup (G A p) where
  mul_comm a b := by
    induction a, b using inductionOn₂
    rw [← germ_mul, ← germ_mul]
    exact germ_congr (fun _ _ => mul_comm ..)

section
variable [∀ q, NPow (A q)]

@[to_additive] instance instNPow : NPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩

@[to_additive] theorem global_npow (s : ∀ q, A q) (p : S.pt) (n : ℕ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl

@[to_additive] theorem germ_npow (s : S.Fam A U) (x : S.ptOver U p) (n : ℕ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl

@[to_additive (attr := simp)] theorem extract_npow (a : G A p) (n : ℕ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a

@[to_additive (attr := simp)] theorem dup_npow (a : G A p) (n : ℕ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a

end

section
variable [∀ q, ZPow (A q)]

@[to_additive] instance instZPow : ZPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩

@[to_additive] theorem global_zpow (s : ∀ q, A q) (p : S.pt) (n : ℤ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl

@[to_additive] theorem germ_zpow (s : S.Fam A U) (x : S.ptOver U p) (n : ℤ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl

@[to_additive (attr := simp)] theorem extract_zpow (a : G A p) (n : ℤ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a

@[to_additive (attr := simp)] theorem dup_zpow (a : G A p) (n : ℤ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a

end

@[to_additive] instance instMulOneClass [∀ q, MulOneClass (A q)] : MulOneClass (G A p) where
  one_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp
  mul_one a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp

@[to_additive] instance instMonoid [∀ q, Monoid (A q)] : Monoid (G A p) where
  npow_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_npow, ← germ_one x]
    simp
  npow_succ n a := by
    induction a using inductionOn
    simp [← germ_npow, ← germ_mul, pow_succ]

@[to_additive] instance instCommMonoid [∀ q, CommMonoid (A q)] : CommMonoid (G A p) where

@[to_additive] instance instDivInvMonoid [∀ q, DivInvMonoid (A q)] : DivInvMonoid (G A p) where
  div_eq_mul_inv a b := by
    induction a, b using inductionOn₂
    simp [← germ_div, ← germ_mul, ← germ_inv, div_eq_mul_inv]
  zpow_zero' a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zpow, ← germ_one x]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_zero' _)
  zpow_succ' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_mul]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_succ' ..)
  zpow_neg' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_inv]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_neg' ..)

@[to_additive] instance instGroup [∀ q, Group (A q)] : Group (G A p) where
  inv_mul_cancel a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_inv, ← germ_mul]
    simp

@[to_additive] instance instCommGroup [∀ q, CommGroup (A q)] : CommGroup (G A p) where

section
variable [∀ q, NatCast (A q)]

instance instNatCast : NatCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩

theorem global_natCast (n : ℕ) : global (A := A) (fun q => (n : A q)) p = n := rfl

@[simp] theorem extract_natCast (n : ℕ) : (n : G A p).extract = n := rfl

@[simp] theorem dup_natCast (n : ℕ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p

end

section
variable [∀ q, IntCast (A q)]

instance instIntCast : IntCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩

@[simp] theorem extract_intCast (n : ℤ) : (n : G A p).extract = n := rfl

@[simp] theorem dup_intCast (n : ℤ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p

end

instance instAddMonoidWithOne [∀ q, AddMonoidWithOne (A q)] : AddMonoidWithOne (G A p) where
  natCast_zero := by
    change ((0 : ℕ) : G A p) = 0
    rw [← global_natCast]
    simp
  natCast_succ n := by
    change ((n+1 : ℕ) : G A p) = n + 1
    rw [← global_natCast, ← global_natCast, ← global_one, ← global_add]
    simp

instance instDistrib [∀ q, Distrib (A q)] : Distrib (G A p) where
  left_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, left_distrib]
  right_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, right_distrib]

instance instMulZeroClass [∀ q, MulZeroClass (A q)] : MulZeroClass (G A p) where
  zero_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp
  mul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp

instance instAddCommMonoidWithOne [∀ q, AddCommMonoidWithOne (A q)] : AddCommMonoidWithOne (G A p) where

instance instMulZeroOneClass [∀ q, MulZeroOneClass (A q)] : MulZeroOneClass (G A p) where

instance instNonUnitalNonAssocSemiring [∀ q, NonUnitalNonAssocSemiring (A q)] : NonUnitalNonAssocSemiring (G A p) where

instance instNonAssocSemiring [∀ q, NonAssocSemiring (A q)] : NonAssocSemiring (G A p) where

/-! ## Maps -/

section Monoid
variable [∀ q, MulOneClass (A q)] [∀ q, MulOneClass (B q)]

@[to_additive]
def germMulHom (x : S.ptOver U p) : S.Fam A U →* G A p where
  toFun s := germ s x
  map_one' := germ_one x
  map_mul' _ _ := germ_mul ..

@[to_additive (attr := simp)]
theorem germMulHom_apply (x : S.ptOver U p) (s : S.Fam A U) :
    germMulHom x s = germ s x := rfl

@[to_additive]
def extractMulHom : G A p →* A p where
  toFun := extract
  map_one' := extract_one
  map_mul' := extract_mul

@[to_additive (attr := simp)] theorem extractMulHom_apply (a : G A p) :
    extractMulHom a = a.extract := rfl

@[to_additive]
def dupMulHom : G A p →* G (G A) p where
  toFun := dup
  map_one' := dup_one
  map_mul' := dup_mul

@[to_additive (attr := simp)] theorem dupMulHom_apply (a : G A p) :
    dupMulHom a = a.dup := rfl

@[to_additive]
def mapMulHom (f : ∀ q, A q →* B q) : G A p →* G B p where
  toFun := map (fun q => f q)
  map_one' := by rw [← global_one, map_global]; simp
  map_mul' a b := by
    induction a, b using inductionOn₂
    simp [← germ_mul]

@[to_additive] theorem mapMulHom_apply (f : ∀ q, A q →* B q) (a : G A p) :
    mapMulHom f a = G.map (fun q => f q) a := rfl

@[to_additive (attr := simp)] theorem mapMulHom_germ (f : ∀ q, A q →* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapMulHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl

end Monoid

section Ring
variable [∀ q, Semiring (A q)] [∀ q, Semiring (B q)]

def extractRingHom : G A p →+* A p where
  __ := extractMulHom
  __ := extractAddHom

@[simp] theorem extractRingHom_apply (a : G A p) :
    extractRingHom a = a.extract := rfl

def dupRingHom : G A p →+* G (G A) p where
  __ := dupMulHom
  __ := dupAddHom

@[simp] theorem dupRingHom_apply (a : G A p) :
    dupRingHom a = a.dup := rfl

def mapRingHom (f : ∀ q, A q →+* B q) : G A p →+* G B p where
  __ := mapMulHom (fun q => (f q).toMonoidHom)
  __ := mapAddHom (fun q => (f q).toAddMonoidHom)

@[simp] theorem mapRingHom_germ (f : ∀ q, A q →+* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapRingHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl

end Ring

/-- Module structure for constant scalars. -/
@[implicit_reducible]
def constModule (K : Type*) [Semiring K] [∀ q, AddCommMonoid (A q)] [∀ q, Module K (A q)] :
    Module K (G A p) where
  smul k := map (fun _ a => k • a)
  one_smul a := by change map _ _ = _; simp
  mul_smul k l a := by change map _ _ = map _ (map _ _); rw [map_map]; simp [mul_smul]
  smul_zero k := by change map _ _ = _; rw [← global_zero, map_global]; simp
  smul_add k a b := by
    change map _ _ = map _ _ + map _ _
    induction a, b using inductionOn₂
    simp [← germ_add, smul_add]
  add_smul k l a := by
    change map _ _ = map _ _ + map _ _
    induction a using inductionOn
    simp [← germ_add, add_smul]
  zero_smul a := by
    change map _ _ = _
    induction a using inductionOn with | _ U s x =>
    rw [map_germ, ← germ_zero x]
    simp

/-! ## Additive sheaves -/

end OAI.NumberTheory.Transcendence.Site.G

namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
variable {S : Site} {A : S.pt → Type*} [∀ p, AddCommGroup (A p)]
variable (a : Sheets A)

section
variable [a.Additive]

@[simp] theorem coact_zero (p : S.pt) : a.coact p 0 = 0 :=
  (Additive.zero (a := a) inferInstance).coact p

@[simp] theorem coact_add (p : S.pt) (x y : A p) :
    a.coact p (x + y) = a.coact p x + a.coact p y :=
  (Additive.add (a := a) inferInstance).coact ..

@[simp] theorem coact_neg (p : S.pt) (x : A p) :
    a.coact p (-x) = -a.coact p x :=
  (Additive.neg (a := a) inferInstance).coact ..

def coactAddHom (p : S.pt) : A p →+ G A p where
  toFun := a.coact p
  map_zero' := a.coact_zero p
  map_add' := a.coact_add p

@[simp] theorem coactAddHom_apply (p : S.pt) (x : A p) : a.coactAddHom p x = a.coact p x := rfl

@[simp] theorem coact_sub (p : S.pt) (x y : A p) :
    a.coact p (x - y) = a.coact p x - a.coact p y :=
  map_sub (a.coactAddHom p) x y

end

end OAI.NumberTheory.Transcendence.Sheets
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Comonad_Geom
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Functoriality across sites of the Godement comonad

We construct the maps `gMap` that move germs through a geometric morphism,
and prove compatibility with the comonad structure, coalgebras, base change,
and algebra.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site (G)
open CategoryTheory

@[simp] theorem Sheets.coact_const (S : Site) {X : Type*} (p : S.pt) (x : X) :
    (Sheets.const S X).coact p x = G.global (fun _ => x) p :=
  (Sheets.global_const S x).coact p

@[simp] theorem Site.coact_chart (S : Site) {U : S.Obj} (p : S.pt) (x : S.ptOver U p) :
    (S.chart U).coact p x = G.germ (fun _ y => y) x :=
  (S.chart U).coact_good (S.chart_good_id U) x

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local systems and the finite path groupoid

In the concrete points-and-sheets model of sheaves,
* `Sheets.IsLocal` says that a sheaf is a local system, i.e. locally constant.
* `Sheets.Lisse` requires in addition that the fibers are finite.
* `Site.FPath` uses these finite local systems, giving the profinite fundamental groupoid.

These notions are used both for topological spaces and for small étale sites,
e.g. in the étale–Betti comparison for suitable families over a curve
(moving the reader/writer data in paper 1).
-/

section

noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site.{u}} {A : S.pt → Type*} {B : S.pt → Type*}
  {a : Sheets A} {b : Sheets B}

namespace Sheets

/-- The sheaf is a local system: there are frames on a covering. -/
def IsLocal (a : Sheets A) : Prop :=
  ∀ x, ∃ (U : S.Obj) (_ : S.ptOver U x) (e : ∀ y, S.ptOver U y → (A x ≃ A y)),
    ∀ i, a.Good (fun y v => e y v i)

/-- Finite local system. -/
structure Lisse (a : Sheets A) : Prop where
  isLocal : a.IsLocal
  finite (x : S.pt) : Finite (A x)

theorem IsLocal.of_map (ha : a.IsLocal) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.IsLocal := by
  intro x
  obtain ⟨U, u, t, ht⟩ := ha x
  exact ⟨U, u, fun y v => (e x).symm.trans ((t y v).trans (e y)), fun i => he (ht _)⟩

theorem Lisse.of_map (ha : a.Lisse) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.Lisse where
  isLocal := ha.isLocal.of_map e he
  finite x := have := ha.finite x; Finite.of_equiv _ (e x)

/-- A frame for a sheaf over a chart. -/
structure Frame (a : Sheets A) (U : S.Obj) (I : Type*) where
  equiv (p : S.pt) (x : S.ptOver U p) : I ≃ A p
  good (i : I) : a.Good (fun p x => equiv p x i)

variable {U V : S.Obj} {I : Type*} {J : Type*}

instance instCoeFunFrameForallForallPtOverEquiv : CoeFun (a.Frame U I) (fun _ => ∀ p, S.ptOver U p → (I ≃ A p)) :=
  ⟨Frame.equiv⟩

def Frame.res (e : a.Frame U I) (f : V ⟶ U) : a.Frame V I :=
  ⟨fun p y => e p (S.map f p y), fun i => a.res f (e.good i)⟩

def Frame.relabel (e : a.Frame U I) (f : J ≃ I) : a.Frame U J :=
  ⟨fun p y => f.trans (e p y), fun i => e.good (f i)⟩

theorem IsLocal.frame (ha : a.IsLocal) (p : S.pt) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (e : a.Frame U (A p)), e p x = .refl _ := by
  obtain ⟨U, x, e, he⟩ := ha p
  exact ⟨U, x, Frame.relabel ⟨e, he⟩ (e p x).symm, Equiv.symm_trans_self _⟩

theorem IsLocal.refine_frame (ha : a.IsLocal) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U) (e : a.Frame V (A p)),
      S.map f p y = x ∧ e p y = .refl _ := by
  obtain ⟨W, z, d, hd⟩ := ha.frame p
  obtain ⟨V, y, f, g, hy, rfl⟩ := S.refine_pair x z
  exact ⟨V, y, f, d.res g, hy, hd⟩

theorem IsLocal.of_frames
    (h : ∀ p, ∃ (U : S.Obj) (_ : S.ptOver U p) (I : Type*), Nonempty (a.Frame U I)) :
    a.IsLocal := by
  intro p
  obtain ⟨U, x, I, ⟨e⟩⟩ := h p
  let d := e.relabel (e p x).symm
  exact ⟨U, x, d, d.good⟩

/-- Transport along equivalences of stalks. -/
def reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) : Sheets B where
  Good s := a.Good (fun p x => (e p).symm (s p x))
  res f _ h := a.res f h
  locality h := a.locality h
  exists_good {p} i := by
    obtain ⟨U, x, s, hs, eq⟩ := a.exists_good ((e p).symm i)
    exact ⟨U, x, fun q y => e q (s q y), by simpa, by simp [eq]⟩
  local_eq hs ht _ x eq := by
    obtain ⟨V, y, f, hy, h⟩ := a.local_eq hs ht x (by rw [eq])
    exact ⟨V, y, f, hy, fun q z => (e q).symm.injective (h q z)⟩

theorem map_reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    a.Map (a.reindex e) (fun p => e p) := by
  intro U s hs
  change a.Good (fun p x => (e p).symm (e p (s p x)))
  simpa

theorem map_reindex_symm (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    (a.reindex e).Map a (fun p => (e p).symm) := fun _ _ hs => hs

theorem Lisse.reindex (ha : a.Lisse) (e : ∀ p, A p ≃ B p) : (a.reindex e).Lisse :=
  ha.of_map e (a.map_reindex e)

end Sheets

namespace Site

/-- Fiberwise skeleton test. Avoids universe growth of finite paths. -/
structure FTest (S : Site.{u}) where
  size : S.pt → ℕ
  sheets : Sheets (fun p => Fin (size p))
  isLocal : sheets.IsLocal

abbrev FTest.obj (T : FTest S) (p : S.pt) := Fin (T.size p)

theorem FTest.lisse (T : FTest S) : T.sheets.Lisse :=
  ⟨T.isLocal, fun _ => inferInstance⟩

/-- The profinite path groupoid, using finite local systems.
Extended to any universe of coefficients by `FPath.tr`. -/
structure FPath (S : Site.{u}) (x y : S.pt) where
  test (T : FTest S) : T.obj x ≃ T.obj y
  natural {T R : FTest S} (f : T.sheets.Hom R.sheets) (i : T.obj x) :
    test R (f x i) = f y (test T i)
end Site

namespace Sheets.Lisse

/-- Choose a skeleton test presenting the sheaf. -/
structure Model (a : Sheets A) where
  test : S.FTest
  equiv (p : S.pt) : A p ≃ test.obj p
  to_map : a.Map test.sheets (fun p => equiv p)
  from_map : test.sheets.Map a (fun p => (equiv p).symm)

theorem nonempty_model (ha : a.Lisse) : Nonempty (Model a) := by
  have := ha.finite
  choose n e using fun p => Finite.exists_equiv_fin (A p)
  let e' := fun p => (e p).some
  exact ⟨⟨⟨n, a.reindex e', (ha.reindex e').isLocal⟩, e', a.map_reindex _, a.map_reindex_symm _⟩⟩

def model (ha : a.Lisse) : Model a := ha.nonempty_model.some

end Sheets.Lisse

namespace Site.FPath

variable {x y z w : S.pt}

/-- Transport the fibers of a finite local system. -/
def tr (g : S.FPath x y) (ha : a.Lisse) : A x ≃ A y :=
  (ha.model.equiv x).trans ((g.test ha.model.test).trans (ha.model.equiv y).symm)

theorem tr_map (g : S.FPath x y) (ha : a.Lisse) (hb : b.Lisse)
    {f : ∀ p, A p → B p} (hf : a.Map b f) (i : A x) :
    g.tr hb (f x i) = f y (g.tr ha i) := by
  let f' : ha.model.test.sheets.Hom hb.model.test.sheets :=
    ⟨fun p j => hb.model.equiv p (f p ((ha.model.equiv p).symm j)),
      fun _ _ hs => hb.model.to_map (hf (ha.model.from_map hs))⟩
  apply (hb.model.equiv y).injective
  simpa [tr, f'] using g.natural f' (ha.model.equiv x i)

theorem tr_test (g : S.FPath x y) (T : FTest S) : g.tr T.lisse = g.test T := by
  ext i
  have h := g.natural (T := T) (R := T.lisse.model.test)
    ⟨fun p => T.lisse.model.equiv p, T.lisse.model.to_map⟩ i
  change g.test _ (T.lisse.model.equiv x i) = T.lisse.model.equiv y _ at h
  simp [tr, h]

theorem test_ext {g h : S.FPath x y} (H : ∀ T, g.test T = h.test T) : g = h := by
  cases g; cases h
  congr; exact funext H

@[ext]
theorem ext {g h : S.FPath x y}
    (H : ∀ {A : S.pt → Type} {a : Sheets A} (ha : a.Lisse), g.tr ha = h.tr ha) :
    g = h := test_ext fun T => by simpa only [tr_test] using H T.lisse

protected def refl (x : S.pt) : S.FPath x x := ⟨fun _ => .refl _, fun _ _ => rfl⟩

protected def trans (g : S.FPath x y) (h : S.FPath y z) : S.FPath x z where
  test T := (g.test T).trans (h.test T)
  natural f i := by simp [natural]

protected def symm (g : S.FPath x y) : S.FPath y x where
  test T := (g.test T).symm
  natural f i := by rw [Equiv.symm_apply_eq, natural, Equiv.apply_symm_apply]

@[simp]
theorem tr_refl (x : S.pt) (ha : a.Lisse) : (FPath.refl x).tr ha = .refl _ := by
  ext; simp [tr, FPath.refl]

@[simp]
theorem tr_trans (g : S.FPath x y) (h : S.FPath y z) (ha : a.Lisse) :
    (g.trans h).tr ha = (g.tr ha).trans (h.tr ha) := by
  ext; simp [tr, FPath.trans]

@[simp]
theorem tr_symm (g : S.FPath x y) (ha : a.Lisse) : g.symm.tr ha = (g.tr ha).symm := rfl

@[simp] theorem refl_trans (g : S.FPath x y) : (FPath.refl x).trans g = g := by ext; simp
@[simp] theorem trans_refl (g : S.FPath x y) : g.trans (.refl y) = g := by ext; simp
@[simp] theorem symm_trans (g : S.FPath x y) : g.symm.trans g = .refl y := by ext; simp
@[simp] theorem trans_symm (g : S.FPath x y) : g.trans g.symm = .refl x := by ext; simp
@[simp] theorem symm_symm (g : S.FPath x y) : g.symm.symm = g := rfl

instance instGroup : Group (S.FPath x x) where
  mul g h := h.trans g
  one := .refl x
  inv g := g.symm
  mul_assoc _ _ _ := rfl
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := trans_symm

end Site.FPath

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Near
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.FPath.refl_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_symm _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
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

namespace Site

variable {S : Site} {p : S.pt} {U V : S.Obj}
/-- Predicate holds near a point of a chart. -/
abbrev Near (x : S.ptOver U p) (P : ∀ q, S.ptOver U q → Prop) :=
  ∃ (W : S.Obj) (y : S.ptOver W p) (f : W ⟶ U), S.map f p y = x ∧
    ∀ q z, P q (S.map f q z)

namespace Near

variable {x : S.ptOver U p} {P Q : ∀ q, S.ptOver U q → Prop}

theorem mono (hp : Near x P) (h : ∀ q z, P q z → Q q z) : Near x Q := by
  obtain ⟨_, _, _, e, hp⟩ := hp
  exact ⟨_, _, _, e, fun q z => h _ _ (hp q z)⟩

theorem of_map (f : V ⟶ U) (y : S.ptOver V p)
    (hp : Near y fun q w => P q (S.map f q w)) : Near (S.map f p y) P := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact ⟨W, z, g ≫ f, by simp, by simpa⟩


theorem map (f : V ⟶ U) (y : S.ptOver V p) (hp : Near (S.map f p y) P) :
    Near y (fun q w => P q (S.map f q w)) := by
  obtain ⟨W, z, g, e, h⟩ := hp
  obtain ⟨Z, t, i, j, -, ey, he⟩ := S.refine_square _ _ _ _ e
  exact ⟨Z, t, j, ey, fun q w => by dsimp; rw [← map_comp, ← he, map_comp]; exact h ..⟩

theorem and (hp : Near x P) (hq : Near x Q) : Near x (fun q z => P q z ∧ Q q z) := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact of_map g z ((hq.map g z).mono fun q w hw => ⟨h q w, hw⟩)

end Near
end Site
namespace Sheets

variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}

theorem Good.near_eq {p : S.pt} {x : S.ptOver U p} {s t : S.Fam A U}
    (hs : a.Good s) (ht : a.Good t) (e : s p x = t p x) :
    Site.Near x (fun q z => s q z = t q z) :=
  a.local_eq hs ht x e

/-- Binary product. -/
def prod (a : Sheets A) (b : Sheets B) : Sheets (fun p => A p × B p) where
  Good s := a.Good (fun p x => (s p x).1) ∧ b.Good (fun p x => (s p x).2)
  res f _ h := ⟨h.1.res f, h.2.res f⟩
  locality h := by
    choose V y f e g using h
    exact ⟨a.locality (fun p x => ⟨_, _, _, e p x, (g p x).1⟩),
      b.locality (fun p x => ⟨_, _, _, e p x, (g p x).2⟩)⟩
  exists_good := by
    rintro p ⟨u, v⟩
    obtain ⟨U, x, s, hs, rfl⟩ := a.exists_good u
    obtain ⟨V, y, f, rfl, t, ht, rfl⟩ := b.exists_good_over x v
    exact ⟨V, y, fun q z => (s q (S.map f q z), t q z), ⟨hs.res f, ht⟩, rfl⟩
  local_eq hs ht _ x e :=
    Site.Near.mono ((hs.1.near_eq ht.1 (congrArg Prod.fst e)).and
      (hs.2.near_eq ht.2 (congrArg Prod.snd e))) fun _ _ h => Prod.ext h.1 h.2

theorem map_fst (a : Sheets A) (b : Sheets B) : (a.prod b).Map a (fun _ => Prod.fst) :=
  fun _ _ h => h.1

theorem map_snd (a : Sheets A) (b : Sheets B) : (a.prod b).Map b (fun _ => Prod.snd) :=
  fun _ _ h => h.2

theorem Map₂.uncurry {f : ∀ p, A p → B p → C p} (hf : a.Map₂ b c f) :
    (a.prod b).Map c (fun p x => f p x.1 x.2) := fun _ _ h => hf h.1 h.2

end Sheets

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Operations
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local systems: operations and functoriality

Products, pullbacks, and the induced operations on finite paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site} {U V : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*} {d : ∀ i, Sheets (D i)}
variable {I : Type*} {J : Type*}
variable {R : Site}

namespace Sheets

def Frame.prod (e : a.Frame U I) (f : b.Frame U J) : (a.prod b).Frame U (I × J) where
  equiv p x := (e p x).prodCongr (f p x)
  good ij := ⟨e.good ij.1, f.good ij.2⟩

theorem IsLocal.prod (ha : a.IsLocal) (hb : b.IsLocal) : (a.prod b).IsLocal :=
  of_frames fun p => by
    obtain ⟨U, x, e, -⟩ := ha.frame p
    obtain ⟨V, y, g, f, -⟩ := hb.refine_frame x
    exact ⟨V, y, _, ⟨(e.res g).prod f⟩⟩

theorem Lisse.prod (ha : a.Lisse) (hb : b.Lisse) : (a.prod b).Lisse where
  isLocal := ha.isLocal.prod hb.isLocal
  finite p := have := ha.finite p; have := hb.finite p; inferInstance

end Sheets

namespace Site.FPath

variable {p q : S.pt}
open Sheets

theorem tr_prod (g : S.FPath p q) (ha : a.Lisse) (hb : b.Lisse) :
    g.tr (ha.prod hb) = (g.tr ha).prodCongr (g.tr hb) := by
  ext v : 1
  exact Prod.ext (g.tr_map (ha.prod hb) ha (map_fst a b) v).symm
    (g.tr_map (ha.prod hb) hb (map_snd a b) v).symm

theorem tr_map₂ (g : S.FPath p q) (ha : a.Lisse) (hb : b.Lisse) (hc : c.Lisse)
    {f : ∀ r, A r → B r → C r} (hf : a.Map₂ b c f) (v : A p) (w : B p) :
    g.tr hc (f p v w) = f q (g.tr ha v) (g.tr hb w) := by
  simpa [tr_prod _ ha hb] using g.tr_map (ha.prod hb) hc hf.uncurry (v, w)

variable [∀ p, AddCommGroup (A p)] [hadd : a.Additive] in
def trAdd (g : S.FPath p q) (ha : a.Lisse) : A p ≃+ A q :=
  ⟨g.tr ha, g.tr_map₂ ha ha ha hadd.add⟩

@[simp] theorem trAdd_toEquiv [∀ p, AddCommGroup (A p)] [a.Additive]
    (g : S.FPath p q) (ha : a.Lisse) : (g.trAdd ha).toEquiv = g.tr ha := rfl

end Site.FPath

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Paths
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of finite paths; local realization on frames

Finite paths are choices of equivalences on finite local systems,
subject to naturality constraints. We give them their profinite topology.
The key existence lemma is that frames on sufficiently fine charts can
be realized simultaneously on any finite set of tests by actual paths.
For simplicity we prove the version for a preconnected site.

Hence Galois theory on a preconnected site:
* finite paths exist (`nonempty`);
* monodromy fully faithful (`exists_map`, `map_unique`);
* every continuous finite action realized (`realize`, `realize_tr`);
* separation of closed subgroups by fixed vectors (`mem_closure_of_fixed`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Topology

variable {S : Site} {p q r : S.pt}

namespace Site

namespace FPath

attribute [local instance] OAI.NumberTheory.Transcendence.Site.FPath.instDiscreteTopologyEquivFin
abbrev Space (p q : S.pt) := ∀ t : FTest S, t.obj p ≃ t.obj q


/-- One naturality test. -/
structure Condition (S : Site) where
  a : FTest S
  b : FTest S
  f : a.sheets.Hom b.sheets

namespace Condition

attribute [local instance] OAI.NumberTheory.Transcendence.Site.FPath.instDiscreteTopologyEquivFin
def Holds (c : Condition S) (g : Space p q) : Prop :=
  ∀ i, g c.b (c.f p i) = c.f q (g c.a i)

theorem holds (c : Condition S) (g : S.FPath p q) : c.Holds g.test :=
  g.natural c.f

attribute [local instance] OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpaceEquivFin
theorem closed (c : Condition S) : IsClosed {g : Space p q | c.Holds g} :=
  have h : Continuous (fun g : Space p q => (g c.a, g c.b)) :=
    (continuous_apply _).prodMk (continuous_apply _)
  (isClosed_discrete {z : (c.a.obj p ≃ c.a.obj q) × (c.b.obj p ≃ c.b.obj q) |
    ∀ i, z.2 (c.f p i) = c.f q (z.1 i)}).preimage h

end Condition

theorem mem_range_test (g : Space p q) : g ∈ Set.range test ↔ ∀ c : Condition S, c.Holds g := by
  constructor
  · rintro ⟨h, rfl⟩ c; exact c.holds h
  · intro h
    exact ⟨⟨g, fun {t u} f => h ⟨t, u, f⟩⟩, rfl⟩

attribute [local instance] OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpaceEquivFin
instance instTopologicalSpace : TopologicalSpace (S.FPath p q) :=
  .induced test inferInstance

theorem closedEmbedding_test : IsClosedEmbedding (test : S.FPath p q → _) :=
  ⟨⟨⟨rfl⟩, fun _ _ e => test_ext (congr_fun e)⟩, by
    rw [show Set.range test = {g : Space p q | ∀ c : Condition S, c.Holds g} from
      Set.ext mem_range_test, Set.ofPred_forall]; exact isClosed_iInter Condition.closed⟩

theorem locallyConstant_test (t : FTest S) : IsLocallyConstant (fun g : S.FPath p q => g.test t) :=
  (IsLocallyConstant.iff_continuous _).mpr ((continuous_apply _).comp closedEmbedding_test.continuous)

theorem locallyConstant_tr {A : S.pt → Type*} {a : Sheets A} (ha : a.Lisse) :
    IsLocallyConstant (fun g : S.FPath p q => g.tr ha) :=
  (locallyConstant_test ha.model.test).comp fun e =>
    (ha.model.equiv p).trans (e.trans (ha.model.equiv q).symm)


open Sheets


end FPath
end Site
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_Topos_GermMap
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.FPath.refl_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trAdd_toEquiv _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_symm _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Morphism criterion using sufficiently many germs
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

lemma Sheets.map_of_enough_germs {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A p → B p}
    (h : ∀ p (t : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      s p x = t ∧ a.Good s ∧ b.Good (fun q z => m q (s q z))) :
    a.Map b m := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, t, e, ht, hm⟩ := h p (s p x)
  obtain ⟨W, z, i, j, hi, hj⟩ := S.refine_pair x y
  obtain ⟨W', z', k, hk, he⟩ := a.local_eq (ht.res j) (hs.res i) z (by simpa [hi, hj])
  exact ⟨W', z', k ≫ i, by simp [hk, hi],
    ((hm.res j).res k).congr fun q z => by simp [he]⟩

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Affine
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.instIsCofiltered _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.instSmallCategory _root_.OAI.NumberTheory.Transcendence.OverPoint.instCommRingO _root_.OAI.NumberTheory.Transcendence.OverPoint.instEtaleTransBasis _root_.OAI.NumberTheory.Transcendence.OverPoint.instFlatLocMap _root_.OAI.NumberTheory.Transcendence.OverPoint.instFlatProj _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsIsoSchemeMapLoc _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsIsoSchemeMapLocTo _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOsCenterORingHomOfOs _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOΩRingHomVal _root_.OAI.NumberTheory.Transcendence.OverPoint.instNonemptyAffineBasis _root_.OAI.NumberTheory.Transcendence.OverPoint.instStrictHenselianO _root_.OAI.NumberTheory.Transcendence.OverPoint.instStrictUniqueLiftLocMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.OverPoint.instDirectedSystemIdxBasisRingCoeRingHomStageMap
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.pt.evalΓ_adj _root_.AlgebraicGeometry.Scheme.pt.evalΓ_global _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.adj_toSpecΓ _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.eval_raw _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.eval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.downO_germ _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.germ_appTop _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.support_spanPt _root_.OAI.NumberTheory.Transcendence.OverPoint.center_locPt _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLocTo_id _root_.OAI.NumberTheory.Transcendence.OverPoint.ofStage_stageMap _root_.OAI.NumberTheory.Transcendence.OverPoint.push_locPt _root_.OAI.NumberTheory.Transcendence.OverPoint.push_mapLoc _root_.OAI.NumberTheory.Transcendence.OverPoint.push_mapLocTo _root_.OAI.NumberTheory.Transcendence.OverPoint.spMap_mapO _root_.OAI.NumberTheory.Transcendence.OverPoint.spMap_stageMap _root_.OAI.NumberTheory.Transcendence.OverPoint.span_locLift _root_.OAI.NumberTheory.Transcendence.OverPoint.span_proj _root_.OAI.NumberTheory.Transcendence.OverPoint.support_locPoint _root_.OAI.NumberTheory.Transcendence.OverPoint.val_mapO _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ofPt _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lisse sheaves on the small étale site

Here we represent finite local systems over a connected affine scheme by
finite étale algebras (`Sheets.Lisse.represent`); conversely every finite
étale algebra gives a finite local system (`EtSite.lisse_sol`). We develop
the notation for affine charts (`EtSite.affine`) and frames thereon.

For the related full faithfulness / Yoneda statements see also the APIs
on the étale site (`OAI.NumberTheory.Transcendence.Deep.Et`).

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry TensorProduct

variable {X : Scheme.{0}}
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

namespace OverPoint

variable (x : (Sp R).GeomPt)

theorem rv_push (f : S →+* R) :
    (x.push (Sp.map f)).rv = x.rv.comp f := by
  apply Function.LeftInverse.injective Sp.pre_map
  simp [Sp.map_comp]

/-- underlying prime ideal. -/
def ps : PrimeSpectrum R := x.center

end OverPoint

open OverPoint

namespace OverPoint

variable [Algebra R S]

def liftSol (x : (Sp R).GeomPt) :
    x.Lift (Sp.map (algebraMap R S)) ≃ Sol x.rv S where
  toFun t := ⟨t.up.rv, fun r => by
    have h : t.up.rv.comp (algebraMap R S) = x.rv := by
      apply Function.LeftInverse.injective Sp.pre_map
      rw [Sp.map_comp, map_rv, map_rv]
      exact t.fac
    exact DFunLike.congr_fun h r⟩
  invFun u := ⟨Sp.map u.toRingHom, by
    have h : u.toRingHom.comp (algebraMap R S) = x.rv := RingHom.ext u.commutes
    rw [← Sp.map_comp, h, map_rv]⟩
  left_inv t := Lift.ext t.up.map_rv
  right_inv u := Sol.ext (by have := DFunLike.congr_fun (Sp.pre_map u.toRingHom); exact this)

end OverPoint

variable {I : Type} [Finite I] {D : I → Type} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]

namespace Sol

variable {K : Type*} [CommRing K] [IsDomain K] {σ : R →+* K}

theorem pi_bijective : Function.Bijective
    (fun p : (i : I) × Sol σ (D i) => p.2.comp (Pi.evalAlgHom R D p.1)) := by
  classical
  constructor
  · rintro ⟨i, u⟩ ⟨j, v⟩ h
    have h' (a : ∀ i, D i) : u (a i) = v (a j) := by
      have := DFunLike.congr_fun h a; exact this
    obtain rfl : i = j := by
      by_contra! ne
      simpa [ne.symm] using h' (Pi.single i 1)
    congr
    ext a
    simpa using h' (Pi.single i a)
  · intro u
    obtain ⟨i, q, h⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq ⟨RingHom.ker u.toRingHom,
      RingHom.ker_isPrime _⟩
    let f := Pi.evalRingHom D i
    have ker : RingHom.ker f ≤ RingHom.ker u.toRingHom := by
      rw [← show q.asIdeal.comap f = RingHom.ker u.toRingHom from congrArg PrimeSpectrum.asIdeal h]
      apply Ideal.ker_le_comap
    let g := f.liftOfSurjective (Function.surjective_eval _) ⟨_, ker⟩
    have hg (a : ∀ i, D i) : g (a i) = u a := by
      have hh : g.comp f = u.toRingHom := RingHom.liftOfSurjective_comp ..
      have := DFunLike.congr_fun hh a; exact this
    exact ⟨⟨i, g, fun r => (hg (algebraMap R _ r)).trans (u.commutes r)⟩, Sol.ext hg⟩

def ofPi : (Σ i, Sol σ (D i)) ≃ Sol σ (∀ i, D i) :=
  Equiv.ofBijective _ pi_bijective

@[simp]
theorem ofPi_symm_eval (i : I) (u : Sol σ (D i)) :
    ofPi.symm (u.comp (Pi.evalAlgHom R D i)) = ⟨i, u⟩ :=
  ofPi.symm_apply_apply ⟨i, u⟩

end Sol

namespace EtSite

variable [Algebra R S]

variable [Algebra.Etale R S]

variable [Algebra R A] [Algebra R B] [Algebra.Etale R A] [Algebra.Etale R B]

def affineMap (f : A →ₐ[R] B) : affine R B ⟶ affine R A :=
  ⟨Sp.map f.toRingHom, by
    change Sp.map f.toRingHom ≫ Sp.map (algebraMap R A) = Sp.map (algebraMap R B)
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext f.commutes)⟩

theorem liftSol_res {x : (Sp R).GeomPt} (u : x.Lift (affine R B).hom) (f : A →ₐ[R] B) :
    x.liftSol (u.res (affineMap f)) = (x.liftSol u).comp f := by
  have := DFunLike.congr_fun (u.up.rv_push f.toRingHom)
  exact Sol.ext this

attribute [local instance] sp_etale

theorem hasSol [Module.FaithfullyFlat R S] (x : (Sp R).GeomPt) : Nonempty (Sol x.rv S) :=
  ((x.nonempty_lift_iff (affine R S).hom).mpr
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := S) x.ps)).map x.liftSol

end EtSite

namespace Sheets

open EtSite
attribute [local instance] sp_etale

variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
variable [Algebra R S] [Algebra.Etale R S] [Algebra R A] [Algebra.Etale R A]

/-- A section on an affine chart. -/
def AffGood (a : Sheets M) (s : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x) : Prop :=
  a.Good (U := affine R S) (fun x t => s x (x.liftSol t))

variable {s t : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x}

theorem AffGood.res (hs : a.AffGood s) (f : S →ₐ[R] A) :
    a.AffGood (fun x u => s x (u.comp f)) :=
  (Good.res hs (affineMap f)).congr fun _ _ => congrArg _ (liftSol_res _ _)

variable [∀ i, Algebra.Etale R (D i)]

structure AffFrame (a : Sheets M) (S : Type) [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (J : Type*) where
  equiv (x : (Sp R).GeomPt) (u : Sol x.rv S) : J ≃ M x
  good (i : J) : a.AffGood (fun x u => equiv x u i)

variable {J : Type*}

instance instCoeFunAffFrameForallForallSolEquiv : CoeFun (a.AffFrame S J) (fun _ => ∀ x, Sol x.rv S → (J ≃ M x)) :=
  ⟨AffFrame.equiv⟩

def AffFrame.frame (f : a.AffFrame S J) : a.Frame (affine R S) J :=
  ⟨fun x u => f x (x.liftSol u), f.good⟩

variable [Module.FaithfullyFlat R S]

theorem AffFrame.lisse [Finite J] (f : a.AffFrame S J) : a.Lisse where
  isLocal := .of_frames (fun x => ⟨_, x.liftSol.symm (hasSol x).some, _, ⟨f.frame⟩⟩)
  finite x := Finite.of_equiv J (f x (hasSol x).some)

end Sheets

namespace EtSite

/-- Sheaf represented by an étale algebra. -/
def sol (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A] :
    Sheets (S := EtSite (Sp R)) (fun x => Sol x.rv A) :=
  ((EtSite (Sp R)).chart (affine R A)).reindex (fun x => x.liftSol)

variable [Algebra R A] [Algebra.Etale R A] [Algebra R S] [Algebra.Etale R S]

theorem affGood_sol : (sol R A).AffGood (fun _ u => u) :=
  (Sheets.map_reindex ..).good

theorem map_sol_iff {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
    {f : ∀ x : (Sp R).GeomPt, Sol x.rv A → M x} :
    (sol R A).Map a f ↔ a.AffGood f := by
  refine ⟨fun h => h affGood_sol, fun h => ?_⟩
  exact Sheets.map_of_enough_germs fun x u => ⟨_, x.liftSol.symm u, _, by simp, affGood_sol, h⟩

theorem map_sol_comp (f : A →ₐ[R] S) :
    (sol R S).Map (sol R A) (fun _ u => u.comp f) :=
  map_sol_iff.mpr (affGood_sol.res f)

end EtSite
namespace EtSite

variable [Algebra R A] [Algebra R S]
variable {K : Type*} [CommRing K] {σ τ : R →+* K}

/-- Change base map by definitional action on points. -/
def solCast (h : σ = τ) : Sol σ A ≃ Sol τ A where
  toFun x := x.ofEq h
  invFun x := x.ofEq h.symm
  left_inv _ := rfl
  right_inv _ := rfl

def solEquiv (e : A ≃ₐ[R] S) : Sol σ S ≃ Sol σ A where
  toFun x := x.comp e.toAlgHom
  invFun x := x.comp e.symm.toAlgHom
  left_inv _ := Sol.ext (by simp)
  right_inv _ := Sol.ext (by simp)

def solPi [IsDomain K] : I ≃ Sol σ (I → R) :=
  Equiv.trans (β := Σ _i : I, Sol σ R)
    { toFun i := ⟨i, σ, fun _ => rfl⟩
      invFun := Sigma.fst
      left_inv _ := rfl
      right_inv := by rintro ⟨i, u⟩; exact congrArg (Sigma.mk i) (Sol.ext fun r => (u.commutes r).symm) }
    Sol.ofPi

def ofSplit [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) (u : Sol σ S) :
    I ≃ Sol σ A :=
  ((solPi (σ := u.toRingHom)).trans (solEquiv e)).trans
    (Sol.tensorEquiv.trans (solCast (RingHom.ext u.commutes)))

variable [Algebra.Etale R A] [Algebra.Etale R S]

def splitFrame (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) :
    (sol R A).AffFrame S I where
  equiv _ u := ofSplit e u
  good i :=
    affGood_sol.res <|
      (Pi.evalAlgHom R (fun _ => S) i).comp <|
        (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight

theorem lisse_sol [Module.Finite R A] [ConnectedSpace (PrimeSpectrum R)] :
    (sol R A).Lisse := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation R A
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have h : Module.rankAtStalk (R := R) A = (Module.rankAtStalk A p : ℕ) := by
    ext q; simp only [Pi.natCast_apply, Nat.cast_id]
    exact Module.isLocallyConstant_rankAtStalk.apply_eq_of_preconnectedSpace q p
  obtain ⟨S, _, _, _, _, _, h⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale h
  obtain ⟨_, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun S (S ⊗[R] A)
  exact (splitFrame e).lisse

end EtSite

end OAI.NumberTheory.Transcendence
end
end

/-!
### Descending the representing algebra

Look at the étale equivalence relation on a single affine chart D
presenting the sheaf. Represent it by the diagonal idempotent
E ∈ D ⊗ D. The descended algebra is the equalizer B ⊆ D.

Compute after base change to an affine frame S (faithfully flat).
This gives a finite family of maps dᵢ : D → S; restrict to B and
show this splits B after extending scalars to S. Indeed we get
point mass functions by evaluating E at these sections in the first
slot. These lie in S ⊗ B because flat tensor preserves equalizers.

See `Lisse.represent` for the resulting theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Sheets

open AlgebraicGeometry TensorProduct EtSite
open scoped Classical

variable {R S D : Type} [CommRing R] [CommRing S] [CommRing D]
variable [Algebra R S] [Algebra R D]
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}

namespace Descend

open Algebra.TensorProduct (includeLeft includeRight)

local notation "l" => (includeLeft : D →ₐ[R] D ⊗[R] D)
local notation "r" => (includeRight : D →ₐ[R] D ⊗[R] D)

structure Witness (τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x) where
  E : D ⊗[R] D
  idem : IsIdempotentElem E
  detect (x : (Sp R).GeomPt) (u : Sol x.rv (D ⊗[R] D)) :
    u E = if τ x (u.comp l) = τ x (u.comp r) then 1 else 0

  O : Type
  [ring : CommRing O]
  [algebra : Algebra R O]
  p : D →ₐ[R] O
  q : D →ₐ[R] O
  related (x : (Sp R).GeomPt) (u : Sol x.rv O) : τ x (u.comp p) = τ x (u.comp q)
  comm (z : D) (hz : p z = q z) : E * l z = E * r z

namespace Witness

attribute [instance] ring algebra

end Witness

end Descend

end OAI.NumberTheory.Transcendence.Sheets
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_EtGalois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.eval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ofPt _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Étale Galois theory

Combining the abstract Galois theory of finite local systems with
their representability by finite étale covers on an affine scheme.
We also show a criterion for a finite étale algebra over the generic
fiber to extend to the base. As an application treated here, transport of
roots of units. Others (§§F,B,T): realizing packets with idempotent
markers on the measurement curve.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry TensorProduct
open OverPoint

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

namespace EtSite

abbrev spMap (σ : R →+* S) := map (Sp.map σ)

variable {σ : R →+* S} [Algebra R A]

/-- The fiber of a section. -/
def ev (x : (Sp S).GeomPt) (s : Sol σ A) : Sol (spMap σ x).rv A :=
  (s.map x.rv).ofEq (x.rv_push σ).symm

@[simp] theorem ev_apply (x : (Sp S).GeomPt) (s : Sol σ A) (a) :
    ev x s a = x.rv (s a) := rfl

attribute [local instance] sp_etale

variable [Algebra.Etale R A]

variable [Algebra R B]

/-- Generic section. -/
def self (R B : Type) [CommRing R] [CommRing B] [Algebra R B] : Sol (algebraMap R B) B :=
  ⟨RingHom.id _, fun _ => rfl⟩

@[elab_as_elim]
theorem sol_induction {motive : ∀ x : (Sp R).GeomPt, Sol x.rv B → Prop}
    (taut : ∀ y, motive _ (ev y (self R B))) (x : (Sp R).GeomPt) (u : Sol x.rv B) :
    motive x u := by
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact taut y

end EtSite

namespace EtSite

variable [Algebra R A]

/-- A square with A → B, over σ : R → S, pulls back affine solutions. -/
def res [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) : Sol (spMap σ x).rv A :=
  (f.map u.toRingHom).ofEq (Eq.trans
    (RingHom.ext fun r => u.commutes (σ r)) (x.rv_push σ).symm)

@[simp]
theorem res_apply [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) (a) :
    res f x u a = u (f a) := rfl

variable [Algebra R S]

def tensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra R S]
    (x : (Sp S).GeomPt) :
    Sol x.rv (S ⊗[R] A) ≃ Sol (spMap (algebraMap R S) x).rv A :=
  Sol.tensorEquiv.trans (solCast (x.rv_push _).symm)

@[simp] theorem tensor_apply (x : (Sp S).GeomPt) (u : Sol x.rv (S ⊗[R] A)) (a : A) :
    tensor R A x u a = u (1 ⊗ₜ a) := rfl

end EtSite

abbrev EtPath {X : Scheme.{0}} (x y : X.GeomPt) := (EtSite X).FPath x y

namespace Site.FPath

open EtSite

variable [ConnectedSpace (PrimeSpectrum R)]
variable {x y z : (EtSite (Sp R)).pt} {u v : (EtSite (Sp S)).pt} {σ : R →+* S}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

/-- Monodromy on geometric solutions. -/
def trSol (g : EtPath x y) : Sol x.rv A ≃ Sol y.rv A :=
  g.tr lisse_sol

theorem locallyConstant_trSol :
    IsLocallyConstant (fun g : EtPath x y => g.trSol (A := A)) :=
  locallyConstant_tr lisse_sol

@[simp] theorem trSol_refl : (.refl x : EtPath x x).trSol (A := A) = .refl _ :=
  tr_refl _ lisse_sol

@[simp]
theorem trSol_trans (g : EtPath x y) (k : EtPath y z) :
    (g.trans k).trSol (A := A) = g.trSol.trans k.trSol :=
  tr_trans _ _ lisse_sol

@[simp] theorem trSol_symm (g : EtPath x y) :
    g.symm.trSol (A := A) = g.trSol.symm :=
  tr_symm _ lisse_sol

theorem trSol_comp [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (g : EtPath x y) (s : Sol x.rv A) (f : B →ₐ[R] A) :
    g.trSol (s.comp f) = (g.trSol s).comp f :=
  g.tr_map lisse_sol lisse_sol (map_sol_comp f) s

end Site.FPath

/-- Kummer equation X^n = t for invertible n and t. -/
@[ext]
structure EtRoot (R : Type) [CommRing R] where
  n : ℕ
  ne : n ≠ 0
  t : R
  t_unit : IsUnit t
  n_unit : IsUnit (n : R)

namespace EtRoot

open Polynomial EtSite

variable (P : EtRoot R)

def poly : R[X] := X ^ P.n - C P.t

abbrev Alg := AdjoinRoot P.poly

def root : P.Alg := AdjoinRoot.root P.poly

def lift (σ : R →+* S) (a : S) (h : a ^ P.n = σ P.t) : Sol σ P.Alg :=
  ⟨AdjoinRoot.lift σ a (by simp [poly, h]), fun _ => AdjoinRoot.lift_of ..⟩

@[simp] theorem lift_root (σ : R →+* S) (a : S) (h) : P.lift σ a h P.root = a :=
  AdjoinRoot.lift_root (h := by simp [poly, h]) ..

end EtRoot

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_ArithmeticBridge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic monodromy via idempotents

A pair, consisting of a geometric profinite loop and a Galois element, acts on
the fibers at a rational point of all finite étale covers. We compare these pairs
to étale paths in the site's Galois formalism. The two actions have the same orbits
on single fibers, detected by idempotents. Thus by tensor and compactness they
realize exactly the same families of permutations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge

open Set Function Topology
open scoped TensorProduct

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {ι : k →+* ℂ}

variable (x : Sol ι A)

/-- Natural families of permutations on all finite étale fibers parametrized
by a space `G`. -/
structure Actions (G : Type*) [TopologicalSpace G] where
  act (B : FinEt k A) : G → Equiv.Perm (B.Fiber x)
  lc (B) (u) : IsLocallyConstant (fun g => act B g u)
  natural {B D} (f : D.carrier →ₐ[A] B.carrier) (g : G) (u : B.Fiber x) :
    act D g (u.comp f) = (act B g u).comp f

namespace Actions

variable {x} {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    (r : Actions x G)

def Complete : Prop :=
  ∀ (B : FinEt k A) (u v : B.Fiber x),
    (∀ a, IsIdempotentElem a → u a = v a) → ∃ g : G, r.act B g u = v

end Actions

section Et

abbrev point := OverPoint.ofRing x.toRingHom
abbrev Γ := EtPath (point x) (point x)
def cmp (B : FinEt k A) : Sol (point x).rv B ≃ B.Fiber x :=
  EtSite.solCast (OverPoint.rv_ofRing _)

variable [ConnectedSpace (PrimeSpectrum A)]

open Site.FPath

def perm (B : FinEt k A) : Γ x →* Equiv.Perm (B.Fiber x) :=
  MonoidHom.mk' (fun g => (cmp x B).symm.trans (g.trSol.trans (cmp x B))) (by
    intro g h
    change (cmp x B).symm.trans ((h.trans g).trSol.trans _) = _
    rw [trSol_trans]
    ext; rfl)

lemma lc_perm (B : FinEt k A) : IsLocallyConstant (perm x B) :=
  locallyConstant_trSol.comp
    (fun e => (cmp x B).symm.trans (e.trans (cmp x B)))

def et : Actions x (Γ x) where
  act B := perm x B
  lc B u := (lc_perm x B).comp (fun e => e u)
  natural {B D} f g u := congrArg (cmp x D) (trSol_comp g ((cmp x B).symm u) f)

end Et

section Pairs

/-- Arithmetic/Betti pair, acting via σ first then p. -/
structure Pair where
  σ : Gal(ℂ/ℚ)
  fix : Sol.Conj σ x x
  p : ProPath x x

namespace Pair

variable {x}

def key (g : Pair x) : GQ × ProPath x x := (galRes g.σ, g.p)

instance instTopologicalSpace : TopologicalSpace (Pair x) := .induced key inferInstance

lemma inducing : IsInducing (key (x:=x)) := ⟨rfl⟩

lemma continuous_p : Continuous (p (x:=x)) := inducing.continuous.snd
lemma continuous_σ : Continuous (galRes ∘ σ (x:=x)) := inducing.continuous.fst

def move (g : Pair x) (B : FinEt k A) : Equiv.Perm (B.Fiber x) :=
  (Sol.conj g.σ g.fix).trans (B.tr g.p)

def family (hx : x.Algebraic) : Actions x (Pair x) where
  act B g := g.move B
  lc B u := by
    have c := (B.algebraic hx u).continuous_conj σ continuous_σ (fun g => g.fix)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have j : ∀ᶠ g' in 𝓝 g, Sol.conj g'.σ g'.fix u = Sol.conj g.σ g.fix u :=
      c.tendsto g ((isOpen_discrete {Sol.conj g.σ g.fix u}).mem_nhds rfl)
    filter_upwards [j,
      (continuous_p.tendsto g).eventually ((IsLocallyConstant.iff_eventually_eq _).mp
        (B.lc _ _ (Sol.conj g.σ g.fix u)) g.p)]
      with g' h h'
    change B.tr g'.p (Sol.conj g'.σ g'.fix u) = _
    rw [h]
    exact h'
  natural f g u := FinEt.tr_comp f g.p (Sol.conj g.σ g.fix u)

variable [ProGalois] [SmoothCurve k A]

def mul (g h : Pair x) : Pair x :=
  ⟨g.σ*h.σ, h.fix.trans g.fix, (ProPath.gal g.σ g.fix g.fix h.p).trans g.p⟩

end Pair

variable [ConnectedSpace (PrimeSpectrum A)] {x}

def Match (g : Pair x) (γ : Γ x) : Prop := ∀ B, g.move B = perm x B γ

end Pairs

end OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_TopSite_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.refl_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trAdd_toEquiv _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_symm _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The site of opens of a topological space
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace

/-- Site of opens; take all classical points. -/
abbrev TopSite (X : Type) [TopologicalSpace X] : Site where
  Obj := Opens X
  pt := X
  ptOver U x := PLift (x ∈ U)
  map f _ hx := ⟨f.le hx.down⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  inhabited _ := ⟨⊤, ⟨⟨trivial⟩⟩⟩
  refine_pair {_ U V} h k :=
    ⟨U ⊓ V, ⟨h.down, k.down⟩, inf_le_left.hom, inf_le_right.hom, rfl, rfl⟩
  refine_eq _ _ _ h _ := ⟨_, h, 𝟙 _, rfl, rfl⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Map to topological site induced by a continuous map. -/
abbrev TopSite.map (f : C(X, Y)) : Geom (TopSite X) (TopSite Y) where
  pt := f
  «over» U :=
    { Good := fun _ => True
      res := fun _ _ _ => trivial
      locality := fun _ => trivial
      exists_good := fun h => ⟨Opens.comap f U, h, fun _ h' => h', trivial, rfl⟩
      local_eq := fun _ _ _ h _ => ⟨_, h, 𝟙 _, rfl, fun _ _ => Subsingleton.elim _ _⟩ }
  map _ _ _ _ := trivial

@[simp]
theorem TopSite.map_pt (f : C(X, Y)) : (TopSite.map f).pt = (f : X → Y) := rfl

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_TopSite_Reg
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local API for sheaves on a space

For sheaves with nonempty stalks (e.g. sheaves of groups), it's convenient
to work with total dependent functions `s` and a predicate `RegAt x s`
saying it is regular at a point, i.e., restricts to a section near `x`.

* `TopSheets A`: short for `Sheets (S := TopSite X) A`
* `Sheets.RegAt`, `Sheets.RegOn`
* `SheetGerms`: data of sheets specified via regularity predicate
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {A : X → Type*} {B : X → Type*} {D : X → Type*}

abbrev TopSheets (A : X → Type*) := Sheets (S := TopSite X) A

namespace Sheets

/-- The family `s` defines a section in a neighborhood of `x`. -/
def RegAt (a : TopSheets A) (x : X) (s : ∀ y, A y) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ a.Good (U := U) (fun y _ => s y)

/-- The family `s` is regular at every point of `W` (equivalently in an
unspecified open neighborhood of `W`). Note this is not the same as restricting
to `W`, if `W` isn't open. -/
def RegOn (a : TopSheets A) (W : Set X) (s : ∀ y, A y) : Prop :=
  ∀ ⦃x⦄, x ∈ W → a.RegAt x s

variable {a : TopSheets A} {b : TopSheets B} {d : TopSheets D}
variable {x : X} {U V : Opens X} {W W' : Set X}
variable {s t : ∀ y, A y}

theorem RegOn.good (h : a.RegOn U s) : a.Good (U := U) (fun y _ => s y) := by
  refine a.locality fun p hp => ?_
  obtain ⟨V, hx, hV⟩ := h hp.down
  exact ⟨U ⊓ V, ⟨hp.down, hx⟩, inf_le_left.hom, rfl, a.res inf_le_right.hom hV⟩

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_TopSite_Local
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.FPath.refl_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trAdd_toEquiv _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_symm _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local API for inverse image, sections, constant sheaves
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace Sheets

section Pull

variable {A : X → Type*} {B : Y → Type*} {a : TopSheets A} {b : TopSheets B}
variable {x : X} {U : Opens Y}

variable (f : C(X, Y))

theorem Good.pull {s : (TopSite Y).Fam B U} (h : b.Good s) :
    ((TopSite.map f).pullSheets b).Good (U := Opens.comap f U) (fun x hx => s (f x) hx) :=
  (TopSite.map f).pull_good (D := Opens.comap f U) (U := U) (u := fun _ h => h) trivial h

def Hom.pullOpen (s : b.Sec U) : ((TopSite.map f).pullSheets b).Sec (Opens.comap f U) :=
  mkSec _ _ (s.good.pull f)

@[simp]
theorem Hom.pullOpen_app (s : b.Sec U) (x : X) (h) :
    s.pullOpen f x h = s (f x) h := rfl

end Pull

section Good

variable {A : X → Type*} {a : TopSheets A} {x : X} {U V : Opens X}
variable {s : (TopSite X).Fam A U} {t : (TopSite X).Fam A V}

theorem Good.eventuallyEq (hs : a.Good s) (ht : a.Good t)
    {hx kx} (h : s x hx = t x kx) :
    ∀ᶠ y in 𝓝 x, ∀ hy ky, s y hy = t y ky := by
  let i : U ⊓ V ⟶ U := inf_le_left.hom
  let j : U ⊓ V ⟶ V := inf_le_right.hom
  obtain ⟨_, hz, _, -, hW⟩ := a.local_eq (hs.res i) (ht.res j)
    (p := x) ⟨hx.down, kx.down⟩ h
  exact (TopSite.eventually_mem hz.down).mono fun y hy _ _ => hW y ⟨hy⟩

theorem Good.isOpen_eq (hs : a.Good s) (ht : a.Good t) :
    IsOpen {x | ∃ hx kx, s x hx = t x kx} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, kx, h⟩
  filter_upwards [TopSite.eventually_mem hx.down, TopSite.eventually_mem kx.down,
    hs.eventuallyEq ht h] with y hy ky eq
  exact ⟨⟨hy⟩, ⟨ky⟩, eq _ _⟩

theorem good_of_isOpen_eq
    (h : ∀ (V : Opens X) (t : (TopSite X).Fam A V), a.Good t →
      IsOpen {x | ∃ hx kx, s x hx = t x kx}) :
    a.Good s := by
  refine a.locality fun x hx => ?_
  obtain ⟨V, kx, t, ht, e⟩ := a.exists_good (s x hx)
  let W : Opens X := ⟨_, h V t ht⟩
  have i : W ≤ U := by rintro _ ⟨hy, -⟩; exact hy.down
  have j : W ≤ V := by rintro _ ⟨_, ky, -⟩; exact ky.down
  refine ⟨W, ⟨hx, kx, e.symm⟩, i.hom, rfl, (ht.res j.hom).congr fun y hy => ?_⟩
  obtain ⟨hy', ky, e'⟩ := hy.down
  exact e'.symm

/-- Reflection of the section property along `f` inducing the final
topology on `U`. -/
theorem good_of_pull (f : C(Y, X))
    (hf : ∀ W : Set X, W ⊆ U → IsOpen (f ⁻¹' W) → IsOpen W)
    (h : ((TopSite.map f).pullSheets a).Good (U := Opens.comap f U)
      (fun y hy => s (f y) hy)) :
    a.Good s := by
  refine good_of_isOpen_eq fun V t ht => hf _ (fun _ h => ?_) ?_
  · obtain ⟨hy, -⟩ := h
    exact hy.down
  exact h.isOpen_eq (ht.pull f)

end Good

end Sheets

namespace TopSite

abbrev subtype (W : Set X) := map (val W)

end TopSite

namespace Sheets

section Subtype

variable {A : X → Type*} {a : TopSheets A} {U : Opens X}

/-- Restriction to a subspace. -/
abbrev onSet (a : TopSheets A) (W : Set X) : TopSheets (fun x : W => A x) :=
  (TopSite.subtype W).pullSheets a

theorem good_iff_global_onSet {s : (TopSite X).Fam A U} :
    a.Good s ↔ (a.onSet U).Global (fun x => s x ⟨x.property⟩) := by
  constructor
  · intro hs V
    have h : V ≤ Opens.comap (TopSite.val U) U := fun x _ => x.property
    exact (hs.pull (TopSite.val U)).res h.hom
  · intro hs
    refine good_of_pull (TopSite.val U) ?_ (hs _)
    intro W hW ho
    have e : Subtype.val '' ((TopSite.val U) ⁻¹' W) = W :=
      Set.image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hW)
    exact e ▸ U.isOpen.isOpenMap_subtype_val _ ho

def secEquivOnSet (a : TopSheets A) (U : Opens X) : a.Sec U ≃ (a.onSet U).Sections where
  toFun s := mkGlobal _ _ (good_iff_global_onSet.mp s.good)
  invFun t := mkSec _ (fun x hx => t ⟨x, hx.down⟩ ()) (good_iff_global_onSet.mpr t.isGlobal)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem secEquivOnSet_app (s : a.Sec U) (x : U) :
    a.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl

@[simp]
theorem secEquivOnSet_symm_app (s : (a.onSet U).Sections) (x hx) :
    (a.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl

end Subtype

section Extension

variable {A : X → Type*} {a : TopSheets A} {U : Opens X}

/-- Create a section from a family regular on an open set. -/
def RegOn.sec {s : ∀ x, A x} (h : a.RegOn U s) : a.Sec U := mkSec _ _ h.good

@[simp] theorem RegOn.sec_app {s : ∀ x, A x} (h : a.RegOn U s) (x hx) :
    h.sec x hx = s x := rfl

namespace Hom

variable [∀ x, Zero (A x)] (s : a.Sec U)

open Classical in
/-- Extend a section as a family on the whole space, by zero (of course, not
necessarily regular outside its domain). -/
def extend (x : X) : A x :=
  if h : x ∈ U then s x ⟨h⟩ else 0

@[simp]
theorem extend_of_mem {x : X} (h : x ∈ U) : s.extend x = s x ⟨h⟩ :=
  dite_eq_left h

@[simp]
theorem extend_of_notMem {x : X} (h : x ∉ U) : s.extend x = 0 :=
  dite_eq_right h

end Hom

section

variable [∀ x, AddCommGroup (A x)] [a.Additive]

@[simp]
theorem Hom.extend_zero : (0 : a.Sec U).extend = 0 := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx]
    rfl
  · exact extend_of_notMem _ hx

@[simp]
theorem Hom.extend_add (s t : a.Sec U) : (s + t).extend = s.extend + t.extend := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx, Pi.add_apply, extend_of_mem _ hx, extend_of_mem _ hx]
    rfl
  · simp [hx]

def extendAddHom (a : TopSheets A) [a.Additive] (U : Opens X) :
    a.Sec U →+ ∀ x, A x where
  toFun := Hom.extend
  map_zero' := Hom.extend_zero
  map_add' := Hom.extend_add

@[simp] theorem extendAddHom_apply (s : a.Sec U) : a.extendAddHom U s = s.extend := rfl

end

end Extension

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_TopSite_Total
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Total space of a sheaf

For `a : TopSheets A`, we give the total space of the family `A` its
étalé-space topology and set up the dictionary between sheaves and local
homeomorphisms:

* `a.Total` projected to the base by `Sheets.Total.base`
* `a.Good` iff continuity into the total space
* `a.Map b` iff continuity between total spaces
* `Sheets.ofFiber`: conversely, the sheaf corresponding to a local
  homeomorphism; its total space is canonically homeomorphic to the
  original space.
* Total space of the inverse image sheaf is obtained by base change.

Using the given fibers directly (as opposed to
`TopCat.Presheaf.EtaleSpace` with stalks defined via colimits) allows for
arbitrarily large stalks and convenient strict compatibilities.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Sheets

open CategoryTheory TopologicalSpace Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : X → Type*} {a : TopSheets A}
variable {Z : Type*} [TopologicalSpace Z]

/-- The total space (étalé space). -/
structure Total (a : TopSheets A) where
  base : X
  fiber : A base

instance instTopologicalSpaceTotal (a : TopSheets A) : TopologicalSpace a.Total :=
  ⨆ (U : Opens X) (s : a.Sec U),
    .coinduced (fun x : U => ⟨x, s x ⟨x.property⟩⟩) inferInstance

variable {U : Opens X}

/-- The graph of a family on an open subset. -/
abbrev graph (a : TopSheets A) (s : (TopSite X).Fam A U) (x : U) : a.Total :=
  ⟨x, s x ⟨x.property⟩⟩

theorem Total.isOpen_iff {W : Set a.Total} :
    IsOpen W ↔ ∀ (U : Opens X) (s : a.Sec U), IsOpen (a.graph s ⁻¹' W) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem Good.continuous_graph {s : (TopSite X).Fam A U} (h : a.Good s) :
    Continuous (a.graph s) :=
  continuous_def.mpr fun _ ho => Total.isOpen_iff.mp ho U (mkSec _ _ h)

theorem Total.continuous_iff {f : a.Total → Z} :
    Continuous f ↔ ∀ (U : Opens X) (s : a.Sec U), Continuous (fun x : U => f (a.graph s x)) := by
  constructor
  · exact fun hf _ s => hf.comp s.good.continuous_graph
  · intro h
    exact continuous_def.mpr fun _ ho => isOpen_iff.mpr fun _ s => ho.preimage (h _ s)

@[fun_prop]
theorem Total.continuous_base (a : TopSheets A) : Continuous (base (a := a)) :=
  continuous_iff.mpr fun _ _ => continuous_subtype_val

theorem mem_range_graph {s : (TopSite X).Fam A U} {z : a.Total} :
    z ∈ Set.range (a.graph s) ↔ ∃ h, s z.base h = z.fiber := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.property⟩, rfl⟩
  · rintro ⟨h, he⟩
    exact ⟨⟨z.base, h.down⟩, congrArg (Total.mk z.base) he⟩

theorem Good.isOpen_range_graph {s : (TopSite X).Fam A U} (h : a.Good s) :
    IsOpen (Set.range (a.graph s)) := by
  refine Total.isOpen_iff.mpr fun V t => ?_
  have e : a.graph t ⁻¹' Set.range (a.graph s) =
      Subtype.val ⁻¹' {x | ∃ hx kx, s x hx = t x kx} := by
    ext x
    rw [Set.mem_preimage, mem_range_graph]
    exact ⟨fun ⟨hx, he⟩ => ⟨hx, ⟨x.property⟩, he⟩,
      fun ⟨hx, _, he⟩ => ⟨hx, he⟩⟩
  rw [e]
  exact (h.isOpen_eq t.good).preimage continuous_subtype_val

theorem Total.exists_sec (z : a.Total) :
    ∃ (U : Opens X) (s : a.Sec U), z ∈ Set.range (a.graph s) := by
  obtain ⟨U, hx, s, hs, he⟩ := a.exists_good z.fiber
  exact ⟨U, mkSec _ _ hs, mem_range_graph.mpr ⟨hx, he⟩⟩

namespace Total

theorem isOpenMap_base (a : TopSheets A) : IsOpenMap (base (a := a)) := by
  intro W ho
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨U, s, x, rfl⟩ := z.exists_sec
  exact ⟨Subtype.val '' (a.graph s ⁻¹' W), by
      rintro _ ⟨y, hy, rfl⟩; exact ⟨_, hy, rfl⟩,
    U.isOpen.isOpenMap_subtype_val _ (isOpen_iff.mp ho _ s), x, hz, rfl⟩

theorem isLocalHomeomorph_base (a : TopSheets A) : IsLocalHomeomorph (base (a := a)) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun z => ?_
  obtain ⟨U, s, hz⟩ := z.exists_sec
  have ho := s.good.isOpen_range_graph
  refine ⟨_, ho.mem_nhds hz,
    .of_continuous_injective_isOpenMap ((continuous_base a).comp continuous_subtype_val) ?_
      ((isOpenMap_base a).comp ho.isOpenMap_subtype_val)⟩
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
  obtain rfl : x = y := Subtype.ext h
  rfl

end Total

section Lift

variable {p : Z → Y}

/-- Given a local homeomorphism `p : Z → Y` and a family `A` on `X`
identified with the pullback of `p` along `f : X → Y`, this is the sheaf of
continuous lifts. -/
def ofLift (hp : IsLocalHomeomorph p) (f : C(X, Y))
    (e : ∀ x, A x ≃ {z : Z // p z = f x}) : TopSheets A where
  Good {U} s := Continuous fun x : U => (e x (s x ⟨x.property⟩)).val
  res i _ h := h.comp (continuous_inclusion i.le)
  locality {U s} h := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨V, hx, i, -, hV⟩ := h x ⟨x.property⟩
    have hi : IsOpenEmbedding (Set.inclusion i.le : V → U) :=
      IsOpenEmbedding.inclusion _ (V.isOpen.preimage continuous_subtype_val)
    exact (hi.continuousAt_iff (x := (⟨x, hx.down⟩ : V))
      (g := fun y : U => (e y (s y ⟨y.property⟩)).val)).mp hV.continuousAt
  exists_good {x} v := by
    obtain ⟨g, hx, rfl⟩ := hp (e x v).val
    have hx' : f x ∈ g.target := (e x v).property ▸ g.map_source hx
    let U : Opens X := ⟨f ⁻¹' g.target, g.open_target.preimage f.continuous⟩
    refine ⟨U, ⟨hx'⟩, fun y hy => (e y).symm ⟨g.symm (f y), g.right_inv hy.down⟩, ?_, ?_⟩
    · simp only [Equiv.apply_symm_apply]
      exact g.symm.continuousOn.comp_continuous
        (f.continuous.comp continuous_subtype_val) (fun y : U => y.property)
    · apply (e x).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact (congrArg g.symm (e x v).property.symm).trans (g.left_inv hx)
  local_eq {U s t} hs ht x hx h := by
    have ho := hp.isLocallyInjective.isOpen_eqLocus hs ht
      (funext fun y => (e y _).property.trans (e y _).property.symm)
    let V : Opens X := ⟨_, U.isOpen.isOpenMap_subtype_val _ ho⟩
    have hV : V ≤ U := by
      rintro _ ⟨z, -, rfl⟩
      exact z.property
    refine ⟨V, ⟨⟨x, hx.down⟩, congrArg (fun b => (e x b).val) h, rfl⟩, hV.hom, rfl, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact (e z).injective (Subtype.ext hz)

/-- Sheaf of continuous sections of a local homeomorphism. -/
def ofFiber (hp : IsLocalHomeomorph p) :
    TopSheets (fun y => {z : Z // p z = y}) :=
  ofLift hp (ContinuousMap.id Y) (fun _ => Equiv.refl _)

def totalFiberEquiv (hp : IsLocalHomeomorph p) : (ofFiber hp).Total ≃ Z where
  toFun z := z.fiber.val
  invFun z := ⟨p z, ⟨z, rfl⟩⟩
  left_inv := by rintro ⟨_, z, rfl⟩; rfl
  right_inv _ := rfl

/-- Canonical identification of the total space with the domain of the
local homeomorphism. -/
def totalFiber (hp : IsLocalHomeomorph p) : (ofFiber hp).Total ≃ₜ Z :=
  have hc : Continuous (totalFiberEquiv hp) :=
    Total.continuous_iff.mpr fun _ s => s.good
  have hl : IsLocalHomeomorph (p ∘ totalFiberEquiv hp) := by
    rw [show p ∘ totalFiberEquiv hp = Total.base from funext fun z => z.fiber.property]
    exact Total.isLocalHomeomorph_base _
  (totalFiberEquiv hp).toHomeomorphOfContinuousOpen hc (hl.of_comp hp hc).isOpenMap

@[simp] theorem totalFiber_apply (hp : IsLocalHomeomorph p) (z) :
    totalFiber hp z = z.fiber.val := rfl

@[simp] theorem totalFiber_symm_apply (hp : IsLocalHomeomorph p) (z) :
    (totalFiber hp).symm z = ⟨p z, ⟨z, rfl⟩⟩ := rfl

end Lift

def Total.fiberEquiv (a : TopSheets A) (x : X) :
    A x ≃ {z : a.Total // z.base = x} where
  toFun v := ⟨⟨x, v⟩, rfl⟩
  invFun z := z.property ▸ z.val.fiber
  left_inv _ := rfl
  right_inv := by rintro ⟨z, rfl⟩; rfl

theorem ofLift_total (a : TopSheets A) :
    ofLift (Total.isLocalHomeomorph_base a) (ContinuousMap.id X) (Total.fiberEquiv a) = a :=
  Eq.symm <| eq_of_le fun _ _ hs => hs.continuous_graph

theorem good_iff_continuous_graph {s : (TopSite X).Fam A U} :
    a.Good s ↔ Continuous (a.graph s) :=
  Iff.of_eq (congrArg (fun b => b.Good s) (ofLift_total a).symm)

section Map

variable {B : X → Type*} {b : TopSheets B}

/-- Action on total spaces, for any family of maps. -/
def Total.map (f : ∀ x, A x → B x) (z : a.Total) : b.Total :=
  ⟨z.base, f z.base z.fiber⟩

theorem map_iff_continuous {f : ∀ x, A x → B x} :
    a.Map b f ↔ Continuous (Total.map f : a.Total → b.Total) := by
  refine ⟨fun h => Total.continuous_iff.mpr fun _ s => (h s.good).continuous_graph, ?_⟩
  exact fun hf _ _ h => good_iff_continuous_graph.mpr (hf.comp h.continuous_graph)

end Map

end OAI.NumberTheory.Transcendence.Sheets
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_TopPath
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path transport for local systems

Local systems on a topological space are the sheaves whose total spaces are coverings.
Thus we have `Sheets.IsLocal.tr`, transport along paths, using the actual
monodromy of the covering. Also the map to finite paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open TopologicalSpace Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}

namespace Sheets

section Covering

variable {U : Opens X} {ι : Type*}

/-- A frame identifies the covering over an open with a product. -/
def Frame.homeo [TopologicalSpace ι] [DiscreteTopology ι] (e : a.Frame U ι) :
    (Total.base (a := a) ⁻¹' (U : Set X)) ≃ₜ U × ι where
  toFun z := (⟨z.1.base, z.2⟩, (e z.1.base ⟨z.2⟩).symm z.1.fiber)
  invFun p := ⟨⟨p.1, e p.1 ⟨p.1.prop⟩ p.2⟩, p.1.prop⟩
  left_inv := by intro z; simp
  right_inv := by intro p; simp
  continuous_invFun := continuous_prod_of_discrete_right.mpr fun i =>
    (e.good i).continuous_graph.subtype_mk _
  continuous_toFun := by
    refine (((Total.continuous_base a).comp continuous_subtype_val).subtype_mk _).prodMk ?_
    apply IsLocallyConstant.continuous
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro i
    convert (e.good i).isOpen_range_graph.preimage continuous_subtype_val using 1
    all_goals try with_reducible_and_instances rfl
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_range_graph, Equiv.symm_apply_eq]
    exact ⟨fun h => ⟨⟨z.prop⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

theorem IsLocal.covering (ha : a.IsLocal) :
    IsCoveringMap (Total.base (a := a)) := by
  intro x
  obtain ⟨U, hx, e, -⟩ := ha.frame x
  let : TopologicalSpace (A x) := ⊥
  have : DiscreteTopology (A x) := ⟨rfl⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := A x)
    ⟨this, U, hx.down, U.isOpen, U.isOpen.preimage (Total.continuous_base _), e.homeo, fun _ => rfl⟩

end Covering

namespace IsLocal

open scoped unitInterval
local notation "Πh" => Path.Homotopic.Quotient

variable {x y z : X}

/-- Transport a local system along a path. -/
def tr (ha : a.IsLocal) (g : Πh x y) : A x ≃ A y :=
  (Total.fiberEquiv a x).trans
    ((Equiv.ofBijective _ (ha.covering.monodromy_bijective g)).trans (Total.fiberEquiv a y).symm)

theorem tr_eq (ha : a.IsLocal) (g : Πh x y) (v : A x) :
    Total.fiberEquiv a y (ha.tr g v) = ha.covering.monodromy g (Total.fiberEquiv a x v) :=
  (Total.fiberEquiv a y).apply_symm_apply _


@[simp]
theorem tr_refl (ha : a.IsLocal) (x : X) : ha.tr (.refl x) = .refl _ := by
  ext
  apply (Total.fiberEquiv a x).injective
  rw [tr_eq, ha.covering.monodromy_refl]
  rfl

@[simp]
theorem tr_trans (ha : a.IsLocal) (g : Πh x y) (h : Πh y z) :
    ha.tr (g.trans h) = (ha.tr g).trans (ha.tr h) := by
  ext
  apply (Total.fiberEquiv a z).injective
  erw [Equiv.trans_apply, tr_eq, tr_eq, tr_eq, ha.covering.monodromy_trans_apply] <;> exact ha

@[simp]
theorem tr_symm (ha : a.IsLocal) (g : Πh x y) : ha.tr g.symm = (ha.tr g).symm := by
  ext
  apply (ha.tr g).injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← tr_trans]
  simp

theorem tr_iff (ha : a.IsLocal) {g : Path x y} {v : A x} {w : A y} :
    ha.tr (.mk g) v = w ↔
      ∃ l : I → a.Total, Continuous l ∧ (∀ t, (l t).base = g t) ∧
        l 0 = ⟨x, v⟩ ∧ l 1 = ⟨y, w⟩ := by
  rw [← (Total.fiberEquiv a y).injective.eq_iff, Subtype.ext_iff, tr_eq]
  refine (exists_eq_left (a' := ⇑(ha.covering.liftPath g ⟨x,v⟩ g.source))
    (p := fun l => l 1 = ⟨y, w⟩)).symm.trans ?_
  exact exists_congr fun l => by rw [IsCoveringMap.eq_liftPath_iff, and_assoc, and_assoc, funext_iff]; rfl

theorem tr_map (ha : a.IsLocal) (hb : b.IsLocal)
    {f : ∀ x, A x → B x} (hf : a.Map b f)
    (g : Πh x y) (v : A x) : hb.tr g (f x v) = f y (ha.tr g v) := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  obtain ⟨l, hl, he, h0, h1⟩ := ha.tr_iff.mp (Eq.refl (ha.tr (.mk g) v))
  exact hb.tr_iff.mpr ⟨_, (map_iff_continuous.mp hf).comp hl, he,
    congrArg (Total.map f) h0, congrArg (Total.map f) h1⟩


variable {ι : Type*} [Finite ι] {D : ι → X → Type*} {d : ∀ i, TopSheets (D i)}
  {C : X → Type*} {c : TopSheets C}

theorem tr_prod (ha : a.IsLocal) (hb : b.IsLocal) (g : Πh x y) :
    (ha.prod hb).tr g = (ha.tr g).prodCongr (hb.tr g) := by
  ext v : 1
  exact Prod.ext ((ha.prod hb).tr_map ha (map_fst a b) g v).symm
    ((ha.prod hb).tr_map hb (map_snd a b) g v).symm

theorem tr_map₂ (ha : a.IsLocal) (hb : b.IsLocal) (hc : c.IsLocal)
    {f : ∀ r, A r → B r → C r} (hf : a.Map₂ b c f) (g : Πh x y) (v : A x) (w : B x) :
    hc.tr g (f x v w) = f y (ha.tr g v) (hb.tr g w) := by
  simpa [tr_prod ha hb] using (ha.prod hb).tr_map hc hf.uncurry g (v, w)

variable [∀ x, AddCommGroup (A x)] [hadd : a.Additive] in
def trAdd (ha : a.IsLocal) (g : Πh x y) : A x ≃+ A y :=
  ⟨ha.tr g, ha.tr_map₂ ha ha hadd.add g⟩

@[simp] theorem trAdd_toEquiv [∀ x, AddCommGroup (A x)] [a.Additive]
    (ha : a.IsLocal) (g : Πh x y) : (ha.trAdd g).toEquiv = ha.tr g := rfl

end IsLocal

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TopRealize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing path actions on good spaces

* `FrameAtlas` constructs local systems by frames with compatible transitions.
  Also useful as a way to construct path actions (e.g., freely assigning
  transitions on overlap bands for a bipartite nerve).
* For strongly locally contractible spaces, all path actions are realized
  by covering spaces and sheaves.
* The path groupoid of the site of a space. Image of ordinary paths dense
  (locally path connected), and identification with profinite completed paths
  (strongly locally contractible).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function Set

namespace Curves

universe u

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X} {F : X → Type u} {F' : X → Type*}

namespace PathAction

def ofSheaf {f : TopSheets F} (h : f.IsLocal) : PathAction F where
  act := h.tr
  act_trans _ _ _ := by rw [h.tr_trans]; rfl

@[simp] theorem act_ofSheaf {f : TopSheets F} (h : f.IsLocal) (p : πpath x y) :
    (ofSheaf h).act p = h.tr p := rfl

end PathAction

/-! ## Profinite paths -/

end Curves

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Graph
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path coordinates from a bipartite decomposition

Suppose a space is covered by two opens U, V, each made up of
contractible patches, and likewise for the overlap. We use
a spanning tree of the resulting graph; paths carry words in the
remaining edges. A positive crossing goes **from U to V**.

Construction via monodromy: glue two frames using edge labels.
* Generation (surjectivity) by connectedness of the tree.
* Faithfulness (injectivity): every monodromy factors through ours,
  because we can trivialize on each patch and renormalize along the tree
  (possible by acyclicity).
-/

section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves
namespace Bipartite

variable {X A B : Type} [TopologicalSpace X]

/-- Group-valued path transport. -/
structure Trace (X G : Type) [TopologicalSpace X] [Group G] where
  val {x y : X} : πpath x y → G
  mul {x y z : X} (p : πpath x y) (q : πpath y z) :
    val (p.trans q) = val q * val p

variable {G : Type} [Group G]

namespace Trace

variable (t : Trace X G)

def Flat (U : Set X) (c : X → G) : Prop :=
  ∀ ⦃x y⦄ (p : Path x y), range p ⊆ U → t.val (.mk p) * c x = c y

end Trace

namespace Split

variable {U V : Set X} {E : Type} (D : Split U V A B E)

/-- Flat frames, with transition conventions taking left coords to right. -/
structure Frames (t : Trace X G) (s : E → G) (f : A ⊕ B → X → G) : Prop where
  flat (i) : t.Flat (D.patch i) (f i)
  transition (e) {x} : x ∈ D.band.part e → f (D.r e) x * s e = f (D.l e) x

end Split
end Bipartite
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Sheets
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv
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

class FrameSheets : Prop where
  nonempty {k : Type} [Field k] [NumberField k] {L : Line k} {A : Cover L} {α : Type}
    [Finite α] [DecidableEq α] {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α)
    (a : Sol (RingHom.id k) A) (n m : ℕ) [NeZero m] :
    Nonempty (A.FrameSheet a α n m)

end Cover

abbrev Cover.asFinEt (E : Cover L) : FinEt k L.R where
  carrier := E

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_SplitDiagonal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Split covers and sections on the diagonal

* `Cover.Splits.of_fiber`: testing splitting at one fiber.
* `Cover.Splits.casimir`: the family is orthogonal in trace coordinates.
* `RCost.Short.diag`: diagonal pullback on the tensor product of sections.
* The diagonal image contains all multiples of the puncture polynomial of
  a given growth (using bounds on the dual frame).

The exactness in term two of the resulting piece of Koszul complex
will instead follow from bounded division later.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Module Function
open scoped TensorProduct

variable {k : Type} [Field k] {L : Line k} {A T : Cover L}

namespace Cover

section Casimir
variable {J : Type} [Fintype J] (b : Basis J L.R A)

def casimir (g g' : A →ₐ[L.R] T) : T :=
  ∑ j, g (b j) * g' (A.traceDual b j)

end Casimir

end Cover

namespace RCost.Short
open Polynomial

/-!
## Twist conventions

D = total puncture degree counting multiplicity (+1 infinity).
B = 2D is stable even after subtracting that degree.
-/

section Mult
variable (A) {m n : ℕ}

abbrev punct : A := algebraMap k[X] A L.d

-- Synthesizing additive groups of linear maps of tensors of submodules
set_option maxSynthPendingDepth 4

end Mult

/-! ## Dimension bounds -/

end RCost.Short
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_TracePoly
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trace of sections on a finite cover

Trace on `A` of an integral element is a polynomial (integrality over k[X]).
With a frame, this is immediate from coordinates. Here we record API using that argument.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open Polynomial Module

variable {k : Type} [Field k] {L : Line k} (A : Cover L)

/-- Trace as polynomial; only canonical on integral elements. -/
def tracePoly : A →ₗ[k] k[X] :=
  L.poly ∘ₗ (Algebra.trace L.R A).restrictScalars k

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_TaylorSplit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor expansion of a splitting and trace identities
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open scoped Polynomial
open PowerSeries

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]

def fiberTaylor (p : A.Fiber σ z) : A.Fiber (C.comp σ) (C z + X) :=
  ⟨A.taylor p.1, by change A.taylor p.1 A.t = _; rw [A.taylor_t, p.2]⟩

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_Wjets
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction to ordinary jets of sections
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open Polynomial Module

variable {k : Type} [Field k] {L : Line k} {A : Cover L}
variable {m n : ℤ} {u : A}

section scalar
variable (A)

/-- Multiplication of sections by a polynomial, adjusting the twist. -/
def Wpoly (m n : ℤ) (f : k[X]) (hf : f.natDegree + m ≤ n) :
    A.W m →ₗ[k] A.W n where
  toFun u := ⟨algebraMap k[X] A f * (u : A), A.W_mono hf <|
    mul_mem_W (A.polynomial_mem_W (fun _ => le_rfl)) u.property⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)

@[simp] theorem Wpoly_val {f : k[X]} (hf : f.natDegree + m ≤ n)
    (u : A.W m) :
    (A.Wpoly m n f hf u : A) = algebraMap k[X] A f * (u : A) := rfl

/-- Multiplication by the l-th power of a local coordinate. -/
def Wshift (c : k) (l : ℕ) (hlt : l + m ≤ n) : A.W m →ₗ[k] A.W n :=
  A.Wpoly m n ((X - C c)^l) (by simpa using hlt)

end scalar

/-- Ordinary jets restricted to sections. -/
def Wjets (A : Cover L) (m : ℤ) (c : k) (l : ℕ) :
    A.W m →ₗ[k] (A.Fiber (.id k) c × Fin l → k) :=
  A.jets c l ∘ₗ (A.W m).subtype

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Economy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.apply_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Economical splitting frames, including descent

We choose frames over k with short jets jointly cheap **relative** to
values at an ordinary fiber. Absolute bounds on the rational frame itself
would be problematic for covers twisted by arbitrary number fields.

Take an echelon projection P onto jets of sections of weight ≤ D,
triangular for order of vanishing, using the auxiliary cover to
arrange Galois compatibility without excessive averaging costs.

For each weight m ≤ D this lets us construct a lift from values
to sections of that weight, by shifting D−m layers and then dividing
back. Combine these partial lifts into one respecting all weights.
The result descends, giving an economical frame by a suitable
choice within spanning sets.

Only a crude polynomial bound on height is needed here.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.Economy

open Arith Real

variable {M : Line qbar} {B : Cover M} {c : qbar} {D : ℕ}

abbrev Slot (B : Cover M) (c : qbar) := B.Fiber (.id qbar) c
abbrev Vec (B : Cover M) (c : qbar) := Slot B c → qbar
abbrev Idx (B : Cover M) (c : qbar) (D : ℕ) := Slot B c × Fin (D+1)
abbrev Jet (B : Cover M) (c : qbar) (D : ℕ) := Idx B c D → qbar

def val (c : qbar) : B →ₗ[qbar] Vec B c where
  toFun x p := p.val x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Sol.map_smul]

abbrev j (c : qbar) (D : ℕ) : B →ₗ[qbar] Jet B c D := B.jets c (D+1)

def head : Jet B c D →ₗ[qbar] Vec B c := LinearMap.pi fun p => LinearMap.proj (p,0)

structure Symm (B : Cover M) (c : qbar) where
  σ : qbar →+* qbar
  e : Equiv.Perm (Slot B c)

namespace Symm
variable (s : Symm B c)

def idx (D : ℕ) : Equiv.Perm (Idx B c D) := s.e.prodCongr (Equiv.refl _)

def fixed (x : Vec B c) := ∀ p, s.σ (x p) = x (s.e p)

def preserved (x : Jet B c D) := ∀ i, s.σ (x i) = x (s.idx D i)

def preserves (P : Jet B c D →ₗ[qbar] Jet B c D) :=
  ∀ w, s.preserved w → s.preserved (P w)

end Symm

def cheap (v : Emb qbar) (b : ℝ) {I : Type} (x : I → qbar) :=
  ∀ i, v.abv (x i) ≤ exp b

section Combining

abbrev Proj (B : Cover M) (c : qbar) (D : ℕ) :=
  Jet B c (2*D) →ₗ[qbar] Jet B c (2*D)

structure Good (P : Proj B c D) (l : Emb qbar → ℝ) : Prop where
  ok : M.d.eval c ≠ 0
  nonneg : ∀ v, 0 ≤ l v
  image w : ∃ x ∈ B.W D, j c (2*D) x = P w
  id {x} : x ∈ B.W D → P (j c (2*D) x) = j c (2*D) x
  tri (k : ℕ) (u w : Jet B c (2*D)) :
    (∀ i : Idx B c (2*D), i.2.val < k → u i = w i) →
    ∀ i : Idx B c (2*D), i.2.val < k → P u i = P w i
  cost v b w : cheap v b w → cheap v (l v + b) (P w)

abbrev Lift (B : Cover M) (c : qbar) (D : ℕ) :=
  Vec B c →ₗ[qbar] Jet B c D

structure Partial (P : Proj B c D) (m : ℕ) (l : Emb qbar → ℝ)
    (H : Lift B c D) : Prop where
  image w : ∃ x ∈ B.W m, j c D x = H w
  lead {x} : x ∈ B.W m → head (H (val c x)) = val c x
  fixed (s : Symm B c) : s.preserves P → ∀ w, s.fixed w → s.preserved (H w)
  cost v b w : cheap v b w → cheap v (l v + b) (H w)

def inject (k : ℕ) : Vec B c →ₗ[qbar] Jet B c D where
  toFun w i := if i.2.val = k then w i.1 else 0
  map_add' _ _ := by funext i; by_cases h : i.2.val = k <;> simp [h]
  map_smul' _ _ := by ext; simp

variable {P : Proj B c D} {l : Emb qbar → ℝ} (h : Good P l)
include h

def running (l : Emb qbar → ℝ) (m : ℕ) (v : Emb qbar) :=
  m * (l v + 2*v.arch (log 2))

structure Fit (P : Proj B c D) (m : ℕ) (l : Emb qbar → ℝ) (J : Lift B c D) : Prop where
  image w : ∃ x ∈ B.W ((m : ℤ) - 1), j c D x = J w
  filtered (i : ℕ) (hi : i < m) (x : B) (hx : x ∈ B.W i) :
    head (J (val c x)) = val c x ∧ ∃ y ∈ B.W i, j c D y = J (val c x)
  fixed (s : Symm B c) : s.preserves P → ∀ w, s.fixed w → s.preserved (J w)
  cost v w : cheap v 0 w → cheap v (running l m v) (J w)

end Combining

variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
  {ρ : k →+* qbar} (u : Change ρ A B)

abbrev Fix (ρ : k →+* qbar) :=
  {σ : qbar →+* qbar // σ.comp ρ = ρ}

section Galois

variable (a : k) (σ : Fix ρ)

def labels : Slot B (ρ a) ≃ A.Fiber ρ (ρ a) := u.fiber (.id _) (ρ a)

def act (A : Cover L) : Equiv.Perm (A.Fiber ρ (ρ a)) :=
  A.mapFiberOf σ.val σ.property (RingHom.congr_fun σ.property a)

def action : Symm B (ρ a) where
  σ := σ.val
  e := labels u a |>.trans (act a σ A) |>.trans (labels u a).symm

variable [CharZero k] (m : ℕ)

def basis : Module.Basis (A.frame.WIdx m) qbar (B.W m) :=
  (u.frame A.frame).WBasis m

abbrev wj (c : qbar) (m D : ℕ) : B.W m →ₗ[qbar] Jet B c D :=
  B.Wjets m c (D+1)

end Galois

end OAI.NumberTheory.Transcendence.Curves.Cover.Economy
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_FiberField
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field of the fiber

Consider the field generated by all values of fiber points, inside an
algebraically closed field extension of a field containing the base point.
In characteristic zero this field is finite Galois. If a regular trivializer
is given, the degree of the field divides the trivializer degree; without
one, we can use the factorial of the cover degree.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {K : Type} [Field K] (ι : k →+* K) (x : K) (E : Type) [Field E] [Algebra K E]

/-- Fiber points in an extension. -/
abbrev FiberOver :=
  A.Fiber ((algebraMap K E).comp ι) (algebraMap K E x)

/-- Field generated by all values in the fiber. -/
def fiberField : IntermediateField K E :=
  IntermediateField.adjoin K {c | ∃ (p : A.FiberOver ι x E) (a : A), p.val a = c}

theorem fiberField_le_iff (M : IntermediateField K E) :
    A.fiberField ι x E ≤ M ↔ ∀ (p : A.FiberOver ι x E) (a : A), p.val a ∈ M := by
  rw [fiberField, IntermediateField.adjoin_le_iff]
  exact ⟨fun h p a => h ⟨p, a, rfl⟩, by rintro h _ ⟨p, a, rfl⟩; exact h p a⟩

variable {A ι x E}

theorem mem_fiberField (p : A.FiberOver ι x E) (a : A) :
    p.val a ∈ A.fiberField ι x E :=
  (A.fiberField_le_iff ι x E _).mp le_rfl p a

variable {E' : Type} [Field E'] [Algebra K E']

def pushFiberOver (σ : E →ₐ[K] E') (p : A.FiberOver ι x E) : A.FiberOver ι x E' :=
  ⟨⟨σ.toRingHom.comp p.val.toRingHom, fun r => by simp⟩,
    (congrArg σ p.property).trans (σ.commutes _)⟩

@[simp]
theorem pushFiberOver_apply (σ : E →ₐ[K] E') (p : A.FiberOver ι x E) (a : A) :
    (pushFiberOver σ p).val a = σ (p.val a) :=
  rfl

variable (A ι x)

variable (E)

section Action

local notation "M" => A.fiberField ι x E
variable {A ι x E}

/-- Descend a fiber point to its values in the fiber field. -/
def lowerFiberOver (p : A.FiberOver ι x E) :
    A.FiberOver ι x (A.fiberField ι x E) :=
  ⟨⟨p.val.toRingHom.codRestrict M (mem_fiberField p),
      fun a => Subtype.ext (p.val.commutes a)⟩,
    Subtype.ext p.property⟩

@[simp]
theorem lowerFiberOver_apply (p : A.FiberOver ι x E) (a : A) :
    ((lowerFiberOver p).val a : E) = p.val a :=
  rfl

@[simp]
theorem push_lowerFiberOver (p : A.FiberOver ι x E) :
    pushFiberOver (M).val (lowerFiberOver p) = p :=
  rfl

variable (A ι x E)

abbrev fiberAction : MulAction (M ≃ₐ[K] M) (A.FiberOver ι x E) where
  smul σ p := pushFiberOver ((M).val.comp σ.toAlgHom) (lowerFiberOver p)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Galois action on the fiber. -/
def fiberPerm : (M ≃ₐ[K] M) →* Equiv.Perm (A.FiberOver ι x E) :=
  letI := fiberAction A ι x E
  MulAction.toPermHom _ _

end Action

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_SpectralKit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral and window inequalities: local interface

Spectral norm = maximum modulus over sheets above a disk, omitting punctures.

`Cover.SpectralKit` for characteristic zero, complex and finite places:
* `.complex`, `.finite`: trace test, growth off disk.
* `.diskComplex`, `.diskFinite`: Cauchy estimates and short-window bounds.
* `.gauss`: to test spectral norm it suffices to consider a Gauss fiber.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type} [NormedField Ω] (ι : k →+* Ω)

/-- Disk sup norm is definite on regular sections. Test it with coefficients
of power sums. On sections with controlled poles at infinity we have growth control too.
`traceLoss` is the degree at complex places and 1 at finite places. -/
structure SpectralBounds (traceLoss : ℝ) : Prop where
  posAt {x : A} (hx : x ∈ A.reg) (hne : x ≠ 0) (c : Ω) {r : ℝ} (hr : 0 < r) :
    0 < A.spectralAt ι c r x
  testAt {x : A} (hx : x ∈ A.reg) {c : Ω} {r : ℝ} (hr : 0 < r)
      {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔
      ∀ m i : ℕ, ‖(Polynomial.taylor c
        ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ traceLoss * M^m
  growthAt {n : ℕ} {x : A} (hx : x ∈ A.W n)
      (c : Ω) {r : ℝ} (hr : 0 < r) (p : A.Pt ι) :
    ‖p x‖ ≤ A.spectralAt ι c r x * (max 1 (‖A.z p - c‖ / r)) ^ n

open PowerSeries

/-- Degree of a regular splitting cover, or the crude factorial bound. -/
def SplittingBudget (g : ℕ) : Prop :=
  (∃ T : Cover L, A.SplitBy T ∧ T.Regular ∧ T.deg = g) ∨ g = A.deg.factorial

/-- Window comparisons, in an open disk of radius R not meeting the punctures.

Taylor coefficients at center have the Cauchy bound at radius S ≤ R.
For regular x the norm on an inner window (radius W ≤ S) is estimated by
just the jets through the pole degree n, with a loss depending on n.
-/
structure DiskBounds (c : Ω) (R S W : ℝ) (loss : ℕ → ℝ) : Prop where
  cauchy {x : A} {M : ℝ} (hM : 0 ≤ M)
      (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
      (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * S ^ i ≤ M
  coeff_le {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * S ^ i ≤ A.spectralAt ι c S x
  window {n : ℕ} {x : A} (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
      (h : ∀ (p : A.Fiber ι c) (i : ℕ), i ≤ n → ‖coeff i (A.taylor p.1 x)‖ * W ^ i ≤ M) :
    A.spectralAt ι c W x ≤ loss n * M

/-- Local estimates for the spectral norm. -/
class SpectralKit : Prop where
  complex {k : Type} [Field k] [CharZero k] {L : Line k}
      (A : Cover L) (ι : k →+* ℂ) :
    A.SpectralBounds ι A.deg
  finite {k : Type} [Field k] [CharZero k] {L : Line k}
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      (A : Cover L) (ι : k →+* Ω) :
    A.SpectralBounds ι 1
  gauss {k : Type} [Field k] [CharZero k] {L : Line k}
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      {A : Cover L} {ι : k →+* Ω} {z : Ω} (hz : IsGauss ι z)
      {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral ι x ≤ M ↔ ∀ p : A.Fiber ι z, ‖p.1 x‖ ≤ M
  diskComplex {k : Type} [Field k] [CharZero k] {L : Line k}
      (A : Cover L) (ι : k →+* ℂ) {c : ℂ} {R : ℝ} (hR : 0 < R)
      (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0) :
    A.DiskBounds ι c R R (R / 4) (fun n ↦ 2 * (n+1 : ℝ))
  diskFinite {k : Type} [Field k] [CharZero k] {L : Line k}
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      (A : Cover L) (ι : k →+* Ω) {g : ℕ} (hg : A.SplittingBudget g)
      {c : Ω} {R : ℝ} (hR : 0 < R) (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0) :
    A.DiskBounds ι c R (R * ‖(g : Ω)‖ ^ 2) (R * ‖(g : Ω)‖ ^ 2) (fun _ ↦ 1)

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Growth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral norms and power sums

This file proves spectral growth and the trace test, as well as the Gauss criterion
and a bound for puncture leading coefficients. For growth, the trace of x^m is a
polynomial of degree at most n*m. Its coefficients are bounded by the value bounds
on a disk. Evaluating farther away gives power sum bounds. Taking all m is important:
we can ignore losses linear in m to get sharp bounds on the individual values.
-/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open DiskEstimates
open Polynomial hiding taylor

variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}

namespace Growth

variable {x : A}

variable {Ω : Type} [NontriviallyNormedField Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {r : ℝ}

def SumLoss (A : Cover L) (ι : k →+* Ω) (C : ℝ) : Prop :=
  ∀ {z : Ω}, L.d.eval₂ ι z ≠ 0 → ∀ {M : ℝ}, 0 ≤ M →
    ∀ f : A.Fiber ι z → Ω, (∀ p, ‖f p‖ ≤ M) → ‖∑ p, f p‖ ≤ C*M

end Growth

/-! ## Gauss points of disks -/

end OAI.NumberTheory.Transcendence.Curves.Cover
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Transfer

variable {A : Cover L} (T : A.Transfer)


/-- Two estimates on the kernel, with intercept H, uniform cost parameter c,
and g the degree of a trivializer. -/
structure Controlled (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (c g : ℕ) (H : ℝ) : Prop where
  height (m : ℕ) :
    affineHeight (T.coeffs ρ a Z m) ≤ H + (c : ℝ) * m * Real.log (A.deg + g + 2)
  arch (ι : k →+* ℂ) (b : Bool) (p : A.Pt ι) (q : A.Fiber ι (ι a))
      {R : ℝ} (hR : 0 ≤ R)
      (hp : ‖A.z p‖ ≤ Real.exp R)
      (hd : ∀ z ∈ L.poles ι, Real.exp (-R) ≤ ‖A.z p - z‖) :
    ‖T.K b p q.val‖ ≤ Real.exp (H + (c : ℝ) * R)

end Transfer

/-- The transfer bound. The intercept need not be controlled in the qualitative
version (`Q` false); in the quantitative one it is polynomial in the degrees. -/
def HasTransfer (Q : Prop) : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    (L : Line k) (ρ : k →+* qbar) (a : k) (_ : L.d.eval a ≠ 0) (Z : Finset qbar),
  ∃ c : ℕ, 1 ≤ c ∧ ∀ {A T : Cover L}, A.SplitBy T → T.Regular →
    ∃ H : ℝ, 1 ≤ H ∧ (Q → H ≤ (A.deg + T.deg + 2 : ℝ) ^ c) ∧
      ∃ K : A.Transfer, K.Controlled ρ a Z c T.deg H


abbrev HasTransferQual : Prop := HasTransfer False
abbrev HasTransferQuant : Prop := HasTransfer True

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_WindowKit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic window estimates: interface

See `Window` for the local hypotheses and bounds at one center, and `WindowKit`
for how the constants are controlled.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open PowerSeries LaurentSeries Arith Real

variable {L : Line qbar}

/-- Bounds at one place v, centered at c, with parameter loss. -/
structure Window (A : Cover L) (c : qbar) (v : Emb qbar) (loss : ℝ) : Prop where
  nonneg : 0 ≤ loss

  /-- All jets of sections with controlled poles. -/
  clearing {n r : ℕ} {x : A} (hx : L.d ^ r • x ∈ A.W n)
      (p : A.Fiber (.id _) c) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) ≤
      Real.exp (((n : ℝ) + i + r + 1) * loss) * A.spectral v.hom (L.d ^ r • x)

  /-- Reverse estimate, with just n+1 coefficients. -/
  bound {n : ℕ} {x : A} (hx : x ∈ A.W n)
      {M : ℝ} (hM : 0 ≤ M) (hj : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M) :
    A.spectral v.hom x ≤ Real.exp (((n : ℝ) + 1) * loss) * M

  /-- Leading Puiseux coefficients over punctures (including infinity).
  No dependence on exponent or ramification index. -/
  puncture {n : ℕ} {x : A} (hx : x ∈ A.W n)
      {z : Option qbar} (hz : ∀ w ∈ z, L.d.eval w = 0)
      {e : ℕ+} (he : A.Unwinds (.id _) z e) {j : ℤ}
      (hj : ∀ p : A.Branch (.id _) z e, HasOrder (p.val x) j)
      (p : A.Branch (.id _) z e) :
    v.abv ((p.val x).coeff j) ≤ Real.exp (((n : ℝ) + 1) * loss) * A.spectral v.hom x

/-- Uniform losses for a fixed line and any fixed finite set of centers.
Mean logarithmic in the splitting budget. Individual losses at infinity
bounded independently of splitting budget. -/
class WindowKit : Prop where
  family (L : Line qbar) (Z : Finset qbar) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℕ, ∃ loss : Emb qbar → ℝ,
      Emb.Budget loss (C * log (g + 2)) ∧
      (∀ v, v.base = none → loss v ≤ C) ∧
      ∀ c ∈ Z, L.d.eval c ≠ 0 → ∀ {A : Cover L}, A.SplittingBudget g →
        ∀ v, A.Window c v (loss v)

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_TransferProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer bounds

From an economical splitting frame:

* Take the frame and its trace dual. Normalize at the slot fiber;
  we already have good short-jet bounds for the normalized frame.
* Bound short jets of the normalized dual by series inversion.
* This controls an entire-function window at all places
  (sections of bounded pole degree after clearing).
* The joint short-jet height gives a simultaneous archimedean local
  bound by Galois compatibility.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover.TransferProof

open Arith Real PowerSeries
open scoped Classical

variable {k : Type} [Field k] {L : Line k} {A : Cover L}

abbrev Frames (A : Cover L) := A.Frame (Fin A.deg)

def mk (F : Frames A) : A.Transfer where
  u b i := if b then A.traceDual F.toBasis i else F i
  dual ι _ hx b i j := by
    cases b
    · exact (A.isSplitting hx).coord F.toBasis i j
    · simpa [mul_comm, eq_comm] using (A.isSplitting hx).coord F.toBasis j i

variable {ρ : k →+* qbar} {c : qbar}

abbrev degree (M : Line qbar) := M.d.natDegree + 1

def factor (M : Line qbar) (c : qbar) : PowerSeries qbar := Polynomial.taylor c M.d

def core (T : A.Transfer) (b : Bool) (p q : A.Fiber ρ c) : PowerSeries qbar :=
  factor (L.map ρ) c ^ b.toNat * T.series b p.val q.val

def seed (T : A.Transfer) (ρ : k →+* qbar) (c : qbar) :
    Bool × A.Fiber ρ c × A.Fiber ρ c × Fin (degree (L.map ρ)+1) → qbar :=
  fun (b,p,q,i) => coeff i (core T b p q)

def col (T : A.Transfer) (b : Bool) (q : A.Pt ρ) : A.map ρ :=
  ∑ i, q (T.u (!b) i) • A.change ρ (T.u b i)

def cleared (T : A.Transfer) (b : Bool) (q : A.Pt ρ) : A.map ρ :=
  (L.map ρ).d ^ b.toNat • col T b q

def fk (M : Line qbar) (c : qbar) (i : Fin (degree M+1)) :=
  coeff i.val (factor M c)

def primary (M : Line qbar) (c : qbar) (N : ℝ) : ℝ :=
  let d : ℝ := degree M + 1
  d * (log 2 + (d + N) +
    (d * (Echelon.expense N + 2 * log 2) + affineHeight (fk M c)))

variable [NumberField k]

def bill (F : Frames A) (ρ : k →+* qbar) (a : k) :=
  affineHeight (seed (mk F) ρ (ρ a))

variable (F : Frames A) (ρ) (a : k)

def front (L : Line k) : ℝ :=
  let x := L.d.leadingCoeff⁻¹
  (minpoly ℚ x).natDegree * height x

def size (A T : Cover L) := A.deg + (T.deg : ℝ) + 2

end OAI.NumberTheory.Transcendence.Curves.Cover.TransferProof
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_WindowProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Losses in window inequalities

All the comparisons in `Window` have loss of bounded mean when
the splitting degree budget g stays bounded;
as g varies the mean bound grows logarithmically
(and the archimedean losses remain bounded).
We can take loss zero at places separated from bad geometry
and of residue characteristic prime to g.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover.WindowProof

open Arith Real

variable {L : Line qbar} {g : ℕ} {c : qbar} {v : Emb qbar} {E : ℝ}

/-- Adequate local parameter for loss estimates. -/
structure Enough (L : Line qbar) (g : ℕ) (c : qbar) (v : Emb qbar) (E : ℝ) : Prop where
  nonneg : 0 ≤ E
  arch : v.base = none → 4 ≤ exp E
  center : v.abv c ≤ exp E
  puncture : ∀ w ∈ L.d.roots, v.abv w ≤ exp E
  gap : ∀ w ∈ L.d.roots, exp (-E) ≤ v.abv (c - w)
  lead : exp (-E) ≤ v.abv L.d.leadingCoeff
  degree : exp (-E) ≤ v.abv g

def K (L : Line qbar) : ℝ := 7 + 2 * L.d.natDegree

/-! ## Budget construction -/

end OAI.NumberTheory.Transcendence.Curves.Cover.WindowProof
end
end


