-- Prove2me | Definitions.hex_a2.hex_a3.Def_OAIQ841OZ006
-- name    : OAIQ841OZ006
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T10:59:15.514299+00:00
-- url     : https://prove2.me/theorems/a2a33669-e3c2-5323-bb35-745cbec2d5f6
-- title:
--   Definitions bundle OAIQ841OZ006 of the split of OpenAI, Algebraic independence of odd zeta values
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1537 declarations of OpenAI's Lean: 1192 definitions, 31 inductive types or structures, 12 instances and 302 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Arith.Gauge.Candidates`, `OAI.NumberTheory.Transcendence.Curves.Bipartite.Partial`, `OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle.Loop.regular`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.Approx`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.ψ`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Trim.Circles`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Trim.curve`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Trim.sign`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_0`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1000`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1004`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1006`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1007`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1009`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_101`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1017`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1018`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1019`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1021`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1022`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1024`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1027`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_103`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_105`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1057`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_106`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1060`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_107`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1087`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_109`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1098`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_110`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_111`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1110`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1119`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1136`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_114`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_1142` and 1183 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Arith_Galois`, `Transcendence_Arith_Gauge_Operations`, `Transcendence_Curves_Localization_Cauchy`, `Transcendence_Curves_Localization_Trim`, `Transcendence_Curves_Localization_Uniformization`, `Transcendence_Curves_Patching`, `Transcendence_Curves_Paths_Graph`, `Transcendence_Deep_Gauss_Core`, `Transcendence_MixedTate_Hoffman_Deletion`, `Transcendence_MixedTate_LoopD_Scales`, `Transcendence_Tensor_Diagonal_Disk`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchNetwork`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorTree`, `Transcendence_Tensor_Diagonal_SocketCharge`, `Transcendence_Tensor_Dual_LaurentSpec`, `Transcendence_Tensor_Dual_Multiplicity`, `Transcendence_Tensor_Dual_Probe`, `Transcendence_Tensor_Dual_Spec`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Layout_Basic`, `Transcendence_Tensor_Layout_Restrictions`, `Transcendence_Tensor_Price`, `Transcendence_Tensor_Price_Basic`, `Transcendence_Tensor_Price_Power`, `Transcendence_Tensor_Price_Sums`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_AmplifyPrice`, `Transcendence_Tensor_Robust_Final`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Routes`, `Transcendence_Tensor_Robust_Spec`, `Transcendence_Tensor_Robust_Table`, `Transcendence_Tensor_Sensor_Gate`, `Transcendence_Tensor_Sensor_GateAPI`, `Transcendence_Tensor_Sensor_Lift`, `Transcendence_Tensor_Sensor_Principle`, `Transcendence_Tensor_Sensor_RawPrice`, `Transcendence_Tensor_Sensor_Transfer`, `Transcendence_Tensor_Tropical_Block`, `Transcendence_Tensor_Tropical_Crossing`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Simulation`, `Transcendence_Tensor_Tropical_Trajectory`, `Transcendence_Tensor_WireGeometry_Crossing`, `Transcendence_Tensor_WireGeometry_LogPrice`, `Transcendence_Torsion_ZHat`.
--
--   **Imports.** It imports the bundles `OAIQ841OZ000`, `OAIQ841OZ001` and `OAIQ841OZ002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ841OZ009`, `OAIQ841OZ010` and `OAIQ841OZ011`; the statements `OAI_NumberTheory_Transcendence_Tensor_Dual_LaurentMultiplicity_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Tensor_RobustPrice_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Tensor_Sensor_SensorCore_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Tensor_Tropical_assemblyStepBlock`, `OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock_s841`, `OAI_NumberTheory_Transcendence_Tensor_WireGeometry_PriceGeometry_assembled` and `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled_s841`; the proofs of `OAI_NumberTheory_Transcendence_Curves_CoverReadyQual_assembled`, `OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_Cover_HasTransferQual_assembled`, `OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_Perfect_assembled`, `OAI.NumberTheory.Transcendence.Curves.Perfect.assembled_s841`, `OAI_NumberTheory_Transcendence_Curves_RCost_DetCost_assembled`, `OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled_s841`, `OAI_NumberTheory_Transcendence_Tensor_Dual_LaurentMultiplicity_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Tensor_RobustPrice_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Tensor_Sensor_SensorCore_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Tensor_Tropical_assemblyStepBlock` and `OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock_s841`.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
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
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Subpath
import Definitions.hex_9f.hex_c1.Def_OAIQ841OZ000
import Definitions.hex_b1.hex_db.Def_OAIQ841OZ001
import Definitions.hex_4a.hex_76.Def_OAIQ841OZ002

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

instance numberField_qPart : NumberField (qPart K) :=
  NumberField.of_ringEquiv _ _ (equivQPart K).toRingEquiv

end Finite

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Operations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotient, dual and tensor gauges
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}

open Function (Surjective)

/-! ## Quotient -/

/-! ## Dual -/

/-! ## Tensor seminorm -/

section

variable {g : V → ℝ} {h : W → ℝ}

abbrev Candidates (v : P) (g : V → ℝ) (h : W → ℝ) :=
  {r : V ⊗[K] W → ℝ // IsSeminorm v r ∧ ∀ x y, r (x ⊗ₜ y) ≤ g x * h y}

end

/-! ## Contractions -/

/-! ## Descent to a tensor of quotients -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Cauchy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cauchy polynomialization

* Global Cauchy formula for a cycle of circles, with a winding number
  condition.
* Polynomial approximation on a subset with varying norms, **not**
  assumed to be locally constant or continuous. We use a low-degree
  extension hypothesis on individual values on the contours; a weighted
  division controls each Cauchy integrand modulo polynomials, and we
  pass to averages by closed convexity.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle

/-! ## Circle averages -/

variable {c : ℂ} {r : ℝ} {E : Type*} [NormedAddCommGroup E]

variable [NormedSpace ℂ E] {V : Set ℂ}

/-! ## One contour -/

namespace Loop

variable (L : Loop)

def regular (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => (b - L.c) • dslope f z b) L.c L.r

end Loop

/-! ## Cauchy formula -/

/-! ## Approximation -/

end OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Uniformization
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniformization of open sets omitting two points, for localization

For bounded targets, consider projections with analytic inverse branches
as desired, but from a possibly smaller open subset of the disc.
Try to *minimize* the absolute derivative at 0. Pullback through
two-sheeted disc maps branched at omitted points shows that domains of
near minimizers must fill out the disc. Now exhaust the actual target by
bounded targets and take limits, using normality (Schottky), both of
projections and of inverse branches.

No global statements like surjectivity needed. We use the local
disc-lifting property directly instead of covering-space terminology.

Also prove the derivative square-sum estimate for inverse branches
by Bloch and a packing bound.
-/

open Filter Metric Set
open scoped Topology ComplexConjugate

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Disc

variable {U V : Set ℂ} {x z a : ℂ} {f : ℂ → ℂ}

/-! ## Disc automorphisms -/

/-! ## Branch derivative estimates -/

/-! ## Squaring operation -/

variable {b : ℂ}

def ψ (b : ℂ) : ℂ → ℂ := T (b^2) ∘ (T b ^ 2)

/-! ## Approximate projections for bounded targets -/

/-! ## Taking limits -/

structure Approx (U : Set ℂ) (x : ℂ) (p : Ultrafilter ℕ) (W S : ℕ → Set ℂ)
    (F : ℕ → ℂ → ℂ) : Prop where
  cov (n : ℕ) : Cover (W n) x (S n) (F n)
  sub (n : ℕ) : W n ⊆ U
  source {r : ℝ} : r < 1 → ∀ᶠ n in (p : Filter ℕ), ball 0 r ⊆ S n
  target {c : ℂ} {r : ℝ} : ball c r ⊆ U → ∀ᶠ n in (p : Filter ℕ), ball c r ⊆ W n

/-! ## Fibre API and packing estimate -/

open MeasureTheory

end OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Trim
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The trimmed region and estimates for polynomialization

Use circular contours at radii exp(T), exp(-T), and a projecting
disc as constructed in `Weight` for the region with these radii relaxed
by a factor two. This ensures path complexity and growth can later
be controlled. Here we check the weight estimates are still good on
the contours themselves: given a pushforward with suitable cost bound,
we can polynomialize it.
-/

noncomputable section

open Set Metric
open Real (exp)

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Trim

open CircleCycle Poincare

/-! ## Scales -/

variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}

/-! ## Domain -/

/-! ## Contours -/

abbrev Circles (A : Finset ℂ) (R : ℝ) := Option (holes A R)

def curve (T : ℝ) : Circles A R → Loop
  | none => ⟨0, exp T, Real.exp_pos _⟩
  | some a => ⟨a, exp (-T), Real.exp_pos _⟩

def sign : Circles A R → ℂ
  | none => 1
  | some _ => -1

end OAI.NumberTheory.Transcendence.Curves.Kernel.Trim
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Patching
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

section Pull
variable (k A B R : Type) [Field k] [CommRing A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R] [Algebra A B] [Algebra B R] [Algebra A R]
  [IsScalarTower k A B] [IsScalarTower k B R] [IsScalarTower k A R] [IsScalarTower A B R]

attribute [local instance] SMulCommClass.of_commMonoid
open KaehlerDifferential

omit [Algebra k A] [IsScalarTower k A B] [IsScalarTower k A R] in
lemma locForm (s : A) [IsLocalization.Away (algebraMap A B s) R] :
    IsLocalizedModule (Submonoid.powers s) ((omegaPull k B R).restrictScalars A) :=
  IsLocalizedModule.restrictScalars_powers s _

end Pull

open TensorProduct

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Graph
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

section Tree

/-! A tree criterion with just what we'll need. -/

variable {V E : Type} (l r : E → V)

variable {l r}

structure Partial (l r : E → V) (T : Set E) (s : Set V) : Prop where
  ends : ∀ e ∈ T, l e ∈ s ∧ r e ∈ s
  joins : Joins l r T s
  sync : Sync l r T
  card : T.ncard + 1 = s.ncard
  ne : s.Nonempty

end Tree

end Bipartite
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Gauss_Core
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauss fields: basics

Tools for vertical estimates in sections V, N, R (paper 1).

* `OAI.NumberTheory.Transcendence.IsGauss`: a variable inside a normed field having
  the Gauss property over a smaller field.
* `OAI.NumberTheory.Transcendence.gaussAbs`: absolute value on a rational function
  field.

The input field need not carry normed-field instances (e.g. using
different places of one number field).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Polynomial

variable {k : Type*} [Field k]

section

variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)

/-- The Gauss absolute value of a rational function. -/
def gaussAbs : AbsoluteValue (RatFunc k) ℝ :=
  Gauss.fracAbs (Gauss.polyAbs v hv) (Gauss.nonarch_polyAbs v hv) (RatFunc k)

@[simp] theorem gaussAbs_polynomial (f : k[X]) :
    gaussAbs v hv (algebraMap k[X] (RatFunc k) f) = f.gaussNorm v 1 :=
  Gauss.fracAbs_algebraMap _ _ _ _

@[simp] theorem gaussAbs_C (a : k) : gaussAbs v hv (RatFunc.C a) = v a := by
  rw [← RatFunc.algebraMap_C, gaussAbs_polynomial, gaussNorm_C]

@[simp] theorem gaussAbs_algebraMap (a : k) :
    gaussAbs v hv (algebraMap k (RatFunc k) a) = v a :=
  gaussAbs_C v hv a

@[simp] theorem gaussAbs_X : gaussAbs v hv RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, gaussAbs_polynomial, ← monomial_one_one_eq_X, gaussNorm_monomial]
  simp

@[simp] theorem gaussAbs_coe (f : k[X]) : gaussAbs v hv f = f.gaussNorm v 1 :=
  gaussAbs_polynomial v hv f

end

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Deletion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Deletion operators

Preparations for the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.

Here we set up the algebraic differential operators for words, which
delete one letter at a time with a coefficient depending on the two
neighbors. We check their commutation laws locally (via an expansion
at the first two letters useful also later for the doubling argument).
We define the kernel condition: after applying any sequence of certain
deletions and projecting away all auxiliary letters, coefficients are
even. We'll show the kernel condition is stable under more operators,
corresponding roughly to Lemma 12 of Hirose's paper. We show it is stable
under doubling on legal words as well.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence
open Letter

variable {P Q : Poly} {w : W} {a b l : Letter}

/-! ## Deletion -/

variable {p q : Weight}

/-! ## Pure projection -/

/-! ## Local second derivative and commutation -/

/-! ## Kernel

Fix an axis label (X or Y in applications). The kernel imposes that the
projection is even, and likewise after any succession of deletions using
pairs through the axis. -/

variable {n : ℕ}

/-! ## Doubling

Insert X before each letter. We verify that the kernel test survives
doubling (on legal inputs). The local congruence is Hirose's Lemma 10
[cf. (4.2)], here derived by a corner computation.
-/

/-- Off-diagonal this is the pair weight; we adjust one diagonal value. -/
def adjusted (i : Letter) : Weight :=
  fun a b => pair Y i a (if a = Y ∧ b = Y then X else b)

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Torsion_ZHat
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Profinite integers

We use the product of the p-adic integers, with its product topology.
Here we develop its reduction maps and their inverse-limit property.
Also records our name `QZ` for rational numbers mod 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace ZHat
open Function Topology Filter

instance instCharZero : CharZero ZHat := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  constructor
  intro m n h
  simpa using congrArg (proj p) h

end ZHat
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

@[reducible] noncomputable def ec53842_526_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558134685700) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_72 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_82 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160564) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886120004) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_115 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_136 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825848) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558139142148) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862728) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_171 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_173 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_174 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_181 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_182 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_183 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) ec53842_526_1_96

@[reducible] noncomputable def ec53842_526_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94

@[reducible] noncomputable def ec53842_526_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_83

@[reducible] noncomputable def ec53842_526_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_143

@[reducible] noncomputable def ec53842_526_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_66

@[reducible] noncomputable def ec53842_526_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) ec53842_526_1_7

@[reducible] noncomputable def ec53842_526_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) ec53842_526_1_54

@[reducible] noncomputable def ec53842_526_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_5

@[reducible] noncomputable def ec53842_526_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_73

@[reducible] noncomputable def ec53842_526_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) ec53842_526_1_65

@[reducible] noncomputable def ec53842_526_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_68

@[reducible] noncomputable def ec53842_526_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2

@[reducible] noncomputable def ec53842_526_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) ec53842_526_1_62

@[reducible] noncomputable def ec53842_526_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_38

@[reducible] noncomputable def ec53842_526_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_110

@[reducible] noncomputable def ec53842_526_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_34

@[reducible] noncomputable def ec53842_526_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) ec53842_526_1_155

@[reducible] noncomputable def ec53842_526_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_167

@[reducible] noncomputable def ec53842_526_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_44

@[reducible] noncomputable def ec53842_526_1_209 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_94 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec53842_526_1_94

@[reducible] noncomputable def ec53842_526_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_159

@[reducible] noncomputable def ec53842_526_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_14

@[reducible] noncomputable def ec53842_526_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_124

@[reducible] noncomputable def ec53842_526_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_526_1_52

@[reducible] noncomputable def ec53842_526_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886120004) ec53842_526_1_107

@[reducible] noncomputable def ec53842_526_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_109

@[reducible] noncomputable def ec53842_526_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_162

@[reducible] noncomputable def ec53842_526_1_219 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_154) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_154

@[reducible] noncomputable def ec53842_526_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53842_526_1_141

@[reducible] noncomputable def ec53842_526_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_526_1_130

@[reducible] noncomputable def ec53842_526_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_526_1_11

@[reducible] noncomputable def ec53842_526_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_114

@[reducible] noncomputable def ec53842_526_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160564) ec53842_526_1_101

@[reducible] noncomputable def ec53842_526_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_111

@[reducible] noncomputable def ec53842_526_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_103

@[reducible] noncomputable def ec53842_526_1_232 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_109) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec53842_526_1_109

@[reducible] noncomputable def ec53842_526_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_56

@[reducible] noncomputable def ec53842_526_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_63

@[reducible] noncomputable def ec53842_526_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec53842_526_1_50

@[reducible] noncomputable def ec53842_526_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_12

@[reducible] noncomputable def ec53842_526_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_148

@[reducible] noncomputable def ec53842_526_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_161

@[reducible] noncomputable def ec53842_526_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_158

@[reducible] noncomputable def ec53842_526_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_88

@[reducible] noncomputable def ec53842_526_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_526_1_133

@[reducible] noncomputable def ec53842_526_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) ec53842_526_1_165

@[reducible] noncomputable def ec53842_526_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec53842_526_1_79

@[reducible] noncomputable def ec53842_526_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_27

@[reducible] noncomputable def ec53842_526_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862728) ec53842_526_1_151

@[reducible] noncomputable def ec53842_526_1_250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) ec53842_526_1_24

@[reducible] noncomputable def ec53842_526_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec53842_526_1_17

@[reducible] noncomputable def ec53842_526_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_70

@[reducible] noncomputable def ec53842_526_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_77

@[reducible] noncomputable def ec53842_526_1_256 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec53842_526_1_110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_110) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_526_1_110

@[reducible] noncomputable def ec53842_526_1_257 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_526_1_130) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec53842_526_1_130

@[reducible] noncomputable def ec53842_526_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_46

@[reducible] noncomputable def ec53842_526_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_144

@[reducible] noncomputable def ec53842_526_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec53842_526_1_168

@[reducible] noncomputable def ec53842_526_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) ec53842_526_1_35

@[reducible] noncomputable def ec53842_526_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec53842_526_1_28

@[reducible] noncomputable def ec53842_526_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_526_1_58

@[reducible] noncomputable def ec53842_526_1_274 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_114 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_114) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_526_1_114

@[reducible] noncomputable def ec53842_526_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392) ec53842_526_1_78

@[reducible] noncomputable def ec53842_526_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558139142148) ec53842_526_1_145

@[reducible] noncomputable def ec53842_526_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec53842_526_1_163

@[reducible] noncomputable def ec53842_526_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_154

@[reducible] noncomputable def ec53842_526_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_95

@[reducible] noncomputable def ec53842_526_1_280 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_526_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_526_1_105) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec53842_526_1_105

@[reducible] noncomputable def ec53842_526_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_526_1_98

@[reducible] noncomputable def ec53842_526_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_75

@[reducible] noncomputable def ec53842_526_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_49

@[reducible] noncomputable def ec53842_526_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_40

@[reducible] noncomputable def ec53842_526_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_526_1_147

@[reducible] noncomputable def ec53842_526_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_526_1_0

@[reducible] noncomputable def ec53842_526_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_125

@[reducible] noncomputable def ec53842_526_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_90

@[reducible] noncomputable def ec53842_526_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) ec53842_526_1_166

@[reducible] noncomputable def ec53842_526_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_526_1_105

@[reducible] noncomputable def ec53842_526_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) ec53842_526_1_13

@[reducible] noncomputable def ec53842_526_1_292 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_137

@[reducible] noncomputable def ec53842_526_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) ec53842_526_1_19

@[reducible] noncomputable def ec53842_526_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) ec53842_526_1_48

@[reducible] noncomputable def ec53842_526_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) ec53842_526_1_85

@[reducible] noncomputable def ec53842_526_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_76

@[reducible] noncomputable def ec53842_526_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_31

@[reducible] noncomputable def ec53842_526_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) ec53842_526_1_135

@[reducible] noncomputable def ec53842_526_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_32

@[reducible] noncomputable def ec53842_526_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_106

@[reducible] noncomputable def ec53842_526_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) ec53842_526_1_128

@[reducible] noncomputable def ec53842_526_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_526_1_99

@[reducible] noncomputable def ec53842_526_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) ec53842_526_1_18

@[reducible] noncomputable def ec53842_526_1_314 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_181

@[reducible] noncomputable def ec53842_526_1_321 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_171

@[reducible] noncomputable def ec53842_526_1_342 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_183

@[reducible] noncomputable def ec53842_526_1_358 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_182

@[reducible] noncomputable def ec53842_526_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_526_1_213

@[reducible] noncomputable def ec53842_526_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_526_1_281

@[reducible] noncomputable def ec53842_526_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_283

@[reducible] noncomputable def ec53842_526_1_373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_241

@[reducible] noncomputable def ec53842_526_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_526_1_245

@[reducible] noncomputable def ec53842_526_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) ec53842_526_1_267

@[reducible] noncomputable def ec53842_526_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_526_1_290

@[reducible] noncomputable def ec53842_526_1_380 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_292

@[reducible] noncomputable def ec53842_526_1_384 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_279

@[reducible] noncomputable def ec53842_526_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_207

@[reducible] noncomputable def ec53842_526_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_197

@[reducible] noncomputable def ec53842_526_1_388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) ec53842_526_1_301

@[reducible] noncomputable def ec53842_526_1_390 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_186) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec53842_526_1_186

@[reducible] noncomputable def ec53842_526_1_393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) ec53842_526_1_309

@[reducible] noncomputable def ec53842_526_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) ec53842_526_1_185

@[reducible] noncomputable def ec53842_526_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_194

@[reducible] noncomputable def ec53842_526_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278

@[reducible] noncomputable def ec53842_526_1_400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) ec53842_526_1_250

@[reducible] noncomputable def ec53842_526_1_401 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec53842_526_1_247

@[reducible] noncomputable def ec53842_526_1_403 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_526_1_290 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_526_1_290) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec53842_526_1_290

@[reducible] noncomputable def ec53842_526_1_405 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec53842_526_1_203 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_203) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_526_1_203

@[reducible] noncomputable def ec53842_526_1_406 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_213 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_526_1_213) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec53842_526_1_213

@[reducible] noncomputable def ec53842_526_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) ec53842_526_1_293

@[reducible] noncomputable def ec53842_526_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_196

@[reducible] noncomputable def ec53842_526_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_255

@[reducible] noncomputable def ec53842_526_1_413 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_211

@[reducible] noncomputable def ec53842_526_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_238

@[reducible] noncomputable def ec53842_526_1_415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) ec53842_526_1_296

@[reducible] noncomputable def ec53842_526_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_242

@[reducible] noncomputable def ec53842_526_1_419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_287

@[reducible] noncomputable def ec53842_526_1_421 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_227

@[reducible] noncomputable def ec53842_526_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_210

@[reducible] noncomputable def ec53842_526_1_425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_188

@[reducible] noncomputable def ec53842_526_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_240

@[reducible] noncomputable def ec53842_526_1_427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_282

@[reducible] noncomputable def ec53842_526_1_428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_297

@[reducible] noncomputable def ec53842_526_1_429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_243

@[reducible] noncomputable def ec53842_526_1_430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_305

@[reducible] noncomputable def ec53842_526_1_431 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_190

@[reducible] noncomputable def ec53842_526_1_432 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) ec53842_526_1_291

@[reducible] noncomputable def ec53842_526_1_433 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_216

@[reducible] noncomputable def ec53842_526_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_248

@[reducible] noncomputable def ec53842_526_1_439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_189

@[reducible] noncomputable def ec53842_526_1_441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_261

@[reducible] noncomputable def ec53842_526_1_442 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_216) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec53842_526_1_216

@[reducible] noncomputable def ec53842_526_1_443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_204

@[reducible] noncomputable def ec53842_526_1_446 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) ec53842_526_1_191

@[reducible] noncomputable def ec53842_526_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222

@[reducible] noncomputable def ec53842_526_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) ec53842_526_1_246

@[reducible] noncomputable def ec53842_526_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_265

@[reducible] noncomputable def ec53842_526_1_451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_212

@[reducible] noncomputable def ec53842_526_1_453 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_208

@[reducible] noncomputable def ec53842_526_1_455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_203

@[reducible] noncomputable def ec53842_526_1_456 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_193

@[reducible] noncomputable def ec53842_526_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_236

@[reducible] noncomputable def ec53842_526_1_460 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_217

@[reducible] noncomputable def ec53842_526_1_461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_230

@[reducible] noncomputable def ec53842_526_1_463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_308

@[reducible] noncomputable def ec53842_526_1_464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_186

@[reducible] noncomputable def ec53842_526_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_254

@[reducible] noncomputable def ec53842_526_1_471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_284

@[reducible] noncomputable def ec53842_526_1_472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec53842_526_1_266

@[reducible] noncomputable def ec53842_526_1_476 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_224) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_526_1_224

@[reducible] noncomputable def ec53842_526_1_479 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278

@[reducible] noncomputable def ec53842_526_1_480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) ec53842_526_1_294

@[reducible] noncomputable def ec53842_526_1_484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_526_1_285

@[reducible] noncomputable def ec53842_526_1_485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) ec53842_526_1_195

@[reducible] noncomputable def ec53842_526_1_487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_224

@[reducible] noncomputable def ec53842_526_1_488 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186

@[reducible] noncomputable def ec53842_526_1_493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_201

@[reducible] noncomputable def ec53842_526_1_494 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_288

@[reducible] noncomputable def ec53842_526_1_495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_235

@[reducible] noncomputable def ec53842_526_1_496 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_513 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_539 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_577 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_428

@[reducible] noncomputable def ec53842_526_1_580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_431

@[reducible] noncomputable def ec53842_526_1_581 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464

@[reducible] noncomputable def ec53842_526_1_585 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_461

@[reducible] noncomputable def ec53842_526_1_586 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_372

@[reducible] noncomputable def ec53842_526_1_588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_430

@[reducible] noncomputable def ec53842_526_1_590 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_487

@[reducible] noncomputable def ec53842_526_1_591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_384

@[reducible] noncomputable def ec53842_526_1_594 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) ec53842_526_1_485

@[reducible] noncomputable def ec53842_526_1_596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_424

@[reducible] noncomputable def ec53842_526_1_607 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_414

@[reducible] noncomputable def ec53842_526_1_608 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_449

@[reducible] noncomputable def ec53842_526_1_611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433

@[reducible] noncomputable def ec53842_526_1_614 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) ec53842_526_1_407

@[reducible] noncomputable def ec53842_526_1_620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) ec53842_526_1_393

@[reducible] noncomputable def ec53842_526_1_623 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_411

@[reducible] noncomputable def ec53842_526_1_625 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_396

@[reducible] noncomputable def ec53842_526_1_636 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_387

@[reducible] noncomputable def ec53842_526_1_641 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_416

@[reducible] noncomputable def ec53842_526_1_645 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369

@[reducible] noncomputable def ec53842_526_1_646 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_425

@[reducible] noncomputable def ec53842_526_1_647 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_526_1_379 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_526_1_379

@[reducible] noncomputable def ec53842_526_1_650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_441

@[reducible] noncomputable def ec53842_526_1_652 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_526_1_374

@[reducible] noncomputable def ec53842_526_1_654 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_460

@[reducible] noncomputable def ec53842_526_1_655 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec53842_526_1_539

@[reducible] noncomputable def ec53842_526_1_657 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) ec53842_526_1_446

@[reducible] noncomputable def ec53842_526_1_658 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  ec53842_526_1_72 ec53842_526_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec53842_526_1_666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_453

@[reducible] noncomputable def ec53842_526_1_671 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_439

@[reducible] noncomputable def ec53842_526_1_672 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_409

@[reducible] noncomputable def ec53842_526_1_677 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_380

@[reducible] noncomputable def ec53842_526_1_678 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_443

@[reducible] noncomputable def ec53842_526_1_680 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_386

@[reducible] noncomputable def ec53842_526_1_684 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_463

@[reducible] noncomputable def ec53842_526_1_686 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_436

@[reducible] noncomputable def ec53842_526_1_690 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_456

@[reducible] noncomputable def ec53842_526_1_694 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_459

@[reducible] noncomputable def ec53842_526_1_695 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_494

@[reducible] noncomputable def ec53842_526_1_698 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_374 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_526_1_374) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec53842_526_1_374

@[reducible] noncomputable def ec53842_526_1_699 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_526_1_115 ec53842_526_1_173 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_526_1_705 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_470

@[reducible] noncomputable def ec53842_526_1_710 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec53842_526_1_455 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_455) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_526_1_455

@[reducible] noncomputable def ec53842_526_1_712 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_399 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_399) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_399

@[reducible] noncomputable def ec53842_526_1_714 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_373

@[reducible] noncomputable def ec53842_526_1_715 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_471

@[reducible] noncomputable def ec53842_526_1_716 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_413

@[reducible] noncomputable def ec53842_526_1_718 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_427

@[reducible] noncomputable def ec53842_526_1_725 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_451

@[reducible] noncomputable def ec53842_526_1_729 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_419

@[reducible] noncomputable def ec53842_526_1_736 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_495

@[reducible] noncomputable def ec53842_526_1_738 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_487 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_487) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_526_1_487

@[reducible] noncomputable def ec53842_526_1_740 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) ec53842_526_1_415

@[reducible] noncomputable def ec53842_526_1_746 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_399

@[reducible] noncomputable def ec53842_526_1_747 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_426

@[reducible] noncomputable def ec53842_526_1_767 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_540

@[reducible] noncomputable def ec53842_526_1_780 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520

@[reducible] noncomputable def ec53842_526_1_786 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_506

@[reducible] noncomputable def ec53842_526_1_789 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_607

@[reducible] noncomputable def ec53842_526_1_791 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192186960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192186960) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 192186960))

@[reducible] noncomputable def ec53842_526_1_793 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3168999735389658099011939867394048100))

@[reducible] noncomputable def ec53842_526_1_794 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4816360465344682632290504616884))

@[reducible] noncomputable def ec53842_526_1_795 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4792181948952390048795070376884))

@[reducible] noncomputable def ec53842_526_1_797 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417730746647296886625948830100))

@[reducible] noncomputable def ec53842_526_1_799 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_746

@[reducible] noncomputable def ec53842_526_1_800 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) ec53842_526_1_594

@[reducible] noncomputable def ec53842_526_1_801 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_725

@[reducible] noncomputable def ec53842_526_1_808 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_677

@[reducible] noncomputable def ec53842_526_1_810 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5711526544388310391693173161176848664212))

@[reducible] noncomputable def ec53842_526_1_812 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544))

@[reducible] noncomputable def ec53842_526_1_813 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619392))

@[reducible] noncomputable def ec53842_526_1_814 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_588

@[reducible] noncomputable def ec53842_526_1_816 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_690

@[reducible] noncomputable def ec53842_526_1_822 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 39614081257132168798919491623322700))

@[reducible] noncomputable def ec53842_526_1_823 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12808))

@[reducible] noncomputable def ec53842_526_1_824 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825848) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 295147905179352825848))

@[reducible] noncomputable def ec53842_526_1_825 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862984) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862984))

@[reducible] noncomputable def ec53842_526_1_826 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7067404288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7067404288) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7067404288))

@[reducible] noncomputable def ec53842_526_1_827 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475368975085586025587033899021110800))

@[reducible] noncomputable def ec53842_526_1_831 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475337283820580319851995025794662800))

@[reducible] noncomputable def ec53842_526_1_832 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106024) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106024))

@[reducible] noncomputable def ec53842_526_1_834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) ec53842_526_1_657

@[reducible] noncomputable def ec53842_526_1_835 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200335566221169385594257408100))

@[reducible] noncomputable def ec53842_526_1_842 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172))

@[reducible] noncomputable def ec53842_526_1_844 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec53842_526_1_849 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  ec53842_526_1_72 ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec53842_526_1_850 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_680

@[reducible] noncomputable def ec53842_526_1_851 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 967140655691703339817371601500))

@[reducible] noncomputable def ec53842_526_1_852 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5528191440))

@[reducible] noncomputable def ec53842_526_1_856 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_623

@[reducible] noncomputable def ec53842_526_1_857 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 635007951189246000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 635007951189246000008) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 635007951189246000008))

@[reducible] noncomputable def ec53842_526_1_858 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558139142148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558139142148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558139142148) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497558139142148))

@[reducible] noncomputable def ec53842_526_1_859 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7434240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7434240) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7434240))

@[reducible] noncomputable def ec53842_526_1_870 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3333377114562068854484305640304))

@[reducible] noncomputable def ec53842_526_1_872 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_718

@[reducible] noncomputable def ec53842_526_1_874 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000))

@[reducible] noncomputable def ec53842_526_1_876 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26296400))

@[reducible] noncomputable def ec53842_526_1_878 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3868562622766813359269486407200))

@[reducible] noncomputable def ec53842_526_1_879 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1148479528633897716033127401600))

@[reducible] noncomputable def ec53842_526_1_880 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7605903601369376409392542387904087600))

@[reducible] noncomputable def ec53842_526_1_882 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_590

@[reducible] noncomputable def ec53842_526_1_883 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 207691240516092870145196279868536487936100))

@[reducible] noncomputable def ec53842_526_1_884 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_641

@[reducible] noncomputable def ec53842_526_1_887 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec53842_526_1_890 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38685626227668133592694821200))

@[reducible] noncomputable def ec53842_526_1_891 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec53842_526_1_894 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412924))

@[reducible] noncomputable def ec53842_526_1_898 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec53842_526_1_899 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec53842_526_1_901 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 950737950171172051174067798566509800))

@[reducible] noncomputable def ec53842_526_1_902 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5993661440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5993661440) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5993661440))

@[reducible] noncomputable def ec53842_526_1_903 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21970000))

@[reducible] noncomputable def ec53842_526_1_904 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862728) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862728) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862728))

@[reducible] noncomputable def ec53842_526_1_905 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 571152654438831039169317316117685443333600))

@[reducible] noncomputable def ec53842_526_1_907 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29273413366476476689592274127200))

@[reducible] noncomputable def ec53842_526_1_908 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec53842_526_1_909 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19342813113834066796347432032))

@[reducible] noncomputable def ec53842_526_1_910 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9550513974955570480696532803200) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9550513974955570480696532803200))

@[reducible] noncomputable def ec53842_526_1_912 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_636

@[reducible] noncomputable def ec53842_526_1_914 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2596148429267413814405987803026017485300))

@[reducible] noncomputable def ec53842_526_1_921 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25961484292674138144059878005349298999600))

@[reducible] noncomputable def ec53842_526_1_923 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_729

@[reducible] noncomputable def ec53842_526_1_924 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_650

@[reducible] noncomputable def ec53842_526_1_926 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_526_1_115 ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_526_1_928 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec53842_526_1_930 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419433040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419433040) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419433040))

@[reducible] noncomputable def ec53842_526_1_932 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24173680689014124978735173160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24173680689014124978735173160) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24173680689014124978735173160))

@[reducible] noncomputable def ec53842_526_1_933 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771718000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771718000800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925819614629174771718000800))

@[reducible] noncomputable def ec53842_526_1_934 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_671

@[reducible] noncomputable def ec53842_526_1_937 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160564) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160564) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160564))

@[reducible] noncomputable def ec53842_526_1_938 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652

@[reducible] noncomputable def ec53842_526_1_939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) ec53842_526_1_614

@[reducible] noncomputable def ec53842_526_1_940 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7605903601369376409392542387904908800))

@[reducible] noncomputable def ec53842_526_1_946 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_580

@[reducible] noncomputable def ec53842_526_1_948 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178167202800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178167202800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4352132950612665029178167202800))

@[reducible] noncomputable def ec53842_526_1_951 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118842243771396506396758474870001600))

@[reducible] noncomputable def ec53842_526_1_952 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_672

@[reducible] noncomputable def ec53842_526_1_954 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 168363582464))

@[reducible] noncomputable def ec53842_526_1_956 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23643642967101374839131786929836025446500))

@[reducible] noncomputable def ec53842_526_1_957 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_695

@[reducible] noncomputable def ec53842_526_1_960 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1204090116336170658072626156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1204090116336170658072626156) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1204090116336170658072626156))

@[reducible] noncomputable def ec53842_526_1_961 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_646

@[reducible] noncomputable def ec53842_526_1_963 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_590 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_590) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_526_1_590

@[reducible] noncomputable def ec53842_526_1_964 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46137348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46137348) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46137348))

@[reducible] noncomputable def ec53842_526_1_967 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036))

@[reducible] noncomputable def ec53842_526_1_968 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1038459371706965525762395120218935400))

@[reducible] noncomputable def ec53842_526_1_969 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352))

@[reducible] noncomputable def ec53842_526_1_970 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_746 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_746) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_746

@[reducible] noncomputable def ec53842_526_1_977 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_654

@[reducible] noncomputable def ec53842_526_1_981 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_577

@[reducible] noncomputable def ec53842_526_1_983 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 552812744))

@[reducible] noncomputable def ec53842_526_1_985 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_585

@[reducible] noncomputable def ec53842_526_1_986 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_684

@[reducible] noncomputable def ec53842_526_1_987 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 380295180044290304077334745635880980))

@[reducible] noncomputable def ec53842_526_1_988 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4401568460319631897754735851913885018459400))

@[reducible] noncomputable def ec53842_526_1_990 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558134685700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558134685700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558134685700) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497558134685700))

@[reducible] noncomputable def ec53842_526_1_993 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_714

@[reducible] noncomputable def ec53842_526_1_995 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851639229258349543436001200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851639229258349543436001200) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417851639229258349543436001200))

@[reducible] noncomputable def ec53842_526_1_997 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96094800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96094800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96094800))

@[reducible] noncomputable def ec53842_526_1_998 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872))

@[reducible] noncomputable def ec53842_526_1_999 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec53842_526_1_1000 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802825035503772799794651732738048100))

@[reducible] noncomputable def ec53842_526_1_1004 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12980583690011919650772781861921947648100))

@[reducible] noncomputable def ec53842_526_1_1006 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350391355958890400))

@[reducible] noncomputable def ec53842_526_1_1007 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 494383734089009466610515255009216960))

@[reducible] noncomputable def ec53842_526_1_1009 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec53842_526_1_1017 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2701680341736413912086309326251636300))

@[reducible] noncomputable def ec53842_526_1_1018 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_747

@[reducible] noncomputable def ec53842_526_1_1019 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_666

@[reducible] noncomputable def ec53842_526_1_1021 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_591

@[reducible] noncomputable def ec53842_526_1_1022 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583495434360008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583495434360008) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24178516392292583495434360008))

@[reducible] noncomputable def ec53842_526_1_1024 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700))

@[reducible] noncomputable def ec53842_526_1_1027 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886120004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886120004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886120004) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886120004))

@[reducible] noncomputable def ec53842_526_1_1057 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_808

@[reducible] noncomputable def ec53842_526_1_1060 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_981

@[reducible] noncomputable def ec53842_526_1_1087 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_850

@[reducible] noncomputable def ec53842_526_1_1098 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_814

@[reducible] noncomputable def ec53842_526_1_1110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_977

@[reducible] noncomputable def ec53842_526_1_1119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_94 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  ec53842_526_1_209 ec53842_526_1_563

@[reducible] noncomputable def ec53842_526_1_1136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_985

@[reducible] noncomputable def ec53842_526_1_1142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_923

@[reducible] noncomputable def ec53842_526_1_1147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1021

@[reducible] noncomputable def ec53842_526_1_1150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_799

@[reducible] noncomputable def ec53842_526_1_1158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_872

@[reducible] noncomputable def ec53842_526_1_1159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_882 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_882

@[reducible] noncomputable def ec53842_526_1_1172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1018

@[reducible] noncomputable def ec53842_526_1_1181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_946

@[reducible] noncomputable def ec53842_526_1_1185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_856

@[reducible] noncomputable def ec53842_526_1_1188 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_799 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_799) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_799

@[reducible] noncomputable def ec53842_526_1_1193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_1019

@[reducible] noncomputable def ec53842_526_1_1205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_526_1_115 ec53842_526_1_563 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_526_1_1218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_961

@[reducible] noncomputable def ec53842_526_1_1241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1150

@[reducible] noncomputable def ec53842_526_1_1246 :
    Real :=
  ec53842_526_1_655 ec53842_526_1_321

@[reducible] noncomputable def ec53842_526_1_1256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_1142

@[reducible] noncomputable def ec53842_526_1_1311 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1150) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1150

@[reducible] noncomputable def ec53842_526_1_1318 :
    Real :=
  ec53842_526_1_655 ec53842_526_1_358

@[reducible] noncomputable def ec53842_526_1_1329 :
    Real :=
  ec53842_526_1_655 ec53842_526_1_342

@[reducible] noncomputable def ec53842_526_1_1357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1218

@[reducible] noncomputable def ec53842_526_1_1388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1241

@[reducible] noncomputable def ec53842_526_1_1419 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1241 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1241) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1241

@[reducible] noncomputable def ec53842_526_1_1423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1357

@[reducible] noncomputable def ec53842_526_1_1508 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  ec53842_526_1_209 ec53842_526_1_179 ec53842_526_1_699

@[reducible] noncomputable def ec53842_526_1_1510 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_114) :=
  ec53842_526_1_274 ec53842_526_1_180 ec53842_526_1_658

@[reducible] noncomputable def ec53842_526_1_1524 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1388 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1388) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1388

@[reducible] noncomputable def ec53842_526_1_1564 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1388

@[reducible] noncomputable def ec53842_526_1_1597 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_526_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) ec53842_526_1_11 ec53842_526_1_173 ec53842_526_1_812

@[reducible] noncomputable def ec53842_526_1_1599 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5993661440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) ec53842_526_1_166) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5993661440) ec53842_526_1_166 ec53842_526_1_171 ec53842_526_1_902

@[reducible] noncomputable def ec53842_526_1_1601 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec53842_526_1_163) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec53842_526_1_163 ec53842_526_1_180 ec53842_526_1_891

@[reducible] noncomputable def ec53842_526_1_1602 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_109) :=
  ec53842_526_1_232 ec53842_526_1_180 ec53842_526_1_928

@[reducible] noncomputable def ec53842_526_1_1603 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_526_1_147) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) ec53842_526_1_147 ec53842_526_1_182 ec53842_526_1_876

@[reducible] noncomputable def ec53842_526_1_1605 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec53842_526_1_79) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec53842_526_1_79 ec53842_526_1_181 ec53842_526_1_874

@[reducible] noncomputable def ec53842_526_1_1606 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec53842_526_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) ec53842_526_1_50 ec53842_526_1_173 ec53842_526_1_823

@[reducible] noncomputable def ec53842_526_1_1607 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160564) ec53842_526_1_101) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160564) ec53842_526_1_101 ec53842_526_1_182 ec53842_526_1_937

@[reducible] noncomputable def ec53842_526_1_1608 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7434240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) ec53842_526_1_155) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7434240) ec53842_526_1_155 ec53842_526_1_182 ec53842_526_1_859

@[reducible] noncomputable def ec53842_526_1_1610 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec53842_526_1_168) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) ec53842_526_1_168 ec53842_526_1_171 ec53842_526_1_903

@[reducible] noncomputable def ec53842_526_1_1611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) ec53842_526_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106024) ec53842_526_1_13 ec53842_526_1_182 ec53842_526_1_832

@[reducible] noncomputable def ec53842_526_1_1612 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_526_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) ec53842_526_1_0 ec53842_526_1_182 ec53842_526_1_954

@[reducible] noncomputable def ec53842_526_1_1638 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576

@[reducible] noncomputable def ec53842_526_1_1656 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1564 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1564) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1564

@[reducible] noncomputable def ec53842_526_1_1661 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1564

@[reducible] noncomputable def ec53842_526_1_1675 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_1576

@[reducible] noncomputable def ec53842_526_1_1696 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_526_1_1576

@[reducible] noncomputable def ec53842_526_1_1761 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1661

@[reducible] noncomputable def ec53842_526_1_1776 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1661 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1661) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1661

@[reducible] noncomputable def ec53842_526_1_1804 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_1822 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) ec53842_526_1_135) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862984) ec53842_526_1_135 ec53842_526_1_496 ec53842_526_1_825

@[reducible] noncomputable def ec53842_526_1_1824 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96094800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) ec53842_526_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96094800) ec53842_526_1_24 ec53842_526_1_513 ec53842_526_1_997

@[reducible] noncomputable def ec53842_526_1_1825 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_526_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899

@[reducible] noncomputable def ec53842_526_1_1827 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178167202800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_103) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178167202800) ec53842_526_1_103 ec53842_526_1_513 ec53842_526_1_948

@[reducible] noncomputable def ec53842_526_1_1830 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) ec53842_526_1_49 ec53842_526_1_513 ec53842_526_1_851

@[reducible] noncomputable def ec53842_526_1_1831 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_76) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_76 ec53842_526_1_513 ec53842_526_1_914

@[reducible] noncomputable def ec53842_526_1_1835 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_106) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_106 ec53842_526_1_513 ec53842_526_1_940

@[reducible] noncomputable def ec53842_526_1_1837 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_137) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_137 ec53842_526_1_513 ec53842_526_1_880

@[reducible] noncomputable def ec53842_526_1_1838 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) ec53842_526_1_44 ec53842_526_1_513 ec53842_526_1_795

@[reducible] noncomputable def ec53842_526_1_1840 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_125) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) ec53842_526_1_125 ec53842_526_1_513 ec53842_526_1_879

@[reducible] noncomputable def ec53842_526_1_1843 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_154) :=
  ec53842_526_1_219 ec53842_526_1_513 ec53842_526_1_1004

@[reducible] noncomputable def ec53842_526_1_1844 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419433040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) ec53842_526_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419433040) ec53842_526_1_48 ec53842_526_1_513 ec53842_526_1_930

@[reducible] noncomputable def ec53842_526_1_1850 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192186960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) ec53842_526_1_96) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192186960) ec53842_526_1_96 ec53842_526_1_513 ec53842_526_1_791

@[reducible] noncomputable def ec53842_526_1_1852 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_526_1_133) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999

@[reducible] noncomputable def ec53842_526_1_1853 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_56 ec53842_526_1_513 ec53842_526_1_905

@[reducible] noncomputable def ec53842_526_1_1855 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_526_1_98) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) ec53842_526_1_98 ec53842_526_1_496 ec53842_526_1_998

@[reducible] noncomputable def ec53842_526_1_1856 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_66 ec53842_526_1_513 ec53842_526_1_907

@[reducible] noncomputable def ec53842_526_1_1857 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_77) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_77 ec53842_526_1_513 ec53842_526_1_822

@[reducible] noncomputable def ec53842_526_1_1858 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_88) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_88 ec53842_526_1_513 ec53842_526_1_810

@[reducible] noncomputable def ec53842_526_1_1859 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_83) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_83 ec53842_526_1_513 ec53842_526_1_883

@[reducible] noncomputable def ec53842_526_1_1862 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_161) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_161 ec53842_526_1_513 ec53842_526_1_951

@[reducible] noncomputable def ec53842_526_1_1863 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_162) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) ec53842_526_1_162 ec53842_526_1_513 ec53842_526_1_794

@[reducible] noncomputable def ec53842_526_1_1864 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_95) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_95 ec53842_526_1_513 ec53842_526_1_1017

@[reducible] noncomputable def ec53842_526_1_1865 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) ec53842_526_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) ec53842_526_1_35 ec53842_526_1_513 ec53842_526_1_852

@[reducible] noncomputable def ec53842_526_1_1906 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1761 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1761) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1761

@[reducible] noncomputable def ec53842_526_1_1907 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1761

@[reducible] noncomputable def ec53842_526_1_1974 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_488 ec53842_526_1_1508

@[reducible] noncomputable def ec53842_526_1_1989 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec53842_526_1_1804

@[reducible] noncomputable def ec53842_526_1_2000 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec53842_526_1_1638 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec53842_526_1_2045 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160564) ec53842_526_1_226 ec53842_526_1_1607

@[reducible] noncomputable def ec53842_526_1_2090 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1907

@[reducible] noncomputable def ec53842_526_1_2100 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1907 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1907) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1907

@[reducible] noncomputable def ec53842_526_1_2155 :
    Real → Real :=
  ec53842_526_1_473 ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_2175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2090

@[reducible] noncomputable def ec53842_526_1_2223 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2090 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2090) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2090

@[reducible] noncomputable def ec53842_526_1_2260 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_224) :=
  ec53842_526_1_476 ec53842_526_1_173 ec53842_526_1_1510

@[reducible] noncomputable def ec53842_526_1_2272 :
    Real :=
  ec53842_526_1_655 ec53842_526_1_1675

@[reducible] noncomputable def ec53842_526_1_2287 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) ec53842_526_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) ec53842_526_1_18 ec53842_526_1_1318 ec53842_526_1_983

@[reducible] noncomputable def ec53842_526_1_2306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825

@[reducible] noncomputable def ec53842_526_1_2319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_526_1_130) :=
  ec53842_526_1_257 ec53842_526_1_1246 ec53842_526_1_1009

@[reducible] noncomputable def ec53842_526_1_2324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec53842_526_1_247) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec53842_526_1_247 ec53842_526_1_180 ec53842_526_1_1605

@[reducible] noncomputable def ec53842_526_1_2335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2175

@[reducible] noncomputable def ec53842_526_1_2356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_526_1_223) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) ec53842_526_1_223 ec53842_526_1_179 ec53842_526_1_1597

@[reducible] noncomputable def ec53842_526_1_2360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_526_1_285) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) ec53842_526_1_285 ec53842_526_1_180 ec53842_526_1_1603

@[reducible] noncomputable def ec53842_526_1_2361 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_526_1_130) :=
  ec53842_526_1_257 ec53842_526_1_1329 ec53842_526_1_1009

@[reducible] noncomputable def ec53842_526_1_2363 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec53842_526_1_237) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) ec53842_526_1_237 ec53842_526_1_179 ec53842_526_1_1606

@[reducible] noncomputable def ec53842_526_1_2372 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) ec53842_526_1_291) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106024) ec53842_526_1_291 ec53842_526_1_180 ec53842_526_1_1611

@[reducible] noncomputable def ec53842_526_1_2382 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_526_1_130) :=
  ec53842_526_1_257 ec53842_526_1_1318 ec53842_526_1_1009

@[reducible] noncomputable def ec53842_526_1_2392 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2175 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2175) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2175

@[reducible] noncomputable def ec53842_526_1_2419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec53842_526_1_266) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) ec53842_526_1_266 ec53842_526_1_180 ec53842_526_1_1610

@[reducible] noncomputable def ec53842_526_1_2440 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec53842_526_1_1989 ec53842_526_1_314

@[reducible] noncomputable def ec53842_526_1_2482 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335

@[reducible] noncomputable def ec53842_526_1_2610 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec53842_526_1_126) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec53842_526_1_126 ec53842_526_1_179 ec53842_526_1_2000

@[reducible] noncomputable def ec53842_526_1_2678 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_526_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844

@[reducible] noncomputable def ec53842_526_1_2687 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  ec53842_526_1_209 ec53842_526_1_1576 ec53842_526_1_926

@[reducible] noncomputable def ec53842_526_1_2699 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec53842_526_1_767 ec53842_526_1_1989

@[reducible] noncomputable def ec53842_526_1_2708 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_167) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) ec53842_526_1_167 ec53842_526_1_1638 ec53842_526_1_987

@[reducible] noncomputable def ec53842_526_1_2717 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec53842_526_1_149) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898

@[reducible] noncomputable def ec53842_526_1_2731 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) ec53842_526_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) ec53842_526_1_19 ec53842_526_1_1638 ec53842_526_1_890

@[reducible] noncomputable def ec53842_526_1_2741 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec53842_526_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908

@[reducible] noncomputable def ec53842_526_1_2745 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec53842_526_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969

@[reducible] noncomputable def ec53842_526_1_2747 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_75 ec53842_526_1_1638 ec53842_526_1_1000

@[reducible] noncomputable def ec53842_526_1_2756 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) ec53842_526_1_68 ec53842_526_1_1638 ec53842_526_1_831

@[reducible] noncomputable def ec53842_526_1_2757 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53842_526_1_141) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887

@[reducible] noncomputable def ec53842_526_1_2761 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec53842_526_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec53842_526_1_28 ec53842_526_1_1638 ec53842_526_1_1024

@[reducible] noncomputable def ec53842_526_1_2762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2 ec53842_526_1_1638 ec53842_526_1_968

@[reducible] noncomputable def ec53842_526_1_2776 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_109) :=
  ec53842_526_1_232 ec53842_526_1_1638 ec53842_526_1_928

@[reducible] noncomputable def ec53842_526_1_2778 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_148) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_148 ec53842_526_1_1638 ec53842_526_1_793

@[reducible] noncomputable def ec53842_526_1_2938 :
    Real :=
  ec53842_526_1_655 ec53842_526_1_2440

@[reducible] noncomputable def ec53842_526_1_3038 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5993661440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) ec53842_526_1_289) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5993661440) ec53842_526_1_289 ec53842_526_1_1246 ec53842_526_1_1599

@[reducible] noncomputable def ec53842_526_1_3052 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_526_1_286) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) ec53842_526_1_286 ec53842_526_1_1318 ec53842_526_1_1612

@[reducible] noncomputable def ec53842_526_1_3158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec53842_526_1_401) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec53842_526_1_401 ec53842_526_1_179 ec53842_526_1_2324

@[reducible] noncomputable def ec53842_526_1_3159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec53842_526_1_472) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) ec53842_526_1_472 ec53842_526_1_173 ec53842_526_1_2419

@[reducible] noncomputable def ec53842_526_1_3163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) ec53842_526_1_432) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106024) ec53842_526_1_432 ec53842_526_1_173 ec53842_526_1_2372

@[reducible] noncomputable def ec53842_526_1_3164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_526_1_484) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) ec53842_526_1_484 ec53842_526_1_173 ec53842_526_1_2360

@[reducible] noncomputable def ec53842_526_1_3225 :
    Real :=
  ec53842_526_1_655 ec53842_526_1_2699

@[reducible] noncomputable def ec53842_526_1_3269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_526_1_130) :=
  ec53842_526_1_257 ec53842_526_1_2272 ec53842_526_1_1009

@[reducible] noncomputable def ec53842_526_1_3282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec53842_526_1_1675 ec53842_526_1_1989

@[reducible] noncomputable def ec53842_526_1_3354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_216) :=
  ec53842_526_1_442 ec53842_526_1_180 ec53842_526_1_2776

@[reducible] noncomputable def ec53842_526_1_3357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec53842_526_1_268) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec53842_526_1_268 ec53842_526_1_179 ec53842_526_1_2761

@[reducible] noncomputable def ec53842_526_1_3360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53842_526_1_221) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757

@[reducible] noncomputable def ec53842_526_1_3363 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec53842_526_1_277) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec53842_526_1_277 ec53842_526_1_1638 ec53842_526_1_1601

@[reducible] noncomputable def ec53842_526_1_3364 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_216) :=
  ec53842_526_1_442 ec53842_526_1_1638 ec53842_526_1_1602

@[reducible] noncomputable def ec53842_526_1_3366 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7434240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) ec53842_526_1_206) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7434240) ec53842_526_1_206 ec53842_526_1_1638 ec53842_526_1_1608

@[reducible] noncomputable def ec53842_526_1_3500 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_279) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_279 ec53842_526_1_1638 ec53842_526_1_1864

@[reducible] noncomputable def ec53842_526_1_3501 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178167202800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_230) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178167202800) ec53842_526_1_230 ec53842_526_1_1638 ec53842_526_1_1827

@[reducible] noncomputable def ec53842_526_1_3504 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278) :=
  ec53842_526_1_479 ec53842_526_1_1638 ec53842_526_1_1843

@[reducible] noncomputable def ec53842_526_1_3508 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_297) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_297 ec53842_526_1_1638 ec53842_526_1_1831

@[reducible] noncomputable def ec53842_526_1_3510 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96094800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) ec53842_526_1_250) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96094800) ec53842_526_1_250 ec53842_526_1_1638 ec53842_526_1_1824

@[reducible] noncomputable def ec53842_526_1_3512 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_235) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_235 ec53842_526_1_1638 ec53842_526_1_1853

@[reducible] noncomputable def ec53842_526_1_3513 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_255) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_255 ec53842_526_1_1638 ec53842_526_1_1857

@[reducible] noncomputable def ec53842_526_1_3514 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_308) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_308 ec53842_526_1_1638 ec53842_526_1_1835

@[reducible] noncomputable def ec53842_526_1_3516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_241) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_241 ec53842_526_1_1638 ec53842_526_1_1862

@[reducible] noncomputable def ec53842_526_1_3519 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_526_1_245) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852

@[reducible] noncomputable def ec53842_526_1_3520 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) ec53842_526_1_301) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862984) ec53842_526_1_301 ec53842_526_1_1696 ec53842_526_1_1822

@[reducible] noncomputable def ec53842_526_1_3522 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419433040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) ec53842_526_1_294) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419433040) ec53842_526_1_294 ec53842_526_1_1638 ec53842_526_1_1844

@[reducible] noncomputable def ec53842_526_1_3523 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_188) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_188 ec53842_526_1_1638 ec53842_526_1_1859

@[reducible] noncomputable def ec53842_526_1_3525 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) ec53842_526_1_267) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) ec53842_526_1_267 ec53842_526_1_1638 ec53842_526_1_1865

@[reducible] noncomputable def ec53842_526_1_3528 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192186960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) ec53842_526_1_185) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192186960) ec53842_526_1_185 ec53842_526_1_1638 ec53842_526_1_1850

@[reducible] noncomputable def ec53842_526_1_3529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_526_1_281) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) ec53842_526_1_281 ec53842_526_1_1696 ec53842_526_1_1855

@[reducible] noncomputable def ec53842_526_1_3533 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_287) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) ec53842_526_1_287 ec53842_526_1_1638 ec53842_526_1_1840

@[reducible] noncomputable def ec53842_526_1_3673 :
    Real :=
  ec53842_526_1_655 ec53842_526_1_3282

@[reducible] noncomputable def ec53842_526_1_3747 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7067404288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) ec53842_526_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7067404288) ec53842_526_1_62 ec53842_526_1_2938 ec53842_526_1_826

@[reducible] noncomputable def ec53842_526_1_3764 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_526_1_130) :=
  ec53842_526_1_257 ec53842_526_1_2938 ec53842_526_1_1009

@[reducible] noncomputable def ec53842_526_1_3900 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_526_1_130) :=
  ec53842_526_1_257 ec53842_526_1_3225 ec53842_526_1_1009

@[reducible] noncomputable def ec53842_526_1_3918 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46137348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) ec53842_526_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46137348) ec53842_526_1_54 ec53842_526_1_3225 ec53842_526_1_964

@[reducible] noncomputable def ec53842_526_1_4079 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_196) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) ec53842_526_1_196 ec53842_526_1_1804 ec53842_526_1_2756

@[reducible] noncomputable def ec53842_526_1_4095 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_207) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) ec53842_526_1_207 ec53842_526_1_1804 ec53842_526_1_2708

@[reducible] noncomputable def ec53842_526_1_4125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7067404288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) ec53842_526_1_200) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7067404288) ec53842_526_1_200 ec53842_526_1_181 ec53842_526_1_3747

@[reducible] noncomputable def ec53842_526_1_4236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_526_1_130) :=
  ec53842_526_1_257 ec53842_526_1_3673 ec53842_526_1_1009

@[reducible] noncomputable def ec53842_526_1_4251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_526_1_213) :=
  ec53842_526_1_406 ec53842_526_1_2272 ec53842_526_1_2678

@[reducible] noncomputable def ec53842_526_1_4353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46137348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) ec53842_526_1_192) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46137348) ec53842_526_1_192 ec53842_526_1_540 ec53842_526_1_3918

@[reducible] noncomputable def ec53842_526_1_4591 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_419) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) ec53842_526_1_419 ec53842_526_1_1804 ec53842_526_1_3533

@[reducible] noncomputable def ec53842_526_1_4829 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_526_1_213) :=
  ec53842_526_1_406 ec53842_526_1_3673 ec53842_526_1_2678

@[reducible] noncomputable def ec53842_526_1_5117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_425) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_425 ec53842_526_1_3673 ec53842_526_1_3523

@[reducible] noncomputable def ec53842_526_1_6445 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

@[reducible] noncomputable def ec53842_526_1_6500 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6434 s ec53842_526_1_786

@[reducible] noncomputable def ec53842_526_1_6504 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1761 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1761) :=
  fun (B : Real) ↦ ec53842_526_1_1906 (ec53842_526_1_6445 B)

@[reducible] noncomputable def ec53842_526_1_6522 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)

@[reducible] noncomputable def ec53842_526_1_6523 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)

@[reducible] noncomputable def ec53842_526_1_6554 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)

@[reducible] noncomputable def ec53842_526_1_6574 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_2155 (ec53842_526_1_6480 s)

@[reducible] noncomputable def ec53842_526_1_6577 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6433 s)

@[reducible] noncomputable def ec53842_526_1_6580 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6444 p)

@[reducible] noncomputable def ec53842_526_1_6584 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2090 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2090) :=
  fun (s : Nat) ↦ ec53842_526_1_2223 (ec53842_526_1_6537 s)

@[reducible] noncomputable def ec53842_526_1_6597 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_2155 (ec53842_526_1_6472 s)

@[reducible] noncomputable def ec53842_526_1_6611 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6453 s)

@[reducible] noncomputable def ec53842_526_1_6633 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6496 s)

@[reducible] noncomputable def ec53842_526_1_6634 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s)

@[reducible] noncomputable def ec53842_526_1_6647 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s)

@[reducible] noncomputable def ec53842_526_1_6649 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s)

@[reducible] noncomputable def ec53842_526_1_6650 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6502 s)

@[reducible] noncomputable def ec53842_526_1_6654 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_373) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_373 (ec53842_526_1_140 s) ec53842_526_1_3516

@[reducible] noncomputable def ec53842_526_1_6658 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6544 s)

@[reducible] noncomputable def ec53842_526_1_6659 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6526 s)

@[reducible] noncomputable def ec53842_526_1_6667 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_114) :=
  fun (s : Nat) ↦ ec53842_526_1_274 (ec53842_526_1_6526 s) ec53842_526_1_849

@[reducible] noncomputable def ec53842_526_1_6670 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6498 s)

@[reducible] noncomputable def ec53842_526_1_6672 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6469 s)

@[reducible] noncomputable def ec53842_526_1_6675 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6480 s)

@[reducible] noncomputable def ec53842_526_1_6677 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6531 s)

@[reducible] noncomputable def ec53842_526_1_6678 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6553 s ec53842_526_1_780

@[reducible] noncomputable def ec53842_526_1_6683 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6473 s)

@[reducible] noncomputable def ec53842_526_1_6687 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)

@[reducible] noncomputable def ec53842_526_1_6691 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6519 b inst)

@[reducible] noncomputable def ec53842_526_1_6694 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6544 s)

@[reducible] noncomputable def ec53842_526_1_6706 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6519 b inst)

@[reducible] noncomputable def ec53842_526_1_6707 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6513 s)

@[reducible] noncomputable def ec53842_526_1_6712 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6479 s)

@[reducible] noncomputable def ec53842_526_1_6713 :
    Nat.Primes → Real → Real :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_473 (ec53842_526_1_6554 p)

@[reducible] noncomputable def ec53842_526_1_6714 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6509 s)

@[reducible] noncomputable def ec53842_526_1_6717 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6537 s)

@[reducible] noncomputable def ec53842_526_1_6721 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6576 s ec53842_526_1_780

@[reducible] noncomputable def ec53842_526_1_6723 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6500 s)

@[reducible] noncomputable def ec53842_526_1_6726 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)

@[reducible] noncomputable def ec53842_526_1_6728 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6513 s)

@[reducible] noncomputable def ec53842_526_1_6734 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6472 s)

@[reducible] noncomputable def ec53842_526_1_6753 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6597 s)

@[reducible] noncomputable def ec53842_526_1_6755 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6609 s)

@[reducible] noncomputable def ec53842_526_1_6760 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)

@[reducible] noncomputable def ec53842_526_1_6762 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)

@[reducible] noncomputable def ec53842_526_1_6768 :
    Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_399) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_712 (ec53842_526_1_6554 p) ec53842_526_1_3504

@[reducible] noncomputable def ec53842_526_1_6772 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6602 s)

@[reducible] noncomputable def ec53842_526_1_6775 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6586 s)

@[reducible] noncomputable def ec53842_526_1_6779 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)

@[reducible] noncomputable def ec53842_526_1_6780 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6561 s)

@[reducible] noncomputable def ec53842_526_1_6789 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6607 s)

@[reducible] noncomputable def ec53842_526_1_6790 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6574 s)

@[reducible] noncomputable def ec53842_526_1_6794 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s)

@[reducible] noncomputable def ec53842_526_1_6804 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2175 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2175) :=
  fun (s : Nat) ↦ ec53842_526_1_2392 (ec53842_526_1_6717 s)

@[reducible] noncomputable def ec53842_526_1_6810 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_463) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_463 (ec53842_526_1_6523 s) ec53842_526_1_3514

@[reducible] noncomputable def ec53842_526_1_6814 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6726 s)

@[reducible] noncomputable def ec53842_526_1_6829 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1661 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1661) :=
  fun (s : Nat) ↦ ec53842_526_1_1776 (ec53842_526_1_6760 s)

@[reducible] noncomputable def ec53842_526_1_6835 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_428) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_428 (ec53842_526_1_6526 s) ec53842_526_1_3508

@[reducible] noncomputable def ec53842_526_1_6837 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s)

@[reducible] noncomputable def ec53842_526_1_6845 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825848) ec53842_526_1_142) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825848) ec53842_526_1_142 (ec53842_526_1_6529 s) ec53842_526_1_824

@[reducible] noncomputable def ec53842_526_1_6847 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec53842_526_1_17) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) ec53842_526_1_17 (ec53842_526_1_6522 s) ec53842_526_1_842

@[reducible] noncomputable def ec53842_526_1_6853 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392) ec53842_526_1_78) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392) ec53842_526_1_78 (ec53842_526_1_6529 s) ec53842_526_1_813

@[reducible] noncomputable def ec53842_526_1_6860 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) ec53842_526_1_55) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) ec53842_526_1_55 (ec53842_526_1_6529 s) ec53842_526_1_894

@[reducible] noncomputable def ec53842_526_1_6862 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6721 s)

@[reducible] noncomputable def ec53842_526_1_6864 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_115 (ec53842_526_1_6607 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_526_1_6866 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6647 s)

@[reducible] noncomputable def ec53842_526_1_6868 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s)

@[reducible] noncomputable def ec53842_526_1_6874 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6646 b inst)

@[reducible] noncomputable def ec53842_526_1_6880 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_646) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_646 (ec53842_526_1_6523 s) ec53842_526_1_5117

@[reducible] noncomputable def ec53842_526_1_6886 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862728) ec53842_526_1_151) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862728) ec53842_526_1_151 (ec53842_526_1_6522 s) ec53842_526_1_904

@[reducible] noncomputable def ec53842_526_1_6888 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6772 s)

@[reducible] noncomputable def ec53842_526_1_6891 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_111) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) ec53842_526_1_111 (ec53842_526_1_6500 s) ec53842_526_1_827

@[reducible] noncomputable def ec53842_526_1_6893 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_136 (ec53842_526_1_6607 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec53842_526_1_6911 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) ec53842_526_1_388) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862984) ec53842_526_1_388 (ec53842_526_1_6577 s) ec53842_526_1_3520

@[reducible] noncomputable def ec53842_526_1_6918 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6794 s)

@[reducible] noncomputable def ec53842_526_1_6921 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  fun (s : Nat) ↦ ec53842_526_1_1119 (ec53842_526_1_6864 s)

@[reducible] noncomputable def ec53842_526_1_6922 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)

@[reducible] noncomputable def ec53842_526_1_6927 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6761 s p)

@[reducible] noncomputable def ec53842_526_1_6930 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)

@[reducible] noncomputable def ec53842_526_1_6932 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)

@[reducible] noncomputable def ec53842_526_1_6937 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  fun (s : Nat) ↦ ec53842_526_1_209 (ec53842_526_1_6747 s) ec53842_526_1_1205

@[reducible] noncomputable def ec53842_526_1_6945 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_34) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_34 (ec53842_526_1_6611 s) ec53842_526_1_956

@[reducible] noncomputable def ec53842_526_1_6946 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6802 s B)

@[reducible] noncomputable def ec53842_526_1_6952 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)

@[reducible] noncomputable def ec53842_526_1_6955 :
    (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  fun (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1) (ec53842_526_1_6519 b inst) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804))

@[reducible] noncomputable def ec53842_526_1_6956 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)

@[reducible] noncomputable def ec53842_526_1_6971 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_197) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_197 (ec53842_526_1_6659 s) ec53842_526_1_2762

@[reducible] noncomputable def ec53842_526_1_6973 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886120004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886120004) ec53842_526_1_107) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886120004) ec53842_526_1_107 (ec53842_526_1_6675 s) ec53842_526_1_1027

@[reducible] noncomputable def ec53842_526_1_6974 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_409) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) ec53842_526_1_409 (ec53842_526_1_6634 s) ec53842_526_1_4079

@[reducible] noncomputable def ec53842_526_1_6979 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6572 s (ec53842_526_1_6580 p)

@[reducible] noncomputable def ec53842_526_1_6980 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1204090116336170658072626156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) ec53842_526_1_165) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1204090116336170658072626156) ec53842_526_1_165 (ec53842_526_1_6694 s) ec53842_526_1_960

@[reducible] noncomputable def ec53842_526_1_6982 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_292) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_292 (ec53842_526_1_6728 s) ec53842_526_1_1837

@[reducible] noncomputable def ec53842_526_1_6983 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_115 (ec53842_526_1_6747 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_526_1_6985 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178167202800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_461) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178167202800) ec53842_526_1_461 (ec53842_526_1_6714 s) ec53842_526_1_3501

@[reducible] noncomputable def ec53842_526_1_6986 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_386) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) ec53842_526_1_386 (ec53842_526_1_6634 s) ec53842_526_1_4095

@[reducible] noncomputable def ec53842_526_1_6987 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6572 s (ec53842_526_1_6554 p)

@[reducible] noncomputable def ec53842_526_1_6989 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7673841750725358078882689837321420900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7673841750725358078882689837321420900) (nat_lit 1) (ec53842_526_1_6611 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7673841750725358078882689837321420900))

@[reducible] noncomputable def ec53842_526_1_6990 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_526_1_374) :=
  fun (s : Nat) ↦ ec53842_526_1_698 (ec53842_526_1_6814 s) ec53842_526_1_3519

@[reducible] noncomputable def ec53842_526_1_6992 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_384) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_384 (ec53842_526_1_6659 s) ec53842_526_1_3500

@[reducible] noncomputable def ec53842_526_1_6993 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_240) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_240 (ec53842_526_1_6723 s) ec53842_526_1_2778

@[reducible] noncomputable def ec53842_526_1_6998 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6713 p (ec53842_526_1_6516 s)

@[reducible] noncomputable def ec53842_526_1_6999 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_526_1_99) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec53842_526_1_99 (ec53842_526_1_6647 s) ec53842_526_1_967

@[reducible] noncomputable def ec53842_526_1_7001 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583495434360008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) ec53842_526_1_85) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583495434360008) ec53842_526_1_85 (ec53842_526_1_6650 s) ec53842_526_1_1022

@[reducible] noncomputable def ec53842_526_1_7002 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_411) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_411 (ec53842_526_1_6659 s) ec53842_526_1_3513

@[reducible] noncomputable def ec53842_526_1_7003 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_14) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) ec53842_526_1_14 (ec53842_526_1_6677 s) ec53842_526_1_909

@[reducible] noncomputable def ec53842_526_1_7006 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_282) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_282 (ec53842_526_1_6723 s) ec53842_526_1_2747

@[reducible] noncomputable def ec53842_526_1_7009 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771718000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) ec53842_526_1_7) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771718000800) ec53842_526_1_7 (ec53842_526_1_6717 s) ec53842_526_1_933

@[reducible] noncomputable def ec53842_526_1_7012 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_90) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_90 (ec53842_526_1_6721 s) ec53842_526_1_901

@[reducible] noncomputable def ec53842_526_1_7013 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851639229258349543436001200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) ec53842_526_1_65) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851639229258349543436001200) ec53842_526_1_65 (ec53842_526_1_6650 s) ec53842_526_1_995

@[reducible] noncomputable def ec53842_526_1_7016 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_143) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_143 (ec53842_526_1_6659 s) ec53842_526_1_988

@[reducible] noncomputable def ec53842_526_1_7017 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 635007951189246000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_5) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 635007951189246000008) ec53842_526_1_5 (ec53842_526_1_6658 s) ec53842_526_1_857

@[reducible] noncomputable def ec53842_526_1_7019 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_526_1_105) :=
  fun (s : Nat) ↦ ec53842_526_1_280 ec53842_526_1_563 (ec53842_526_1_6893 s)

@[reducible] noncomputable def ec53842_526_1_7020 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) ec53842_526_1_293) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) ec53842_526_1_293 (ec53842_526_1_6712 s) ec53842_526_1_2731

@[reducible] noncomputable def ec53842_526_1_7022 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_136 (ec53842_526_1_6747 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec53842_526_1_7025 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_72 (ec53842_526_1_6780 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec53842_526_1_7026 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1564 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1564) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_1656 (ec53842_526_1_6946 s B)

@[reducible] noncomputable def ec53842_526_1_7027 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24173680689014124978735173160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) ec53842_526_1_128) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24173680689014124978735173160) ec53842_526_1_128 (ec53842_526_1_6734 s) ec53842_526_1_932

@[reducible] noncomputable def ec53842_526_1_7038 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_190) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_190 (ec53842_526_1_6753 s) ec53842_526_1_1856

@[reducible] noncomputable def ec53842_526_1_7041 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) (nat_lit 1) (ec53842_526_1_6675 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166990868560060))

@[reducible] noncomputable def ec53842_526_1_7045 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) (nat_lit 1) (ec53842_526_1_6650 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200335566221169385594152550500))

@[reducible] noncomputable def ec53842_526_1_7047 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558139142148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558139142148) ec53842_526_1_145) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558139142148) ec53842_526_1_145 (ec53842_526_1_6794 s) ec53842_526_1_858

@[reducible] noncomputable def ec53842_526_1_7058 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558134685700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558134685700) ec53842_526_1_43) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558134685700) ec53842_526_1_43 (ec53842_526_1_6794 s) ec53842_526_1_990

@[reducible] noncomputable def ec53842_526_1_7063 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_115 (ec53842_526_1_6890 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_526_1_7074 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_495) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_495 (ec53842_526_1_6789 s) ec53842_526_1_3512

@[reducible] noncomputable def ec53842_526_1_7083 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_115 (ec53842_526_1_6956 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_526_1_7084 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6976 s p)

@[reducible] noncomputable def ec53842_526_1_7086 :
    (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_32) :=
  fun (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_32 (ec53842_526_1_6874 b inst) ec53842_526_1_870

@[reducible] noncomputable def ec53842_526_1_7087 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_73) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) ec53842_526_1_73 (ec53842_526_1_6837 s) ec53842_526_1_1006

@[reducible] noncomputable def ec53842_526_1_7099 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_115 (ec53842_526_1_6946 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_526_1_7101 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) ec53842_526_1_378) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) ec53842_526_1_378 (ec53842_526_1_6814 s) ec53842_526_1_3525

@[reducible] noncomputable def ec53842_526_1_7103 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6987 s p)

@[reducible] noncomputable def ec53842_526_1_7104 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) ec53842_526_1_311) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) ec53842_526_1_311 (ec53842_526_1_6814 s) ec53842_526_1_2287

@[reducible] noncomputable def ec53842_526_1_7105 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192186960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) ec53842_526_1_395) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192186960) ec53842_526_1_395 (ec53842_526_1_6814 s) ec53842_526_1_3528

@[reducible] noncomputable def ec53842_526_1_7106 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_729) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) ec53842_526_1_729 (ec53842_526_1_6868 s) ec53842_526_1_4591

@[reducible] noncomputable def ec53842_526_1_7114 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6978 s)

@[reducible] noncomputable def ec53842_526_1_7115 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_208) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) ec53842_526_1_208 (ec53842_526_1_6862 s) ec53842_526_1_1838

@[reducible] noncomputable def ec53842_526_1_7116 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6529 s) (ec53842_526_1_6794 s)

@[reducible] noncomputable def ec53842_526_1_7119 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_82 (ec53842_526_1_6930 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec53842_526_1_7120 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96094800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) ec53842_526_1_400) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96094800) ec53842_526_1_400 (ec53842_526_1_6814 s) ec53842_526_1_3510

@[reducible] noncomputable def ec53842_526_1_7122 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419433040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) ec53842_526_1_480) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419433040) ec53842_526_1_480 (ec53842_526_1_6814 s) ec53842_526_1_3522

@[reducible] noncomputable def ec53842_526_1_7124 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6888 s (ec53842_526_1_6519 b inst)

@[reducible] noncomputable def ec53842_526_1_7125 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_217) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) ec53842_526_1_217 (ec53842_526_1_6862 s) ec53842_526_1_1863

@[reducible] noncomputable def ec53842_526_1_7128 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_12) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_12 (ec53842_526_1_6862 s) ec53842_526_1_835

@[reducible] noncomputable def ec53842_526_1_7129 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) (nat_lit 1) (ec53842_526_1_6790 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086856004400))

@[reducible] noncomputable def ec53842_526_1_7130 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6998 s p)

@[reducible] noncomputable def ec53842_526_1_7134 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_227) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) ec53842_526_1_227 ec53842_526_1_1638 (ec53842_526_1_6891 s)

@[reducible] noncomputable def ec53842_526_1_7135 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_526_1_371) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) ec53842_526_1_371 (ec53842_526_1_6866 s) ec53842_526_1_3529

@[reducible] noncomputable def ec53842_526_1_7168 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_27) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_27 (ec53842_526_1_6927 s p) ec53842_526_1_1007

@[reducible] noncomputable def ec53842_526_1_7184 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) (nat_lit 1) (ec53842_526_1_6946 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 198070406285660843994597457926556200))

@[reducible] noncomputable def ec53842_526_1_7186 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_189) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_189 ec53842_526_1_513 (ec53842_526_1_7016 s)

@[reducible] noncomputable def ec53842_526_1_7188 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7124 s b inst)

@[reducible] noncomputable def ec53842_526_1_7194 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392) ec53842_526_1_275) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392) ec53842_526_1_275 (ec53842_526_1_6433 s) (ec53842_526_1_6853 s)

@[reducible] noncomputable def ec53842_526_1_7195 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_427) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_427 ec53842_526_1_1804 (ec53842_526_1_7006 s)

@[reducible] noncomputable def ec53842_526_1_7196 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_154) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_219 (ec53842_526_1_7130 s p) ec53842_526_1_1004

@[reducible] noncomputable def ec53842_526_1_7197 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_426) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_426 ec53842_526_1_1804 (ec53842_526_1_6993 s)

@[reducible] noncomputable def ec53842_526_1_7198 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7673841750725358078882689837321420900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_159) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_159 ec53842_526_1_335 (ec53842_526_1_6989 s)

@[reducible] noncomputable def ec53842_526_1_7199 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 635007951189246000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_193) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 635007951189246000008) ec53842_526_1_193 ec53842_526_1_1576 (ec53842_526_1_7017 s)

@[reducible] noncomputable def ec53842_526_1_7202 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) (nat_lit 1) (ec53842_526_1_6952 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3147138140822320538567311360))

@[reducible] noncomputable def ec53842_526_1_7203 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_224) :=
  fun (s : Nat) ↦ ec53842_526_1_476 (ec53842_526_1_6747 s) (ec53842_526_1_6667 s)

@[reducible] noncomputable def ec53842_526_1_7204 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_211) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) ec53842_526_1_211 ec53842_526_1_496 (ec53842_526_1_7003 s)

@[reducible] noncomputable def ec53842_526_1_7208 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851639229258349543436001200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) ec53842_526_1_195) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851639229258349543436001200) ec53842_526_1_195 ec53842_526_1_1638 (ec53842_526_1_7013 s)

@[reducible] noncomputable def ec53842_526_1_7210 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771718000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) ec53842_526_1_191) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771718000800) ec53842_526_1_191 ec53842_526_1_1638 (ec53842_526_1_7009 s)

@[reducible] noncomputable def ec53842_526_1_7211 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_288) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_288 ec53842_526_1_513 (ec53842_526_1_7012 s)

@[reducible] noncomputable def ec53842_526_1_7213 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_680) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) ec53842_526_1_680 ec53842_526_1_3225 (ec53842_526_1_6986 s)

@[reducible] noncomputable def ec53842_526_1_7220 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_186) :=
  fun (s : Nat) ↦ ec53842_526_1_390 (ec53842_526_1_6607 s) (ec53842_526_1_6937 s)

@[reducible] noncomputable def ec53842_526_1_7227 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_72 (ec53842_526_1_7114 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec53842_526_1_7250 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_114) :=
  fun (s : Nat) ↦ ec53842_526_1_274 (ec53842_526_1_6509 s) (ec53842_526_1_7025 s)

@[reducible] noncomputable def ec53842_526_1_7255 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_70) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_70 ec53842_526_1_335 (ec53842_526_1_7045 s)

@[reducible] noncomputable def ec53842_526_1_7258 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_144) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) ec53842_526_1_144 ec53842_526_1_335 (ec53842_526_1_7041 s)

@[reducible] noncomputable def ec53842_526_1_7266 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p)

@[reducible] noncomputable def ec53842_526_1_7271 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_238) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_238 ec53842_526_1_1638 (ec53842_526_1_7128 s)

@[reducible] noncomputable def ec53842_526_1_7287 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7200 s B)

@[reducible] noncomputable def ec53842_526_1_7290 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_158) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) ec53842_526_1_158 (ec53842_526_1_7130 s p) ec53842_526_1_878

@[reducible] noncomputable def ec53842_526_1_7300 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_124) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) ec53842_526_1_124 (ec53842_526_1_7130 s p) ec53842_526_1_797

@[reducible] noncomputable def ec53842_526_1_7303 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  fun (s : Nat) ↦ ec53842_526_1_209 (ec53842_526_1_6607 s) (ec53842_526_1_6983 s)

@[reducible] noncomputable def ec53842_526_1_7304 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_63) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9550513974955570480696532803200) ec53842_526_1_63 (ec53842_526_1_7103 s p) ec53842_526_1_910

@[reducible] noncomputable def ec53842_526_1_7308 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_526_1_105) :=
  fun (s : Nat) ↦ ec53842_526_1_280 (ec53842_526_1_6607 s) (ec53842_526_1_7022 s)

@[reducible] noncomputable def ec53842_526_1_7311 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_453) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) ec53842_526_1_453 ec53842_526_1_1638 (ec53842_526_1_7115 s)

@[reducible] noncomputable def ec53842_526_1_7313 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_460) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) ec53842_526_1_460 ec53842_526_1_1638 (ec53842_526_1_7125 s)

@[reducible] noncomputable def ec53842_526_1_7314 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_38) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) ec53842_526_1_38 ec53842_526_1_335 (ec53842_526_1_7129 s)

@[reducible] noncomputable def ec53842_526_1_7315 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862728) ec53842_526_1_249) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862728) ec53842_526_1_249 (ec53842_526_1_6577 s) (ec53842_526_1_6886 s)

@[reducible] noncomputable def ec53842_526_1_7317 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_283) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) ec53842_526_1_283 (ec53842_526_1_7103 s p) ec53842_526_1_1830

@[reducible] noncomputable def ec53842_526_1_7321 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_479 ec53842_526_1_513 (ec53842_526_1_7196 s p)

@[reducible] noncomputable def ec53842_526_1_7337 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_186) :=
  fun (s : Nat) ↦ ec53842_526_1_390 (ec53842_526_1_6747 s) (ec53842_526_1_6921 s)

@[reducible] noncomputable def ec53842_526_1_7343 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_684) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_684 (ec53842_526_1_6726 s) (ec53842_526_1_6810 s)

@[reducible] noncomputable def ec53842_526_1_7346 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7219 s p)

@[reducible] noncomputable def ec53842_526_1_7349 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1204090116336170658072626156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) ec53842_526_1_246) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1204090116336170658072626156) ec53842_526_1_246 (ec53842_526_1_6523 s) (ec53842_526_1_6980 s)

@[reducible] noncomputable def ec53842_526_1_7351 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_577) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_577 (ec53842_526_1_6659 s) (ec53842_526_1_6835 s)

@[reducible] noncomputable def ec53842_526_1_7355 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec53842_526_1_252) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) ec53842_526_1_252 (ec53842_526_1_6647 s) (ec53842_526_1_6847 s)

@[reducible] noncomputable def ec53842_526_1_7356 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_961) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_961 (ec53842_526_1_6726 s) (ec53842_526_1_6880 s)

@[reducible] noncomputable def ec53842_526_1_7360 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886120004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886120004) ec53842_526_1_215) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886120004) ec53842_526_1_215 (ec53842_526_1_6522 s) (ec53842_526_1_6973 s)

@[reducible] noncomputable def ec53842_526_1_7368 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_431) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_431 (ec53842_526_1_6500 s) (ec53842_526_1_7038 s)

@[reducible] noncomputable def ec53842_526_1_7371 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_526_1_290) :=
  fun (s : Nat) ↦ ec53842_526_1_403 ec53842_526_1_563 (ec53842_526_1_7308 s)

@[reducible] noncomputable def ec53842_526_1_7374 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_40) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) ec53842_526_1_40 ec53842_526_1_335 (ec53842_526_1_7184 s B)

@[reducible] noncomputable def ec53842_526_1_7377 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_186) :=
  fun (s : Nat) ↦ ec53842_526_1_390 ec53842_526_1_563 (ec53842_526_1_7303 s)

@[reducible] noncomputable def ec53842_526_1_7378 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_399) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_712 ec53842_526_1_1638 (ec53842_526_1_7321 s p)

@[reducible] noncomputable def ec53842_526_1_7380 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_526_1_290) :=
  fun (s : Nat) ↦ ec53842_526_1_403 (ec53842_526_1_6747 s) (ec53842_526_1_7019 s)

@[reducible] noncomputable def ec53842_526_1_7381 :
    (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec53842_526_1_146) :=
  fun (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec53842_526_1_146 (ec53842_526_1_6646 b inst) (ec53842_526_1_6955 b inst)

@[reducible] noncomputable def ec53842_526_1_7382 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 635007951189246000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_456) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 635007951189246000008) ec53842_526_1_456 ec53842_526_1_2272 (ec53842_526_1_7199 s)

@[reducible] noncomputable def ec53842_526_1_7383 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7673841750725358078882689837321420900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_210) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_210 ec53842_526_1_1638 (ec53842_526_1_7198 s)

@[reducible] noncomputable def ec53842_526_1_7386 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_718) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_718 ec53842_526_1_3673 (ec53842_526_1_7195 s)

@[reducible] noncomputable def ec53842_526_1_7403 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_623) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_623 (ec53842_526_1_6678 s) (ec53842_526_1_7002 s)

@[reducible] noncomputable def ec53842_526_1_7404 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_380) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_380 (ec53842_526_1_6721 s) (ec53842_526_1_6982 s)

@[reducible] noncomputable def ec53842_526_1_7409 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_254) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_254 ec53842_526_1_1638 (ec53842_526_1_7255 s)

@[reducible] noncomputable def ec53842_526_1_7418 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_209 (ec53842_526_1_6750 s B) (ec53842_526_1_7063 s B)

@[reducible] noncomputable def ec53842_526_1_7422 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_204) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_204 (ec53842_526_1_6762 p) (ec53842_526_1_6945 s)

@[reducible] noncomputable def ec53842_526_1_7423 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_421) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) ec53842_526_1_421 (ec53842_526_1_6523 s) (ec53842_526_1_7134 s)

@[reducible] noncomputable def ec53842_526_1_7426 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583495434360008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) ec53842_526_1_296) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583495434360008) ec53842_526_1_296 (ec53842_526_1_6717 s) (ec53842_526_1_7001 s)

@[reducible] noncomputable def ec53842_526_1_7429 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) ec53842_526_1_407) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) ec53842_526_1_407 (ec53842_526_1_6633 s) (ec53842_526_1_7020 s)

@[reducible] noncomputable def ec53842_526_1_7432 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_387) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_387 (ec53842_526_1_6678 s) (ec53842_526_1_6971 s)

@[reducible] noncomputable def ec53842_526_1_7434 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_591) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_591 (ec53842_526_1_6678 s) (ec53842_526_1_6992 s)

@[reducible] noncomputable def ec53842_526_1_7437 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24173680689014124978735173160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) ec53842_526_1_309) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24173680689014124978735173160) ec53842_526_1_309 (ec53842_526_1_6683 s) (ec53842_526_1_7027 s)

@[reducible] noncomputable def ec53842_526_1_7441 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_414) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_414 ec53842_526_1_1804 (ec53842_526_1_7271 s)

@[reducible] noncomputable def ec53842_526_1_7443 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_654) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) ec53842_526_1_654 ec53842_526_1_1804 (ec53842_526_1_7313 s)

@[reducible] noncomputable def ec53842_526_1_7444 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_212) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) ec53842_526_1_212 ec53842_526_1_513 (ec53842_526_1_7300 s p)

@[reducible] noncomputable def ec53842_526_1_7445 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_242) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) ec53842_526_1_242 ec53842_526_1_513 (ec53842_526_1_7290 s p)

@[reducible] noncomputable def ec53842_526_1_7451 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_746) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_970 (ec53842_526_1_7103 s p) (ec53842_526_1_6768 p)

@[reducible] noncomputable def ec53842_526_1_7454 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_31) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_31 (ec53842_526_1_7266 s p) ec53842_526_1_921

@[reducible] noncomputable def ec53842_526_1_7459 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_666) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) ec53842_526_1_666 ec53842_526_1_1804 (ec53842_526_1_7311 s)

@[reducible] noncomputable def ec53842_526_1_7460 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_209 (ec53842_526_1_6760 s) (ec53842_526_1_7099 s B)

@[reducible] noncomputable def ec53842_526_1_7466 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_110) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_256 (ec53842_526_1_6779 s) (ec53842_526_1_7119 s B)

@[reducible] noncomputable def ec53842_526_1_7471 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_236) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9550513974955570480696532803200) ec53842_526_1_236 ec53842_526_1_513 (ec53842_526_1_7304 s p)

@[reducible] noncomputable def ec53842_526_1_7472 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_487) :=
  fun (s : Nat) ↦ ec53842_526_1_738 (ec53842_526_1_6607 s) (ec53842_526_1_7203 s)

@[reducible] noncomputable def ec53842_526_1_7488 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_194) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) ec53842_526_1_194 (ec53842_526_1_6712 s) (ec53842_526_1_7087 s)

@[reducible] noncomputable def ec53842_526_1_7489 :
    (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_305) :=
  fun (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_305 (ec53842_526_1_6691 b inst) (ec53842_526_1_7086 b inst)

@[reducible] noncomputable def ec53842_526_1_7490 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_526_1_310) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec53842_526_1_310 (ec53842_526_1_6866 s) (ec53842_526_1_6999 s)

@[reducible] noncomputable def ec53842_526_1_7492 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_714) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_714 (ec53842_526_1_7084 s p) (ec53842_526_1_6654 s)

@[reducible] noncomputable def ec53842_526_1_7495 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178167202800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_585) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178167202800) ec53842_526_1_585 (ec53842_526_1_6862 s) (ec53842_526_1_6985 s)

@[reducible] noncomputable def ec53842_526_1_7502 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_46) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) ec53842_526_1_46 (ec53842_526_1_6611 s) (ec53842_526_1_7202 s)

@[reducible] noncomputable def ec53842_526_1_7505 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_923) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) ec53842_526_1_923 (ec53842_526_1_6753 s) (ec53842_526_1_7106 s)

@[reducible] noncomputable def ec53842_526_1_7508 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_580) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_580 ec53842_526_1_1638 (ec53842_526_1_7368 s)

@[reducible] noncomputable def ec53842_526_1_7511 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_82 (ec53842_526_1_7401 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec53842_526_1_7513 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_590) :=
  fun (s : Nat) ↦ ec53842_526_1_963 ec53842_526_1_563 (ec53842_526_1_7472 s)

@[reducible] noncomputable def ec53842_526_1_7514 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_209 (ec53842_526_1_6932 s) (ec53842_526_1_7083 s p)

@[reducible] noncomputable def ec53842_526_1_7533 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_746) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_970 (ec53842_526_1_6523 s) (ec53842_526_1_7378 s p)

@[reducible] noncomputable def ec53842_526_1_7535 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_224) :=
  fun (s : Nat) ↦ ec53842_526_1_476 (ec53842_526_1_6772 s) (ec53842_526_1_7250 s)

@[reducible] noncomputable def ec53842_526_1_7538 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771718000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) ec53842_526_1_446) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771718000800) ec53842_526_1_446 (ec53842_526_1_6650 s) (ec53842_526_1_7210 s)

@[reducible] noncomputable def ec53842_526_1_7540 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_413) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) ec53842_526_1_413 (ec53842_526_1_6675 s) (ec53842_526_1_7204 s)

@[reducible] noncomputable def ec53842_526_1_7542 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7494 s p B)

@[reducible] noncomputable def ec53842_526_1_7543 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851639229258349543436001200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) ec53842_526_1_485) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851639229258349543436001200) ec53842_526_1_485 (ec53842_526_1_6717 s) (ec53842_526_1_7208 s)

@[reducible] noncomputable def ec53842_526_1_7544 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558139142148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558139142148) ec53842_526_1_276) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558139142148) ec53842_526_1_276 (ec53842_526_1_6918 s) (ec53842_526_1_7047 s)

@[reducible] noncomputable def ec53842_526_1_7545 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_677) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_677 ec53842_526_1_1638 (ec53842_526_1_7404 s)

@[reducible] noncomputable def ec53842_526_1_7546 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_747) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_747 (ec53842_526_1_6717 s) (ec53842_526_1_7197 s)

@[reducible] noncomputable def ec53842_526_1_7547 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_439) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_439 (ec53842_526_1_6678 s) (ec53842_526_1_7186 s)

@[reducible] noncomputable def ec53842_526_1_7549 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_636) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_636 (ec53842_526_1_140 s) (ec53842_526_1_7432 s)

@[reducible] noncomputable def ec53842_526_1_7550 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_451) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) ec53842_526_1_451 ec53842_526_1_1638 (ec53842_526_1_7444 s p)

@[reducible] noncomputable def ec53842_526_1_7559 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_265) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) ec53842_526_1_265 (ec53842_526_1_6672 s) (ec53842_526_1_7258 s)

@[reducible] noncomputable def ec53842_526_1_7560 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_203) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_405 (ec53842_526_1_6445 B) (ec53842_526_1_7466 s B)

@[reducible] noncomputable def ec53842_526_1_7562 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_186) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_390 (ec53842_526_1_6445 B) (ec53842_526_1_7460 s B)

@[reducible] noncomputable def ec53842_526_1_7563 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_416) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) ec53842_526_1_416 ec53842_526_1_1638 (ec53842_526_1_7445 s p)

@[reducible] noncomputable def ec53842_526_1_7570 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_494) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_494 (ec53842_526_1_6862 s) (ec53842_526_1_7211 s)

@[reducible] noncomputable def ec53842_526_1_7574 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_872) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_872 (ec53842_526_1_6523 s) (ec53842_526_1_7386 s)

@[reducible] noncomputable def ec53842_526_1_7577 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178167202800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_985) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178167202800) ec53842_526_1_985 ec53842_526_1_1804 (ec53842_526_1_7495 s)

@[reducible] noncomputable def ec53842_526_1_7580 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_396) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) ec53842_526_1_396 ec53842_526_1_1638 (ec53842_526_1_7488 s)

@[reducible] noncomputable def ec53842_526_1_7581 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 635007951189246000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_690) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 635007951189246000008) ec53842_526_1_690 (ec53842_526_1_6522 s) (ec53842_526_1_7382 s)

@[reducible] noncomputable def ec53842_526_1_7582 :
    (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_430) :=
  fun (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_430 ec53842_526_1_1696 (ec53842_526_1_7489 b inst)

@[reducible] noncomputable def ec53842_526_1_7584 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_981) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_981 (ec53842_526_1_6678 s) (ec53842_526_1_7351 s)

@[reducible] noncomputable def ec53842_526_1_7587 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_850) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) ec53842_526_1_850 (ec53842_526_1_6952 s) (ec53842_526_1_7213 s)

@[reducible] noncomputable def ec53842_526_1_7592 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_372) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) ec53842_526_1_372 (ec53842_526_1_6762 p) (ec53842_526_1_7317 s p)

@[reducible] noncomputable def ec53842_526_1_7593 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583495434360008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) ec53842_526_1_415) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583495434360008) ec53842_526_1_415 (ec53842_526_1_6523 s) (ec53842_526_1_7426 s)

@[reducible] noncomputable def ec53842_526_1_7596 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) ec53842_526_1_614) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) ec53842_526_1_614 (ec53842_526_1_6523 s) (ec53842_526_1_7429 s)

@[reducible] noncomputable def ec53842_526_1_7599 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_248) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_248 (ec53842_526_1_6979 s p) (ec53842_526_1_7168 s p)

@[reducible] noncomputable def ec53842_526_1_7600 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24173680689014124978735173160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) ec53842_526_1_393) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24173680689014124978735173160) ec53842_526_1_393 (ec53842_526_1_6522 s) (ec53842_526_1_7437 s)

@[reducible] noncomputable def ec53842_526_1_7601 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1204090116336170658072626156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) ec53842_526_1_448) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1204090116336170658072626156) ec53842_526_1_448 (ec53842_526_1_6726 s) (ec53842_526_1_7349 s)

@[reducible] noncomputable def ec53842_526_1_7602 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_261) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) ec53842_526_1_261 ec53842_526_1_335 (ec53842_526_1_7502 s)

@[reducible] noncomputable def ec53842_526_1_7606 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_110) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_256 (ec53842_526_1_6486 s B) (ec53842_526_1_7511 s B)

@[reducible] noncomputable def ec53842_526_1_7608 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1018) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1018 ec53842_526_1_2938 (ec53842_526_1_7546 s)

@[reducible] noncomputable def ec53842_526_1_7609 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_671) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_671 ec53842_526_1_1638 (ec53842_526_1_7547 s)

@[reducible] noncomputable def ec53842_526_1_7610 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_672) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) ec53842_526_1_672 (ec53842_526_1_7188 s b inst) (ec53842_526_1_6974 s)

@[reducible] noncomputable def ec53842_526_1_7611 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_243) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_243 (ec53842_526_1_7542 s p B) ec53842_526_1_1858

@[reducible] noncomputable def ec53842_526_1_7612 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_716) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) ec53842_526_1_716 ec53842_526_1_1696 (ec53842_526_1_7540 s)

@[reducible] noncomputable def ec53842_526_1_7620 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_114) :=
  fun (s : Nat) ↦ ec53842_526_1_274 (ec53842_526_1_7116 s) (ec53842_526_1_7227 s)

@[reducible] noncomputable def ec53842_526_1_7621 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1218) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1218 (ec53842_526_1_6868 s) (ec53842_526_1_7356 s)

@[reducible] noncomputable def ec53842_526_1_7622 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_799) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_1188 (ec53842_526_1_6762 p) (ec53842_526_1_7451 s p)

@[reducible] noncomputable def ec53842_526_1_7623 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_284) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) ec53842_526_1_284 (ec53842_526_1_6760 s) (ec53842_526_1_7374 s B)

@[reducible] noncomputable def ec53842_526_1_7624 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_449) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) ec53842_526_1_449 ec53842_526_1_496 (ec53842_526_1_7559 s)

@[reducible] noncomputable def ec53842_526_1_7626 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7673841750725358078882689837321420900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_424) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_424 (ec53842_526_1_6753 s) (ec53842_526_1_7383 s)

@[reducible] noncomputable def ec53842_526_1_7628 :
    (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_588) :=
  fun (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_588 ec53842_526_1_183 (ec53842_526_1_7582 b inst)

@[reducible] noncomputable def ec53842_526_1_7629 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_1019) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) ec53842_526_1_1019 (ec53842_526_1_6634 s) (ec53842_526_1_7459 s)

@[reducible] noncomputable def ec53842_526_1_7630 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_695) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_695 ec53842_526_1_1638 (ec53842_526_1_7570 s)

@[reducible] noncomputable def ec53842_526_1_7635 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_607) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_607 (ec53842_526_1_6634 s) (ec53842_526_1_7441 s)

@[reducible] noncomputable def ec53842_526_1_7638 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_799) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_1188 (ec53842_526_1_6554 p) (ec53842_526_1_7533 s p)

@[reducible] noncomputable def ec53842_526_1_7640 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_977) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) ec53842_526_1_977 (ec53842_526_1_6670 s) (ec53842_526_1_7443 s)

@[reducible] noncomputable def ec53842_526_1_7643 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_586) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) ec53842_526_1_586 ec53842_526_1_1638 (ec53842_526_1_7592 s p)

@[reducible] noncomputable def ec53842_526_1_7645 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_459) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9550513974955570480696532803200) ec53842_526_1_459 (ec53842_526_1_6762 p) (ec53842_526_1_7471 s p)

@[reducible] noncomputable def ec53842_526_1_7646 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_487) :=
  fun (s : Nat) ↦ ec53842_526_1_738 (ec53842_526_1_6728 s) (ec53842_526_1_7535 s)

@[reducible] noncomputable def ec53842_526_1_7647 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_912) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_912 (ec53842_526_1_6453 s) (ec53842_526_1_7549 s)

@[reducible] noncomputable def ec53842_526_1_7648 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_856) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_856 (ec53842_526_1_6868 s) (ec53842_526_1_7403 s)

@[reducible] noncomputable def ec53842_526_1_7650 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851639229258349543436001200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) ec53842_526_1_594) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851639229258349543436001200) ec53842_526_1_594 (ec53842_526_1_6523 s) (ec53842_526_1_7543 s)

@[reducible] noncomputable def ec53842_526_1_7653 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1021) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1021 (ec53842_526_1_6868 s) (ec53842_526_1_7434 s)

@[reducible] noncomputable def ec53842_526_1_7654 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771718000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) ec53842_526_1_657) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771718000800) ec53842_526_1_657 (ec53842_526_1_6523 s) (ec53842_526_1_7538 s)

@[reducible] noncomputable def ec53842_526_1_7656 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_470) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_470 (ec53842_526_1_6862 s) (ec53842_526_1_7409 s)

@[reducible] noncomputable def ec53842_526_1_7657 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_441) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) ec53842_526_1_441 ec53842_526_1_1576 (ec53842_526_1_7602 s)

@[reducible] noncomputable def ec53842_526_1_7659 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_201) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) ec53842_526_1_201 (ec53842_526_1_7130 s p) (ec53842_526_1_7314 s)

@[reducible] noncomputable def ec53842_526_1_7664 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_946) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_946 (ec53842_526_1_6723 s) (ec53842_526_1_7508 s)

@[reducible] noncomputable def ec53842_526_1_7665 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_993) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_993 (ec53842_526_1_6753 s) (ec53842_526_1_7492 s p)

@[reducible] noncomputable def ec53842_526_1_7666 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_1142) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) ec53842_526_1_1142 (ec53842_526_1_6694 s) (ec53842_526_1_7505 s)

@[reducible] noncomputable def ec53842_526_1_7671 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_608) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) ec53842_526_1_608 ec53842_526_1_1696 (ec53842_526_1_7624 s)

@[reducible] noncomputable def ec53842_526_1_7673 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_934) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_934 (ec53842_526_1_140 s) (ec53842_526_1_7609 s)

@[reducible] noncomputable def ec53842_526_1_7674 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_299) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_299 (ec53842_526_1_6922 s p) (ec53842_526_1_7454 s p)

@[reducible] noncomputable def ec53842_526_1_7675 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1357) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1357 ec53842_526_1_1804 (ec53842_526_1_7621 s)

@[reducible] noncomputable def ec53842_526_1_7678 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7673841750725358078882689837321420900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_596) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_596 (ec53842_526_1_140 s) (ec53842_526_1_7626 s)

@[reducible] noncomputable def ec53842_526_1_7679 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1150) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_1311 (ec53842_526_1_6523 s) (ec53842_526_1_7622 s p)

@[reducible] noncomputable def ec53842_526_1_7681 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_957) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_957 ec53842_526_1_1804 (ec53842_526_1_7630 s)

@[reducible] noncomputable def ec53842_526_1_7682 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_641) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) ec53842_526_1_641 (ec53842_526_1_6649 s) (ec53842_526_1_7563 s p)

@[reducible] noncomputable def ec53842_526_1_7683 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1060) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1060 (ec53842_526_1_6523 s) (ec53842_526_1_7584 s)

@[reducible] noncomputable def ec53842_526_1_7684 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_725) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) ec53842_526_1_725 (ec53842_526_1_6649 s) (ec53842_526_1_7550 s p)

@[reducible] noncomputable def ec53842_526_1_7685 :
    (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_814) :=
  fun (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_814 ec53842_526_1_174 (ec53842_526_1_7628 b inst)

@[reducible] noncomputable def ec53842_526_1_7687 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178167202800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_1136) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178167202800) ec53842_526_1_1136 (ec53842_526_1_6634 s) (ec53842_526_1_7577 s)

@[reducible] noncomputable def ec53842_526_1_7688 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_694) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9550513974955570480696532803200) ec53842_526_1_694 ec53842_526_1_1638 (ec53842_526_1_7645 s p)

@[reducible] noncomputable def ec53842_526_1_7689 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1158) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1158 (ec53842_526_1_6726 s) (ec53842_526_1_7574 s)

@[reducible] noncomputable def ec53842_526_1_7690 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 635007951189246000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_816) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 635007951189246000008) ec53842_526_1_816 (ec53842_526_1_6647 s) (ec53842_526_1_7581 s)

@[reducible] noncomputable def ec53842_526_1_7691 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1172) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1172 (ec53842_526_1_6523 s) (ec53842_526_1_7608 s)

@[reducible] noncomputable def ec53842_526_1_7692 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1147) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1147 ec53842_526_1_1804 (ec53842_526_1_7653 s)

@[reducible] noncomputable def ec53842_526_1_7693 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1185) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1185 ec53842_526_1_1804 (ec53842_526_1_7648 s)

@[reducible] noncomputable def ec53842_526_1_7694 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_443) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_443 (ec53842_526_1_7130 s p) (ec53842_526_1_7422 s p)

@[reducible] noncomputable def ec53842_526_1_7695 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_808) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_808 (ec53842_526_1_6862 s) (ec53842_526_1_7545 s)

@[reducible] noncomputable def ec53842_526_1_7696 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_455) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_710 (ec53842_526_1_6946 s B) (ec53842_526_1_7560 s B)

@[reducible] noncomputable def ec53842_526_1_7697 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_705) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_705 ec53842_526_1_1804 (ec53842_526_1_7656 s)

@[reducible] noncomputable def ec53842_526_1_7698 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_471) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) ec53842_526_1_471 (ec53842_526_1_6445 B) (ec53842_526_1_7623 s B)

@[reducible] noncomputable def ec53842_526_1_7700 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24173680689014124978735173160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) ec53842_526_1_620) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24173680689014124978735173160) ec53842_526_1_620 (ec53842_526_1_6647 s) (ec53842_526_1_7600 s)

@[reducible] noncomputable def ec53842_526_1_7701 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_625) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) ec53842_526_1_625 (ec53842_526_1_6775 s) (ec53842_526_1_7580 s)

@[reducible] noncomputable def ec53842_526_1_7702 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_203) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_405 (ec53842_526_1_6750 s B) (ec53842_526_1_7606 s B)

@[reducible] noncomputable def ec53842_526_1_7703 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_650) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) ec53842_526_1_650 (ec53842_526_1_140 s) (ec53842_526_1_7657 s)

@[reducible] noncomputable def ec53842_526_1_7704 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1181) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_1181 ec53842_526_1_1804 (ec53842_526_1_7664 s)

@[reducible] noncomputable def ec53842_526_1_7706 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583495434360008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) ec53842_526_1_740) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583495434360008) ec53842_526_1_740 (ec53842_526_1_6726 s) (ec53842_526_1_7593 s)

@[reducible] noncomputable def ec53842_526_1_7707 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) ec53842_526_1_939) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) ec53842_526_1_939 (ec53842_526_1_6726 s) (ec53842_526_1_7596 s)

@[reducible] noncomputable def ec53842_526_1_7708 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_436) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_436 (ec53842_526_1_6707 s) (ec53842_526_1_7599 s p)

@[reducible] noncomputable def ec53842_526_1_7709 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_493) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) ec53842_526_1_493 ec53842_526_1_1638 (ec53842_526_1_7659 s p)

@[reducible] noncomputable def ec53842_526_1_7710 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_224) :=
  fun (s : Nat) ↦ ec53842_526_1_476 (ec53842_526_1_6755 s) (ec53842_526_1_7620 s)

@[reducible] noncomputable def ec53842_526_1_7712 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_986) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_986 (ec53842_526_1_7287 s B) (ec53842_526_1_7343 s)

@[reducible] noncomputable def ec53842_526_1_7714 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1087) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1087 (ec53842_526_1_6790 s) (ec53842_526_1_7587 s)

@[reducible] noncomputable def ec53842_526_1_7715 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_952) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) ec53842_526_1_952 (ec53842_526_1_6706 b inst) (ec53842_526_1_7610 s b inst)

@[reducible] noncomputable def ec53842_526_1_7716 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1150) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_1311 (ec53842_526_1_6726 s) (ec53842_526_1_7638 s p)

@[reducible] noncomputable def ec53842_526_1_7718 :
    (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1098) :=
  fun (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_1098 ec53842_526_1_175 (ec53842_526_1_7685 b inst)

@[reducible] noncomputable def ec53842_526_1_7719 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_590) :=
  fun (s : Nat) ↦ ec53842_526_1_963 (ec53842_526_1_6721 s) (ec53842_526_1_7646 s)

@[reducible] noncomputable def ec53842_526_1_7720 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_884) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) ec53842_526_1_884 ec53842_526_1_1804 (ec53842_526_1_7682 s p)

@[reducible] noncomputable def ec53842_526_1_7721 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_801) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) ec53842_526_1_801 ec53842_526_1_1804 (ec53842_526_1_7684 s p)

@[reducible] noncomputable def ec53842_526_1_7722 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_429) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_429 (ec53842_526_1_6802 s B) (ec53842_526_1_7611 s p B)

@[reducible] noncomputable def ec53842_526_1_7724 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_736) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_736 (ec53842_526_1_7542 s p B) (ec53842_526_1_7074 s)

@[reducible] noncomputable def ec53842_526_1_7731 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_678) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_678 ec53842_526_1_1638 (ec53842_526_1_7694 s p)

@[reducible] noncomputable def ec53842_526_1_7745 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_1110) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) ec53842_526_1_1110 (ec53842_526_1_6634 s) (ec53842_526_1_7640 s)

@[reducible] noncomputable def ec53842_526_1_7750 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1057) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1057 ec53842_526_1_1804 (ec53842_526_1_7695 s)

@[reducible] noncomputable def ec53842_526_1_7755 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771718000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) ec53842_526_1_834) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771718000800) ec53842_526_1_834 (ec53842_526_1_6726 s) (ec53842_526_1_7654 s)

@[reducible] noncomputable def ec53842_526_1_7759 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_924) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) ec53842_526_1_924 ec53842_526_1_1804 (ec53842_526_1_7703 s)

@[reducible] noncomputable def ec53842_526_1_7762 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_1193) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) ec53842_526_1_1193 (ec53842_526_1_6790 s) (ec53842_526_1_7629 s)

@[reducible] noncomputable def ec53842_526_1_7772 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_789) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_789 (ec53842_526_1_6790 s) (ec53842_526_1_7635 s)

@[reducible] noncomputable def ec53842_526_1_7775 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851639229258349543436001200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) ec53842_526_1_800) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851639229258349543436001200) ec53842_526_1_800 (ec53842_526_1_6726 s) (ec53842_526_1_7650 s)

@[reducible] noncomputable def ec53842_526_1_7778 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_186) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_390 (ec53842_526_1_7346 s p) (ec53842_526_1_7514 s p)

@[reducible] noncomputable def ec53842_526_1_7780 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1241) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_1419 (ec53842_526_1_6649 s) (ec53842_526_1_7679 s p)

@[reducible] noncomputable def ec53842_526_1_7781 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_1256) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) ec53842_526_1_1256 (ec53842_526_1_6687 s) (ec53842_526_1_7666 s)

@[reducible] noncomputable def ec53842_526_1_7787 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_686) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_686 (ec53842_526_1_140 s) (ec53842_526_1_7708 s p)

end OAI.NumberTheory.Transcendence.LoopD
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_Disk
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Disk identity and genus control in port maps

We adapt the rotation-system argument used in
*Exponential approximate stabilizer rank and Pauli tests for product states*
(especially diagonal-compression and diagonal-assembly; cf. `OAI/LinearAlgebra/SpectralBooks`
for related earlier planar maps). For patch replacement and meso-cutting we
need an embedding/genus invariant with concise composition and verification.
Here instead of defining surfaces, we directly keep track of the intersection
pairing on flows. In these definitions the vertex type is intended to be finite.

Assign to darts vectors in a rational plane, summing to zero at each vertex
and canceling across each internal edge. At each vertex the four vectors,
taken in *port order*, form a closed polygon. For a map in an oriented disk,
the sum of their signed areas equals that of the polygon traced out by the
exposed vectors in boundary order. We take that as the disk condition.

The disk condition on a connected map can be certified locally via the
usual face count; and we can preserve it when replacing a patch by another
disk (in some appropriate boundary order). When we instead glue disks along
many cables, each cable contributes one degree of freedom potentially
violating the disk condition; we can still deduce a sparsity bound on minors.
These results are proved separately.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type}

/-- Closed port map of limited genus (at most k linear constraints
suffice to test that a flow pairs trivially with everything). -/
def Limited (G : Map V) (k : ℕ) : Prop :=
  ∃ test : (Dart V → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ u : Dart V → Plane,
    G.Flow [] u → test (fun d => (u d).1) = 0 → totalArea u = 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler certificate of the disk identity

The cut faces are the orbits of the corner permutation, with breaks at
the boundary stubs. We show that for connected maps with nonempty boundary
the disk identity is characterized by:

* a dimension count on the space of cut-face potentials (Euler formula),
* an order condition on the cut faces running along the boundary.

This is a discrete Stokes argument using duality: disk is equivalent to
the possibility of integrating every flow into cut-face potentials
with prescribed boundary traces.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

variable {V : Type}

def rot : Equiv.Perm (Dart V) :=
  (Equiv.refl V).prodCongr (Equiv.addRight 1)

theorem rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl

def face (G : Map V) : Equiv.Perm (Dart V) :=
  G.involutive.toPerm.trans rot

theorem face_apply (G : Map V) (d : Dart V) :
    face G d = rot (G.flip d) := rfl

structure Net (V : Type) (b : ℕ) where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn

namespace Net

variable {b : ℕ} (n : Net V b)

def boundary : List (Dart V) := List.ofFn n.t

theorem mem (i : Fin b) : n.t i ∈ n.boundary := by simp [boundary]

theorem nodup : n.boundary.Nodup := List.nodup_ofFn.mpr n.inj

theorem fixed_of_mem (d : Dart V) (hd : d ∈ n.boundary) : n.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i

theorem other {d : Dart V} (hd : d ∉ n.boundary) : n.g.flip d ∉ n.boundary :=
  fun he => hd (by rwa [← n.g.flip_flip d, n.fixed_of_mem _ he])

def A : Submodule ℚ (Dart V → ℚ) where
  carrier := {x | ∀ d ∉ n.boundary, x (n.g.flip d) = -x d}
  add_mem' hx hy := fun d hd => by
    simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := fun _ _ => by simp
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]

def B : n.A →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ p, x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

theorem flow_iff (x : n.A) : n.g.Flow n.boundary x.val ↔ n.B x = 0 :=
  ⟨fun h => funext h.sum, fun h => ⟨fun v => congrFun h v, x.property⟩⟩

def C : Submodule ℚ (Dart V → ℚ) where
  carrier := {c | ∀ d ∉ n.boundary, c (face n.g d) = c d}
  add_mem' hx hy := fun d hd => by simp [hx d hd, hy d hd]
  zero_mem' := fun _ _ => rfl
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]

theorem cross (c : n.C) {d : Dart V} (hd : d ∉ n.boundary) :
    c.val (rot d) = c.val (n.g.flip d) := by
  simpa [face_apply] using c.property _ (n.other hd)

def deriv (c : Dart V → ℚ) (d : Dart V) : ℚ := c (rot d) - c d

theorem flow_deriv (c : n.C) : n.g.Flow n.boundary (deriv c.val) := by
  constructor
  · intro v
    unfold deriv
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun p => c.val (v,p))
  · intro d hd
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp [deriv, h, n.cross c hd]

def toFlow {x : Dart V → ℚ} (hx : n.g.Flow n.boundary x) : LinearMap.ker n.B :=
  ⟨⟨x,hx.neg⟩, (n.flow_iff _).mp hx⟩

def D [NeZero b] : n.C →ₗ[ℚ] LinearMap.ker n.B × ℚ where
  toFun c := (n.toFlow (n.flow_deriv c), c.val (n.t 0))
  map_add' x y := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (x.val + y.val) d = deriv x.val d + deriv y.val d
    simp [deriv] <;> ring
  map_smul' r x := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (r • x.val) d = r • deriv x.val d
    simp [deriv, mul_sub]

theorem sum_single_port (d : Dart V) (v : V) :
    ∑ p, single d (v,p) = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [single, h]

def endSpike (i : Fin b) : n.A := ⟨single (n.t i), by
  intro d hd
  have h : d ≠ n.t i := by rintro rfl; exact hd (n.mem i)
  have k : n.g.flip d ≠ n.t i := fun e => n.other hd (e.symm ▸ n.mem i)
  simp [single,h,k]⟩

theorem B_endSpike (i : Fin b) :
    n.B (n.endSpike i) = single (n.t i).1 := funext (sum_single_port _)

def spike (d : Dart V) : n.A := ⟨single d - single (n.g.flip d), by
  intro p _
  simp [single, n.g.involutive.injective.eq_iff,
    show n.g.flip p = d ↔ p = n.g.flip d from n.g.involutive.eq_iff]
  split_ifs <;> rfl⟩

theorem B_spike (d : Dart V) :
    n.B (n.spike d) = single d.1 - single (n.g.flip d).1 := by
  ext v
  simp [B, spike, Finset.sum_sub_distrib, sum_single_port]
theorem endSpike_t (i j : Fin b) : (n.endSpike i).val (n.t j) = single i j := by
  simp [endSpike, single, n.inj.eq_iff]

theorem spike_t (d : Dart V) (j : Fin b) : (n.spike d).val (n.t j) = 0 := by
  have h : n.t j = n.g.flip d ↔ n.t j = d := by rw [← n.g.involutive.eq_iff, n.fixed]
  simp [spike, single, h]; split_ifs <;> simp

section Area

variable [Fintype V]

def discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ) : n.A →ₗ[ℚ] ℚ where
  toFun y := ∑ d, a d * y.val d - ∑ i, w i * y.val (n.t i)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' r _ := by simp [mul_left_comm _ r, mul_sub, Finset.mul_sum]

theorem discrepancy_endSpike (a : Dart V → ℚ) (w : Fin b → ℚ) (i : Fin b) :
    n.discrepancy a w (n.endSpike i) = a (n.t i) - w i := by
  simp only [discrepancy, LinearMap.coe_mk, AddHom.coe_mk, endSpike_t, dot_single]
  simp [endSpike, dot_single]

theorem discrepancy_spike (a : Dart V → ℚ) (w : Fin b → ℚ) (d : Dart V) :
    n.discrepancy a w (n.spike d) = a d - a (n.g.flip d) := by
  simp [discrepancy, spike_t]
  simp [spike, mul_sub, Finset.sum_sub_distrib, dot_single]

variable [NeZero b]

def Follows (c : Dart V → ℚ) :=
  ∀ i, c (face n.g (n.t i)) = c (n.t (i+1))

end Area

theorem finrank_restrict [Fintype V] (S : Submodule ℚ (Dart V → ℚ)) (P : Dart V → Prop)
    (h : Bijective (fun c : S => fun d : Subtype P => c.val d.val)) :
    finrank ℚ S = Nat.card (Subtype P) := by
  let f : S →ₗ[ℚ] (Subtype P → ℚ) := {
    toFun := fun c d => c.val d.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  rw [(LinearEquiv.ofBijective f h).finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

theorem finrank_A [Fintype V] {K : Type} [LinearOrder K]
    (key : Dart V → K) (hi : Injective key) (P : Dart V → Prop)
    (hp : ∀ d, P d ↔ d ∈ n.boundary ∨ key d < key (n.g.flip d)) :
    finrank ℚ n.A = Nat.card (Subtype P) := by
  rw [finrank_restrict n.A P]
  constructor
  · intro x y e
    have h d (hd : P d) : x.val d = y.val d := congrFun e ⟨d,hd⟩
    ext d
    by_cases hd : d ∈ n.boundary
    · exact h d ((hp d).mpr (.inl hd))
    rcases lt_trichotomy (key d) (key (n.g.flip d)) with hlt|he|hgt
    · exact h d ((hp d).mpr (.inr hlt))
    · have zero (z : n.A) : z.val d = 0 := neg_eq_self.mp
        (by rw [← z.property _ hd, ← hi he])
      rw [zero, zero]
    · rw [← neg_inj, ← x.property d hd, ← y.property d hd]
      apply h; rw [hp, flip_flip]; exact .inr hgt
  · intro f
    let x d := if h : P d then f ⟨d,h⟩ else
      if h : P (n.g.flip d) then -f ⟨_,h⟩ else 0
    refine ⟨⟨x,?_⟩, ?_⟩
    · intro d hd
      simp only [x, flip_flip]
      have : P d → ¬ P (n.g.flip d) := by
        simp [hp, hd, n.other hd]
        exact fun h => h.le
      split_ifs <;> simp_all
    · funext d
      exact dite_eq_left d.property

end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

namespace Net

variable {M b : ℕ} (n : Net V b) (r : Runs (Dart V) M b)
    (perm : r.perm = face n.g)
    (mark : ∀ d i, r.mark d = some i ↔ d = n.t i)

include mark

theorem marked (d : Dart V) : d ∈ n.boundary ↔ r.mark d ≠ none := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp [(mark (n.t i) i).mpr rfl]
  · intro h
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h
    rw [(mark _ i).mp hi]
    exact n.mem i

include perm

theorem mem_C (c : Dart V → ℚ) :
    c ∈ n.C ↔ ∀ d, c (r.root d) = c d := by
  constructor
  · intro hc
    apply r.invariant
    intro d hd
    rw [perm]
    exact hc d (by simp [n.marked r mark,hd])
  · intro hc d hd
    have : r.mark d = none := by simpa [n.marked r mark] using hd
    rw [← perm, ← hc (r.perm d), r.root_next d this, hc]

theorem finrank_C [Fintype V] :
    finrank ℚ n.C = Nat.card {d // r.root d = d} := by
  apply finrank_restrict
  constructor
  · intro c c' e
    ext d
    rw [← (n.mem_C r perm mark _).mp c.property d, ← (n.mem_C r perm mark _).mp c'.property d]
    exact congrFun e ⟨_, r.root_root _⟩
  · intro f
    let c d := f ⟨r.root d, r.root_root d⟩
    have hc : c ∈ n.C :=
      (n.mem_C r perm mark _).mpr fun d => congrArg f (Subtype.ext (r.root_root d))
    exact ⟨⟨c,hc⟩, funext fun d => congrArg f (Subtype.ext d.property)⟩

variable [NeZero b]

theorem follows_iff : (∀ c : n.C, n.Follows c.val) ↔ r.Ordered := by
  constructor
  · intro h d i hi
    obtain rfl := (mark d i).mp hi
    change r.mark (r.root _) = _
    rw [mark]
    let c (d : Dart V) : ℚ := if r.root d = n.t (i+1) then 1 else 0
    have hc : c ∈ n.C := by rw [n.mem_C r perm mark]; simp [c,r.root_root]
    have he : c (r.perm (n.t i)) = c (n.t (i+1)) := by rw [perm]; exact h ⟨c,hc⟩ i
    have k : r.root (n.t (i+1)) = n.t (i+1) :=
      r.root_stop _ ((n.marked r mark _).mp (n.mem _))
    simpa [c,k] using he
  · intro h c i
    have e : r.root (r.perm (n.t i)) = n.t (i+1) :=
      (mark _ _).mp (h _ i ((mark _ i).mpr rfl))
    rw [← perm, ← e, (n.mem_C r perm mark _).mp c.property]

end Net

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchNetwork
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grafting open networks

For building the tree-shaped pieces we use basic operations on open
networks, with lists for the ordered boundaries.

Here we give the grafting operation on the underlying maps, and
verify the disk and connectivity properties; we also define open
evaluation and show the evaluation formula for grafting.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

structure Network (V : Type) where
  graph : Map V
  rule : V → LocalRule

namespace Network

variable {V W : Type}

abbrev States (A : Network V) := ∀ v, (A.rule v).state

def weight (A : Network V) (s : A.States) : ℤ := ∏ᶠ v, (A.rule v).wt (s v)

structure Good (A : Network V) (l : List (Dart V)) : Prop where
  nodup : l.Nodup
  stub (d) (hd : d ∈ l) : A.graph.flip d = d
  disk : A.graph.Disk l
  preconn : A.graph.Preconn

/-! ## Grafting -/

abbrev left : Dart V → Dart (V ⊕ W) := onDart Sum.inl
abbrev right : Dart W → Dart (V ⊕ W) := onDart Sum.inr

structure Joint (A : Network V) (B : Network W) (l : List (Dart V))
    (p : Dart V) (r : List (Dart V)) (q : Dart W) (t : List (Dart W)) : Prop where
  first : A.Good (l ++ p::r)
  second : B.Good (q::t)

namespace Joint

open Classical

variable {A : Network V} {B : Network W} {l r : List (Dart V)} {p : Dart V}
  {q : Dart W} {t : List (Dart W)} (J : Joint A B l p r q t)

def legs (_ : Joint A B l p r q t) : List (Dart (V ⊕ W)) :=
  l.map left ++ t.map right ++ r.map left

def swap (_ : Joint A B l p r q t) : Dart (V ⊕ W) → Dart (V ⊕ W)
  | (.inl v, i) => if (v,i) = p then right q else left (A.graph.flip (v,i))
  | (.inr w, i) => if (w,i) = q then left p else right (B.graph.flip (w,i))

theorem swap_left (d : Dart V) :
    J.swap (left d) = if d = p then right q else left (A.graph.flip d) := rfl

theorem swap_right (d : Dart W) :
    J.swap (right d) = if d = q then left p else right (B.graph.flip d) := rfl

theorem darts {P : Dart (V ⊕ W) → Prop}
    (h₁ : ∀ d, P (left d)) (h₂ : ∀ d, P (right d)) : ∀ d, P d
  | (.inl v,i) => h₁ (v,i)
  | (.inr w,i) => h₂ (w,i)

def graft : Network (V ⊕ W) where
  rule := Sum.elim A.rule B.rule
  graph := ⟨J.swap, by
    apply darts
    · intro d
      by_cases h : d = p
      · simp [h, swap_left, swap_right]
      have h' : A.graph.flip d ≠ p := by
        rw [← J.first.stub p (by simp)]
        exact fun e => h (A.graph.involutive.injective e)
      simp [swap_left, h, h']
    · intro d
      by_cases h : d = q
      · simp [h, swap_right, swap_left]
      have h' : B.graph.flip d ≠ q := by
        rw [← J.second.stub q (by simp)]
        exact fun e => h (B.graph.involutive.injective e)
      simp [swap_right, h, h']⟩

def split : J.graft.States ≃ A.States × B.States :=
  Equiv.sumPiEquivProdPi _

end Joint

/-! ## Becoming a piece -/

end Network
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder trees

We work on boundary signals of bounded size. A decoder is realized
by a disk, using some list of the boundary inputs and computing a
table indexed by a summary label. Here we provide the leaf and fork
operations on decoders, and compress along cuts with sparse signed
span.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {w s : ℕ}

namespace Node

def port (p : Port) : Dart Unit := ((),p)

def legs (k : ℕ) : List (Dart Unit) := (List.ofFn port).take k

@[simp] theorem mem_legs {k : ℕ} (p : Port) : port p ∈ legs k ↔ p.val < k := by
  constructor
  · rintro h
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
    simp only [legs, List.getElem_take, List.getElem_ofFn, port, Prod.mk.injEq,
      true_and] at e
    subst p
    simp [legs] at hi
    exact hi.1
  · intro h
    have hl : p.val < (legs k).length := by simp [legs, h, p.isLt]
    exact List.mem_iff_getElem.mpr ⟨p.val,hl,by simp only [legs, List.getElem_take, List.getElem_ofFn, Fin.eta]⟩

variable {α : Type} [Finite α] (f : α → List Signal) (g : α → ℤ)

/-- A one-vertex network. Assign each state the signal list `f`. -/
def box : Network Unit where
  graph := ⟨id, fun _ => rfl⟩
  rule _ := {
    state := α
    msg a p := (f a)[p.val]?.getD (0,0)
    wt := g
  }

end Node

/-! ## Cut compression -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchFinish
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finishing the patch argument

Clip exponents: for an accurate approximation containing narrow
terms with uncontrolled exponents, simply keep terms in a window.
The residual admits a split into two corrections, each supported on a
short exponent band at an edge of the window. Use wider disks and the
generic decoder lemma to write those corrections exactly. Finally,
extend from the bounded signal alphabet by zero.

This finishes the proof of `CrossingImpliesPatch`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch

variable {K M L H w s : ℕ}

section mask
variable {V : Type} (w : ℕ) (r : V → LocalRule) (leg : Fin s → Dart V)

def Keeps (v : V) (a : (r v).state) : Prop :=
  ∀ p, (v,p) ∈ Set.range leg → Fits w ((r v).msg a p)

open Classical in
def mask (v : V) : LocalRule :=
  { r v with wt := fun a => if Keeps w r leg v a then (r v).wt a else 0 }

end mask

end Patch

open Patch Filter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

variable {I V : Type}
/-- Unique solution of a triangular recursion. -/
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dite_eq_left hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)

end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A bounded-arity decision rule

To find a heavy candidate among the neighbors of a block—to decide to
which other block to attach it—we need not record the entire histogram of
neighbor names. Any candidate whose edge weight is more than 1/1024 of
degree appears among just 1024 quantiles. A quantile claim needs just two
additive stats. We'll also count edges to the candidate *that meet the
eligibility condition* (earlier survivor).

The round's decisions are unique by priority-order triangularity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Finset

variable {M : ℕ}

section histogram
variable (w : Fin M → ℕ)

theorem window (i : ℕ) (t : Fin M)
    (h : i < 1024 * (below w t + w t)) :
    ∃ x, 1024 * below w x ≤ i ∧ i < 1024 * (below w x + w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases le_or_gt (1024 * below w t) i with hi | hi
    · exact ⟨t, hi, h⟩
    have pos : 0 < t.val := by
      by_contra he
      have : below w t = 0 := sum_eq_zero fun j _ => ite_eq_right (by omega)
      omega
    let x : Fin M := ⟨t.val-1, by omega⟩
    have : x.val = t.val - 1 := rfl
    apply ih x (by omega)
    rw [below_plus, show (∑ j, if j ≤ x then w j else 0) = below w t from
      sum_congr rfl fun j _ => if_congr (by omega) rfl rfl]
    exact hi

theorem hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  let last : Fin M := ⟨M-1, by have := i.isLt; omega⟩
  have : last.val = M-1 := rfl
  obtain ⟨x, hx, hx'⟩ := window w (k.val * ∑ j, w j) last (by
    rw [below_plus]
    rw [show (∑ j, if j ≤ last then w j else 0) = ∑ j, w j from
      sum_congr rfl fun j _ => ite_eq_left (by omega)]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))

  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · have := below_lt w lt; omega
  · exact eq
  · have := below_lt w gt; omega

def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose

theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩

theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by split <;> omega
  have hd : 0 < d := by dsimp only [t] at ht; omega
  have ht' : 0 < t := by dsimp only [t]; omega
  let k := (1024*t-1)/d
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t

  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  rw [add_mul, one_mul] at k2
  have : t = below w x + w x := rfl
  omega

end histogram

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SocketCharge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Socket balance by soup charges

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

variable {K X : Type}

def pulse (k : Socket K) : Socket K → ℤ :=
  postAt k 1 + postAt k.swap (-1)

/-- Charges contributed by a row of sockets. -/
def socketCharge (sock : X → Port → Socket K) (x : X) : Socket K → ℤ :=
  ∑ p, pulse (sock x p)

theorem sum_pulse [DecidableEq K] (s : Multiset (Socket K)) (k : Socket K) :
    (s.map pulse).sum k = (s.count k : ℤ) - s.count k.swap := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih,
      Multiset.count_cons, Multiset.count_cons]
    have h : k = j.swap ↔ k.swap = j := by
      rw [← Prod.swap_injective.eq_iff, Prod.swap_swap]
    simp only [pulse, Pi.add_apply, postAt_apply, h]
    split_ifs <;> omega

/-! ## Sparsity across groups -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Layout
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layouts for finite tensors

Our tensors are arrays `X → K` where `X` is typically built from products,
dependent function types, etc. The layout describes how to interpret `X` as
a product over sites, while retaining convenient indices.

For example the same matrix `T : A × B → K` can live at sites `s,t` with
layout `(Layout.atom s A).prod (Layout.atom t B)`, including when the
sites coincide. `L.rel s x y` says `x,y` agree at site `s`; these tests are
usually easy by simp. Thus we can move, regroup, tensor, etc., without
depending on heterogeneous equalities.

For nonempty `X` the conditions mean `X` is exactly a product over sites:
the map into the product of the site quotients is bijective. We permit empty
tensor formats even on the empty site set (where this description need not
hold). We permit infinite site sets; a finite tensor format then has finite
layout support.

This file gives the definitions including restrictions and some basic API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z I K : Type}

namespace Layout

abbrev triple (s t u : S) (X : Type) := (atom s X).prod (wire t u X)

abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)

variable (L : Layout S X) (M : Layout S Y)

/-- A reindexing function that acts independently at each site. -/
def Local (f : X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)

theorem res_iff [Fintype X] [CommSemiring K] (T : X → K) (U : Y → K) :
    L.Res T M U ↔ ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res, finsum_eq_sum_of_fintype]

end Layout

/-! ## Tensor products -/

/-! ## Shared labels -/

open Classical

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Price
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor price bounds

We use a **synthetic supply** predicate `TP` for tensor price upper bounds,
rather than committing to a particular dual price function.

Roughly, `TP L T p` means that tensor powers can be supplied by short sums of
wire networks at asymptotic cost at most `p` per copy. This is deliberately a
weak requirement. Each summand can have its own wires, cost allocation,
auxiliary sites and local tensors. Restrictions are exact but the magnitudes
and fields of definition of coefficients are not controlled.

This module defines the predicate and associated data. Rules (including
sharp sum bounds) and obstructions are developed separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X : Type}

variable [Dist S]

/-- Upper bound on price per bit to share a label among sites in `A`. -/
structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label-price obstruction

Shared tensor input for arithmetic transfer in the six papers.
This interface is a qualitative (asymptotic) version of the
modular-approximation bound for shared labels (Theorem 6.4 of
the robust Euclidean paper), for the labels we need (wires and
triples), with an ℓ¹ hypothesis.

`TP` is our upper-bound predicate. We prove directly that
asymptotic discounts as below are impossible, without having to
choose one universal price function.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor

/-- Products of wire and triple labels, with positions allowed to coincide.
`IsTarget L Y w` records the layout, tensor and nominal price (bits × length).
Includes the empty product. Use `reindex` to rearrange legs. -/
inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w

/-- No discounted approximations with small ℓ¹ error and expensive
but highly divisible residual.

The archimedean tolerance shrinks exponentially in the tensor power `n`.
`Z` pays a denominator cost of `u` bits per copy but is cheaper by `g` per
copy. `D` allows overhead `h` per copy, but with divisibility by `v` bits per
copy. The hypothesis says even after paying that overhead on just enough
copies to offset the denominators, the total price would still have a
strict discount. -/
class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹

end OAI.NumberTheory.Transcendence.Tensor
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tensor-price multiplicity obstruction

For arithmetic applications we want high-multiplicity vanishing with
controlled coefficient height. We obtain this at any fixed layout and
format, in all sufficiently high degrees.

The coefficients are indexed by words; they describe a homogeneous
polynomial, obtained by pairing against a tensor power. `PairVanishes`
asserts vanishing to order strictly greater than `θ*n` at an atom of
discount `g`, along a direction of price within `d` of the benchmark.
Even when the overhead `h` for pricing arbitrary tensors is very large,
the multiplicity ratio can be taken independent of `h`. It is the
*coefficient height bound* which grows with `h`.

This is a dual form of the meshes/truncations used in the arithmetic
transfer arguments in the target papers. The multiplicity obstruction
serves all six papers, in conjunction with product-formula iteration
for sensor certificates or the direct transfer criterion of
`TransferSpec` here.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I X : Type}

/-- Algebraic-integer atom. `Cheap` will be a price bound, tested in all conjugates. -/
structure Atom (Cheap : (I → ℂ) → ℝ → Prop) (B p : ℝ) (T : I → qbar) : Prop where
  integral (i : I) : IsIntegral ℤ (T i)
  house (σ : qbar →+* ℂ) (i : I) : ‖σ (T i)‖ ≤ (2 : ℝ) ^ B
  cheap (σ : qbar →+* ℂ) : Cheap (σ ∘ T) p

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_LaurentSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiplicity obstruction with Laurent lifts

A generalization of `Multiplicity` to lifting maps with monomial
entries of possibly negative degree. The lift of the raw target
must involve only nonnegative degrees, with a shared-label tensor
as constant coefficient. Other tensors are priced via evaluation
after lifting.

We only need monomials here. This supports lifting constructions
using catalyst labels and degeneration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

namespace LaurentLift

variable {I X : Type} (E : LaurentLift I X)

def Price (L : Layout Plane X) (T : I → ℂ) (p : ℝ) : Prop :=
  ∀ t : ℂ, t ≠ 0 → TP L (E.eval t T) p

end LaurentLift

class LaurentMultiplicity : Prop where
  lift {I X : Type} [Finite I] {L : Layout Plane X}
      {E : LaurentLift I X} {Y : I → ℤ} {w : ℝ}
      (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
      (hY : IsTarget L (E.leading fun i => Y i) w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 100 ≤ B)
      (hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T : I → ℂ, E.Price L T (w + h))
      (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → I) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : I → qbar, Atom (E.Price L) B (w-g) a →
        Atom (E.Price L) B (w+d) b → PairVanishes f θ a b

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_Probe
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic probe interface

In the arithmetic trace arguments of the target papers one obtains a congruence
modulo a power of two with small real error, violating a robust Euclidean tensor
price bound. We use a dual formulation.

The price bound and real lattice transference will produce a `Probe`: a small
integral linear functional on a tensor power, nonzero on the target power
but annihilating every sufficiently cheaply prepared, symmetric atom
of algebraic-integer coefficients and bounded house. Passing to the
zero locus of the corresponding polynomial equations allows arbitrary
cost-bounded families obtained by polynomial parametrization. Instead of
tracing a tensor, we can propagate the exact vanishing of the probe by
the product formula.

Here we record only the functional and elementary interface. Exponents
for size bounds are in bits per copy.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

/-- Integral separator. The atom test `cheap` will typically be a TP upper bound. -/
structure Probe (I : Type) [Fintype I]
    (target : I → ℤ) (cheap : ∀ n : ℕ, ((Fin n → I) → ℂ) → Prop) (B H : ℝ) where
  /-- Number of copies. -/
  n : ℕ
  pos : 0 < n
  /-- Coefficients of the linear functional. No symmetry required. -/
  f : (Fin n → I) → ℤ
  small (w : Fin n → I) : |(f w : ℝ)| ≤ (2 : ℝ) ^ (H * n)
  nonzero : f ⬝ᵥ (fun w => ∏ k, target (w k)) ≠ 0
  annihilate (x : (Fin n → I) → qbar)
      (sym : ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), x (w ∘ σ) = x w)
      (integral : ∀ w, IsIntegral ℤ (x w))
      (house : ∀ (σ : qbar →+* ℂ) w, ‖σ (x w)‖ ≤ (2 : ℝ) ^ (B * n))
      (cheaply : ∀ (σ : qbar →+* ℂ), cheap n (σ ∘ x)) :
    (fun w => (f w : qbar)) ⬝ᵥ x = 0

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Layout_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Layout operations, locality and product decomposition -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))

/-! ## Supports -/

/-- Support sites can be told apart by their agreement tests. -/
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)

theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel

/-! ## Map identities -/

theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  ext s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl

/-! ## Local maps -/

theorem local_id : L.Local L id := fun _ _ _ => id

theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y

theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1

theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2

section
variable {L M N D}

theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)

theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)

theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)

theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩

theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)

theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)

/-- An injective local function also reflects agreement at each site. -/
theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs

theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]

end

/-! ## Decomposition into site indices -/

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Layout_Restrictions
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩

theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl

theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩

theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)

/-- Factor over any finite site set containing the support. -/
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]

theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]

theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)

end Monoid

/-- Equality tests between indices computed locally are themselves pure. -/
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]

variable [CommSemiring K]

/-- Sum over a finite tensor index factors into sums over leg indices. -/
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)

/-- Pure tensors remain pure when we sum out an index. -/
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']

/-! ## Restriction calculus -/

theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩

theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Pull back along a local map, multiply by a pure tensor and sum out
an index. -/
theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp

theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)

theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))

theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩

theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]

theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)

/-! ## Multiplexing restrictions -/

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic tensor price calculus

No obstruction assumptions are required. Even the distances can be
arbitrary for many of the upper bounds (we then use just `[Dist S]`).

For network upper bounds one useful pattern is:

* enlarge the layout with pairs of wire indices as needed
  (`.prod (Layout.wire a b X)`, etc.);
* establish TP there using local factors (`Layout.At.tp`), local reindexing
  (`TP.pull`) and multiplication (`TP.mul`);
* contract, paying for the wires (`TP.trace`, `TP.send`);
* or sum out variables for free (`TP.contract`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]

theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]

theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]

/-! ## Wires -/

namespace Wires

def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet

def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit

def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X

def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty

def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2

end Wires

variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}

/-! ## Exact supply -/

theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩

/-! ## Short sums -/

namespace ShortSupply

theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

end ShortSupply

/-! ## Tensor price upper bounds -/

namespace TP

theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)

theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)

end TP

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Price_Power
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taking roots of price upper bounds

If a block (tensor power) is a sum of terms with price bounds, the
`ShortSupply` witnesses for those terms combine over repetitions of the
block. In the log-cardinality rate we need only pay an additional
`bits`(index set) per block. In particular we have a price upper bound
if blocks give arbitrarily good rates with o(block length) additional
bits.

The bookkeeping uses `Rate`: supplies along affine lines with arbitrary
fixed overhead in cost and log-cardinality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}

def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Price_Sums
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding price bounds

Expand a block power of a sum and group the words by type. Within one type
the terms are restrictions of a common resource (in fact permutations), so
we can use `TP.sum_res`. This charges width times the log of the type class
size. There are just subexponentially many types, so the block criterion lets
us combine without further loss.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I : Type} {n : ℕ}

open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_Multiplicity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the probe; multiplicity obstruction

This assembles the arithmetic probe from two ingredients:

* A robust tensor-price lower bound forbids approximating the target
  power by (i) an integer point of the cheaply generated symmetric span,
  divided by a large power of two, plus (ii) an integer multiple of a
  much larger power of two.
* Real lattice separation, with the atom argument of `Separation`,
  dualizes this to give a small integral vanishing probe.

Symmetry is essential to control the prices of both (i) and (ii);
indeed (ii) would also have to be symmetric. Span compression
(`Symmetric`) prices the lift of any raw symmetric tensor by
charging, up to lower-order terms, the number of copies times the
single-copy expensive price; and likewise for the cheap span.

This applies even with Laurent lifts. The key is to lift the putative
raw approximation to degree-sensitive tensor coordinates, extracting
degree zero. The extracted tensors to price are then (by interpolation)
still in the span of lifts evaluated at nonzero parameters, and we apply
span compression in those lifted formats. Mesh separation itself
is thus applied to raw tensors only.

Finally, pricing split powers at low order gives high-multiplicity
vanishing in one-copy coordinates.

# Inputs

This supplies assembly nodes `Multiplicity` and `LaurentMultiplicity`, from
`RobustPrice` and `Arith.TransferLaws`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual

open Filter

variable {I X : Type} {L : Layout Plane X}
variable {E : LaurentLift I X} {n : ℕ}

/-! ## Extracting a Laurent coefficient by span -/

namespace LaurentLift
variable (E) (n)

/-- The monomial lift on tensor powers, evaluated at t. -/
def power (t : ℂ) : ((Fin n → I) → ℂ) →ₗ[ℂ] ((Fin n → X) → ℂ) where
  toFun T x := t ^ E.grade n x * (((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x))
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp <;> ring

def leadingSign (x : Fin n → X) : ℤ :=
  if E.grade n x = 0 then tpow E.sign n x else 0

/-- Extract constant Laurent coefficient. -/
def extract : ((Fin n → I) → ℂ) →ₗ[ℂ] ((Fin n → X) → ℂ) where
  toFun T x := E.leadingSign n x * T (E.row ∘ x)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

end LaurentLift

/-- The cheap-span test used by the probe (apart from symmetry). -/
def cheapTest (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) (T : (Fin n → I) → ℂ) : Prop :=
  ∀ t, t ≠ 0 → TP (L.pow n) (E.power n t T) ((w - g/2)*n)

/-- Complex subspace used for separation. -/
def cheapSpan (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) : Submodule ℂ ((Fin n → I) → ℂ) :=
  Submodule.span ℂ {T | IsSymmetric T ∧ cheapTest L E w g n T}

/-! ## Mesh obstruction -/

/-! ## Low-order split powers -/

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_AmplifierSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric amplifier: interface

We will amplify a fixed discount, including its two error exponents,
by packing many small copies of a target in the plane and extracting
macroscopic wires with negligible relative losses.

This file is the exact interface between geometry and the two-error
bookkeeping algebra. The geometry can operate solely with zero-one
relations and diagonal-support conditions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

/-- A routing kernel (zero-one relation) with controlled price.

The target supports are `P` (input) and `Q` (output); `r` means
confusability. The kernel sends ideal supports exactly and, at each
output, does not accept two distinct confusable inputs.
-/
structure IsRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ)
    (ok : X × Z → Prop) : Prop where
  tp : TP (L.prod M) (fun p => ind (ok p)) c
  support (z) : Q z ↔ ∃ x, P x ∧ ok (x, z)
  sep (z) {x x'} : ok (x, z) → ok (x', z) → r x x' → x = x'

/-- Existence of a routing kernel. -/
def CanRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ) : Prop :=
  ∃ ok, IsRoute L P r M Q c ok

/-- Geometric amplifier with ratio `R`.

`U` is the set of input tiles and `H` the set of output copies.
We have `R` times as many tiles as output copies, each at spatial
scale `1 / R`. Thus in the price bound for the route we subtract
`w` per output copy; `ε` is our tolerance for losses. -/
structure Amplifier (L : Layout Plane X) (Y : X → ℂ)
    (r : X → X → Prop) (w : ℝ) (W : Wires Plane) (ε : ℝ) (R : ℕ) where
  U : Type
  H : Type
  [finU : Fintype U]
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  card : Fintype.card U = R * Fintype.card H
  place : U → Plane → Plane
  scale : ∀ u x y, dist (place u x) (place u y) = (R : ℝ)⁻¹ * dist x y
  route : CanRoute
    (Layout.pi fun u => L.map (place u))
    (fun x => ∀ u, Y (x u) ≠ 0)
    (fun x y => ∀ u, r (x u) (y u))
    (Layout.pi fun _ : H => W.layout)
    (fun x => ∀ h, W.tensor ℂ (x h) ≠ 0)
    ((W.cost - w + ε) * Fintype.card H)

attribute [instance] Amplifier.finU Amplifier.finH Amplifier.nonemptyH

/-- The geometric input. Output wires fixed as the
amplification ratio tends to infinity. -/
def Amplifies (L : Layout Plane X) (Y : X → ℂ) (r : X → X → Prop) (w : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ W, ∀ᶠ R in Filter.atTop, Nonempty (Amplifier L Y r w W ε R)

/-- Amplification with the minimal confusability relation. -/
def HasAmplifiers : Prop :=
  ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}, IsTarget L Y w →
    Amplifies L Y (Confusable fun x => Y x ≠ 0) w

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_Routes
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building routes

We price zero-one relations under conjunction, unique quantification
and local pullback. We also provide product and reindexing rules
for routes. Finally, we have a general way of proving the routing
uniqueness conditions by working with differences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}

/-- The indicator has price at most `c`. -/
def Pays (L : Layout Plane X) (P : X → Prop) (c : ℝ) : Prop :=
  TP L (fun x => ind (P x)) c

namespace CanRoute

/-- Local reindexing. On the input side we can have an embedding as long
as it's onto the ideal support. -/
theorem pull [Finite X] [Finite Z]
    (h : CanRoute L P r M Q c)
    (f : X' → X) (g : Z' → Z)
    (hf : Function.Injective f) (hL : L'.Local L f) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (f x)) (him : ∀ x, P x → x ∈ Set.range f)
    (hr : ∀ x y, r' x y → r (f x) (f y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c := by
  obtain ⟨ok, hk⟩ := h
  refine ⟨fun p => ok (f p.1, g p.2), ?_, ?_, ?_⟩
  · exact hk.tp.pull fun s _ _ hp => ⟨hL s hp.1, hM s hp.2⟩
  · intro z
    rw [hQ, hk.support]
    constructor
    · rintro ⟨x, hx, hzx⟩
      obtain ⟨x, rfl⟩ := him x hx
      exact ⟨x, (hP x).mpr hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩
      exact ⟨f x, (hP x).mp hx, hzx⟩
  · intro z x y hx hy hxy
    exact hf (hk.sep _ hx hy (hr x y hxy))

end CanRoute

theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_Table
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two-error bookkeeping: tables with split budgets

A table giving an exact tensor expansion carries two filtrations,
on rows and columns respectively:

* The row sums can have a small archimedean norm (we do **not**
  need this entry-by-entry in the row).
* Every entry can have a divisibility guarantee.

In powers we first discard rows of large archimedean exponent (small
in the whole row), then entries of large divisibility exponent. To
make this useful we want all the remaining entries cheap, which is
most cleanly maintained using a price bound affine in the two exponents.

`Table.discount` turns such estimates for a single block into a
`BlockDiscount`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {ι : Type}

/-! ## Divisibility with signed exponents -/

/-! ## Table powers -/

namespace Table

variable {I J X : Type}

def Priced (T : Table I J X) (L : Layout Plane X) (c α β : ℝ) : Prop :=
  ∀ i j, TP L (T.z i j) (T.price c α β i j)

end Table
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_AmplifyPrice
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplifying the price saving

Here we use the geometric amplifier as a black box. We deduce that,
if the block obstruction is valid, the discounted modular
approximations are impossible.

The price bound we track is affine-linear in the two error exponents of
the table. The coefficients are scaled down in the packing, so we can
allow arbitrarily large precision in the final block problem by choosing
a sufficiently large amplification ratio. Meanwhile, the number of terms
in the table-expansion for a block is controlled by taking a sufficiently
large initial tensor power (where we feed in the hypothesis).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {I J X Z : Type}
variable {L : Layout Plane X} {M : Layout Plane Z}
variable {c α β : ℝ}

namespace Table

/-! ## Surviving the push

A table survives if its row estimates are strong enough to give
row estimates after pushing through a route. We allow transforming
the table depending on the route and a modest loss on the estimates
(to be absorbed by the amplification ratio).

There will be two versions:

* ℓ¹-error with the minimal confusability relation (below)
* Frobenius error with support cosets and random transformations
  (later file)

All price and two-error bookkeeping is common.
-/

variable [Fintype I] [Fintype J]

/-- An exact expansion of the zero-one target satisfying
divisibility and the affine price bound. -/
structure Plan (T : Table I J X) (L : Layout Plane X) (P : X → Prop)
    (c α β : ℝ) : Prop where
  total : ∀ x, T.total x = ind (P x)
  divisible : T.Divisible
  priced : T.Priced L c α β

/-- We can satisfy the row estimates after pushing, with
a loss of (#rows times output dimension). -/
def Survives [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] {M : Layout Plane Z} {Q d ok},
    IsRoute L P r M Q d ok → ∀ {c α β}, T.Plan L P c α β →
      ∃ S : Table I J X, S.Plan L P c α β ∧
        ∀ i z, ‖(S.push ok).row i z‖ ≤ (2 : ℝ) ^ (-S.a i + (bits I + bits Z))

/-- Survival also in products. -/
def Ready [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (f : U → Plane → Plane),
    (T.power U).Survives (Layout.pi fun u => L.map (f u))
      (fun x => ∀ u, P (x u)) (fun x y => ∀ u, r (x u) (y u))

end Table

open Filter

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_Labels
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Books of labels

To build amplifiers we reduce to a convenient normal form of targets.
We want our input to consist purely of a number of triangle labels,
each with an additive alphabet. Wire inputs are handled by repeating
a leg.

We only care about the supports. The key relation is local embedding
bijective on supports, which lets us pull an amplifier back.

Then we do the packing of amplifiers for many labels together,
reducing the problem to a single grid routing statement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

/-- A local embedding, bijective on supports and sending bad indices
to bad indices. -/
structure Embedding (L : Layout Plane X) (T : X → ℂ)
    (M : Layout Plane Y) (U : Y → ℂ) where
  f : X → Y
  inj : Function.Injective f
  loc : L.Local M f
  good : ∀ x, T x ≠ 0 ↔ U (f x) ≠ 0
  covers : ∀ y, U y ≠ 0 → y ∈ Set.range f

def Embedding.trans (e : Embedding L T M U) (d : Embedding M U N V) :
    Embedding L T N V where
  f := d.f ∘ e.f
  inj := d.inj.comp e.inj
  loc := d.loc.comp e.loc
  good _ := (e.good _).trans (d.good _)
  covers z hz := by
    obtain ⟨y, rfl⟩ := d.covers z hz
    obtain ⟨x, rfl⟩ := e.covers y ((d.good y).mpr hz)
    exact ⟨x, rfl⟩

/-- Pulling an amplifier back. -/
def Amplifier.pull [Finite Y] {W : Wires Plane} {w ε : ℝ} {R : ℕ}
    {r : Y → Y → Prop}
    (a : Amplifier M U r w W ε R) (e : Embedding L T M U)
    (hr : ∀ x y, Confusable (fun z => U z ≠ 0) x y → r x y) :
    Amplifier L T (Confusable fun x => T x ≠ 0) w W ε R where
  U := a.U
  H := a.H
  card := a.card
  place := a.place
  scale := a.scale
  route := by
    refine a.route.pull (fun x u => e.f (x u)) id ?_ ?_ (Layout.local_id _) ?_ ?_ ?_
      (fun _ => .rfl)
    · exact fun x x' he => funext fun u => e.inj (congrFun he u)
    · exact fun s _ _ h u => e.loc.map (a.place u) s (h u)
    · exact fun _ => forall_congr' fun _ => e.good _
    · intro y hy
      choose x hx using fun u => e.covers _ (hy u)
      exact ⟨x, funext hx⟩
    · intro x x' h u
      apply hr
      rcases h u with h | ⟨h, h'⟩
      · exact .inl (congrArg e.f h)
      · exact .inr ⟨(e.good _).mp h, (e.good _).mp h'⟩

/-- A single triangle label. -/
structure Label where
  A : Type
  [fin : Fintype A]
  [add : AddCommGroup A]
  x : Plane
  y : Plane
  z : Plane

attribute [instance] Label.fin Label.add

namespace Label
variable (t : Label)

abbrev Index := t.A × t.A × t.A

def layout : Layout Plane t.Index := Layout.triple t.x t.y t.z t.A

def tensor : t.Index → ℂ := triple t.A ℂ

def cost : ℝ := perim3 t.x t.y t.z * bits t.A

end Label

/-- Book of triangle labels. -/
structure Book where
  I : Type
  [fin : Fintype I]
  lab : I → Label

attribute [instance] Book.fin

namespace Book
variable (b : Book)

abbrev Index := ∀ i, (b.lab i).Index

def layout : Layout Plane b.Index := Layout.pi fun i => (b.lab i).layout

def tensor : b.Index → ℂ := tpi fun i => (b.lab i).tensor

def cost : ℝ := ∑ i, (b.lab i).cost

theorem tensor_ne_zero (x : b.Index) :
    b.tensor x ≠ 0 ↔ ∀ i, (b.lab i).tensor (x i) ≠ 0 :=
  tpi_ne_zero

/-- Representable at cost `w`. -/
def Representable (L : Layout Plane X) (T : X → ℂ) (w : ℝ) : Prop :=
  ∃ b : Book, w = b.cost ∧ Nonempty (Embedding L T b.layout b.tensor)

/-- Support subgroup of a book. -/
def diag : AddSubgroup b.Index := AddSubgroup.ofSub {x | b.tensor x ≠ 0}
  ⟨0, by
    simp [tensor_ne_zero, Label.tensor, triple]⟩
  (by
    simp [tensor_ne_zero, Label.tensor, triple]
    intro x hx y hy i
    simp [← (hx i).1, ← (hy i).1, ← (hx i).2, ← (hy i).2])

/-- Same syndrome (same coset modulo the support). -/
def Similar (x y : b.Index) : Prop := x - y ∈ b.diag

end Book

/-! ## Packing grids

We will have a single-label amplifier using an R-by-R grid of inputs,
and producing R copies of fixed wires. Input placements have offsets
running through a grid adapted to the label triangle. We arrange a
product grid over all labels: along each slice we can run the amplifier
for that label, by taking the offsets from the other grids into account
as a translation.
-/

namespace Label

variable (t : Label)

def u : Plane := t.y - t.x
def v : Plane := t.z - t.y

/-- Lattice offset. -/
def offset (R : ℕ) (i j : ℕ) : Plane :=
  (R : ℝ)⁻¹ • ((i : ℝ) • t.u + (j : ℝ) • t.v)

/-- Placement in a grid. -/
def place {R : ℕ} (o : Plane) (c : Cell R) (z : Plane) : Plane :=
  t.offset R c.1 c.2 + o + (R : ℝ)⁻¹ • z

/-- Can extract copies of `W` from an array at placements `f`. -/
def Extract (W : Wires Plane) (δ : ℝ)
    {U : Type} (f : U → Plane → Plane) (H : Type) [Fintype H] : Prop :=
  CanRoute (Layout.pi fun u => t.layout.map (f u))
    (fun x => ∀ u, t.tensor (x u) ≠ 0)
    (fun x y => ∀ u, t.tensor (x u - y u) ≠ 0)
    (Layout.pi fun _ : H => W.layout)
    (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
    ((W.cost - t.cost + δ) * Fintype.card H)

/-- What we need of a single grid. -/
def HasGrid : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 ≤ C →
    ∃ W, ∀ᶠ R in Filter.atTop, ∀ o, ‖o‖ ≤ C →
      t.Extract W δ (t.place (R := R) o) (Fin R)

end Label

namespace Book

variable (b : Book)

abbrev Copies (R : ℕ) := b.I → Cell R

abbrev Tiles (R : ℕ) := Fin R × b.Copies R

def place {R : ℕ} (u : b.Tiles R) (z : Plane) : Plane :=
  (∑ i, (b.lab i).offset R (u.2 i).1 (u.2 i).2) + (R : ℝ)⁻¹ • z

open Filter

/-- All the output wires. -/
def bundle (W : b.I → Wires Plane) : Wires Plane where
  E := Σ i, (W i).E
  src p := (W p.1).src p.2
  dst p := (W p.1).dst p.2
  alphabet p := (W p.1).alphabet p.2

end Book
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_Final
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label pricing

We finish the proof by pricing the triangular grid protocol.

## Roadmap

* `Spec`: theorem interface `RobustPrice`, for targets built from
  wire and triangle labels.
* `BlockSpec`: the upstream wire obstruction we use. This rules
  out modular approximation at unbounded precision (with arbitrarily
  small entropy) and with a saving in price.
* `AmplifierSpec`: the geometric interface. We use R times as
  many tiles as output copies; each tile is scaled down by R. We want
  to pass any price saving on tiles to the outputs, and meanwhile
  amplify both error exponents.
* `Table`, `TablePush`, `AmplifyPrice`: the error and price analysis.
  The row/column estimates let us use linear charges for the two
  exponents. This reduces the problem entirely to the geometric interface.
* `Labels`: packs single-label grid constructions into full amplifiers.
* `Grid`: triangular grid routing by discrete integration (and
  reference for the inspiration).
* Here: an R-by-R grid transmits along R wires in each of four families.
  The grid lies in a bounded patch; the output wires are much longer,
  extending out far in both directions. We pay for connector wires
  between grid and outside endpoints, and for the protocol's auxiliary
  triangles. Per output copy, the connectors save twice the triangle
  cost and the auxiliaries cost once the triangle cost, up to errors.
  Hence the output wire price allows paying for everything including
  the tile (up to an arbitrarily small error).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label

open _root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

/-! ## Lattice geometry -/

variable (t : Label) {R : ℕ}

def dir : Side → Plane
  | .h => t.u
  | .v => t.v
  | .d => t.u + t.v

def corner : Leg → Plane
  | .a => t.x
  | .b => t.y
  | .c => t.z

def site (R : ℕ) (o : Plane) (p : Point) : Plane :=
  t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • (t.x - t.v)

variable (o : Plane)

def downSite (d : Down R) (l : Leg) : Plane :=
  t.site R o (down d l)

def track (p : Line R) (i : ℕ) : Plane :=
  t.site R o (shift (p.coord i))

def bound (C : ℝ) : ℝ := ‖t.u‖ + ‖t.v‖ + C + ‖t.x‖

/-! ## Pricing the protocol -/

def wires (f : Side → Plane) : Wires Plane where
  E := Tag
  src k := -f k.side
  dst k := f k.side
  alphabet _ := t.A

abbrev Board (t : Label) (R : ℕ) := (Input R t.A × Output R t.A) × Aux R t.A

def inLayout (R : ℕ) (o : Plane) : Layout Plane (Input R t.A) :=
  Layout.pi fun c => t.layout.map (t.place o c)

def outLayout (R : ℕ) (f : Side → Plane) : Layout Plane (Output R t.A) :=
  Layout.pi fun _ => (t.wires f).layout

def downLayout (d : Down R) : Layout Plane (Tri t.A) :=
  Layout.triple (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) t.A

def auxLayout (R : ℕ) (o : Plane) : Layout Plane (Aux R t.A) :=
  (Layout.pi (t.downLayout o)).prod
    (Layout.pi fun p => Layout.pi fun i => Layout.atom (t.track o p i) t.A)

def protocol (R : ℕ) (o : Plane) (f : Side → Plane) : Layout Plane (Board t R) :=
  ((t.inLayout R o).prod (t.outLayout R f)).prod (t.auxLayout R o)

variable (f : Side → Plane)

def connector (p : Line R) : ℝ :=
  dist (-f p.side) (t.track o p 0) + dist (f p.side) (t.track o p p.len)

/-- Auxiliary triangle budget, including halo. -/
def auxCost (R : ℕ) : ℝ := ((R : ℝ) + 1)^2 * ((R : ℝ)⁻¹ * t.cost)

def totalCost (R : ℕ) (o : Plane) (f : Side → Plane) : ℝ :=
  t.auxCost R + ∑ p : Line R, t.connector o f p * bits t.A

/-! ## The wire length estimate -/

def run (p : Line R) : ℝ :=
  ((R : ℝ)⁻¹ * p.len) * ‖t.dir p.side‖

def length (f : Side → Plane) (i : Tag) : ℝ :=
  dist (-f i.side) (f i.side)

/-! ## Finishing -/

open Filter

end Robust.Label

open Robust

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_Gate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sensor gates

This is the interface format for a **single-gate** variant of §S
of paper 1. The state (A to C) and memory (W to B) are just matrix
indices. Restrictions correspond to local changes at each port; they
include rectangular restrictions and are not required unitary or even
norm-bounded.

The ideal target has idle and two exchange wires as well as a read
operation. It has no catalyst in this format: a separate linear lift
will convert it to a product of planar shared labels, using an auxiliary
catalyst and wiring. Thus all finite-precision criteria can be formulated
on the gates themselves, independently of the catalyst.

Sizes in this interface are measured in bits (`Real.logb 2`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

variable {p q : Ports} {K : Type}

namespace Target

variable (t : Target)

def bitZ : ℝ := Real.logb 2 (Fintype.card t.Z)

/-- Sufficient numerical hypotheses. C is a dimension slack in bits,
R controls all excess prices over the baseline needed in the obstruction,
L controls format sizes in bits. -/
structure Valid : Prop where
  idle : Nonempty t.I
  read : Nonempty t.X
  swap : Nonempty t.Y
  inj_left (w) : Function.Injective (fun x => t.add x w)
  inj_right (x) : Function.Injective (t.add x)
  expansion : t.bitZ ≤ t.bitX + t.C
  slope_pos : 0 < t.γ
  slope : t.γ ≤ 1/10
  cells : 0 ≤ t.ν
  slants : 0 ≤ t.τ
  slack : 10 ≤ t.C
  gap : 1000 * t.C ≤ t.γ * (t.bitX + 2 * t.bitY - t.ν - 2 * t.τ)
  slack_le : t.C ≤ t.R
  excess : t.γ * t.M ≤ t.R
  excess_le : t.R ≤ t.L
  state : t.N ≤ t.L
  catalyst : (Fintype.card t.X : ℝ) ≤ t.L

end Target

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_GateAPI
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gate utilities and core multiplicity interface

Including:

* A restriction of a fixed gate can always be effected also by sparse matrices
  (as a function of only the **output** gate format size). In particular one can
  witness failure of polynomial identities on the orbit by sparse short
  parameters, independent of input size.
* Restriction preserves cell decompositions and low-rank corrections.
* Size estimates don't use catalyst budget in `Valid`.
* `Core` interface: a small integer high-multiplicity separator against the
  ideal gate for seams (including rank corrections). Used to build the
  arithmetic sensor.
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

namespace Restr
open Matrix

variable {α β K : Type} {p q : Ports}

structure AllSparse [Zero K] (d : ℕ) (g : Restr p q K) : Prop where
  a : Sparse d g.a
  w : Sparse d g.w
  c : Sparse d g.c
  b : Sparse d g.b

end Restr

open MatrixApprox
variable {p q r : Ports} {K L : Type} {s : Target}

/-! ## Restricting gates -/

namespace Restr

def map (g : Restr p q K) (f : K → L) : Restr p q L :=
  ⟨g.a.map f, g.w.map f, g.c.map f, g.b.map f⟩

open Classical in
noncomputable def id (p : Ports) (K : Type) [Zero K] [One K] : Restr p p K :=
  ⟨1, 1, 1, 1⟩

section
variable [Semiring K]

@[simp]
theorem id_act (M : Gate p K) : (id p K).act M = M := by
  classical
  simp [id, act, Matrix.kronecker]

def comp (g : Restr q r K) (h : Restr p q K) : Restr p r K :=
  ⟨h.a * g.a, h.w * g.w, g.c * h.c, g.b * h.b⟩

@[simp]
theorem act_zero (g : Restr p q K) : g.act 0 = 0 := by simp [act]

end

end Restr

/-! ## Cell realizations as data -/

structure CellData (p : Ports) (u : CellShape) (K : Type) where
  a : p.A → u.P → u.U → K
  c : p.C → u.P → u.U → K
  d : u.P → u.P → u.V → K
  e : p.B → p.W → u.U → u.U → u.V → K

variable {u : CellShape}

namespace CellData

def map (d : CellData p u K) (f : K → L) : CellData p u L where
  a a i x := f (d.a a i x)
  c c j y := f (d.c c j y)
  d i j v := f (d.d i j v)
  e b w x y v := f (d.e b w x y v)

def term [Mul K] (d : CellData p u K) (i j : u.P) (x y : u.U) (v : u.V) :
    Gate p K :=
  Matrix.of fun (c, b) (a, w) => d.a a i x * d.c c j y * d.d i j v * d.e b w x y v

def matrix [Semiring K] (d : CellData p u K) : Gate p K :=
  ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, d.term i j x y v

variable [CommSemiring K]

def restrict (d : CellData p u K) (g : Restr p q K) : CellData q u K where
  a a i x := ∑ t, g.a t a * d.a t i x
  c c j y := ∑ t, g.c c t * d.c t j y
  d := d.d
  e b w x y v := ∑ t, ∑ k, g.w t w * g.b b k * d.e k t x y v

end CellData

namespace Target
/-! ## Sizing -/

/-- Variant of `Valid` omitting the catalyst budget. -/
structure Admissible (t : Target) : Prop where
  idle : Nonempty t.I
  read : Nonempty t.X
  swap : Nonempty t.Y
  inj_left (w) : Function.Injective (fun x => t.add x w)
  inj_right (x) : Function.Injective (t.add x)
  expansion : t.bitZ ≤ t.bitX + t.C
  slope_pos : 0 < t.γ
  slope : t.γ ≤ 1/10
  cells : 0 ≤ t.ν
  slants : 0 ≤ t.τ
  slack : 10 ≤ t.C
  gap : 1000 * t.C ≤ t.γ * (t.bitX + 2 * t.bitY - t.ν - 2 * t.τ)
  slack_le : t.C ≤ t.R
  excess : t.γ * t.M ≤ t.R
  excess_le : t.R ≤ t.L
  state : t.N ≤ t.L

end Target

open _root_.OAI.NumberTheory.Transcendence.Tensor.Dual in
/-- Core multiplicity obstruction, the input to the arithmetic recurrence. -/
def Core (s : Target) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ f : (Fin n → s.ports.Index) → ℤ,
    (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (s.R ^ 20 * s.L * n)) ∧
    splitDot f 0 (s.ideal ℤ).asFn (s.ideal ℤ).asFn ≠ 0 ∧
    ∀ {K : Type} [Field K] [CharZero K] (M X B : Gate s.ports K),
      Seam s M → LowRank s.rankBudget X →
        PairVanishes f (1 / s.R ^ 5) (Gate.asFn (M + X)) B.asFn

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_RawPrice
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sensor gate price bounds

This file gives upper bounds at the raw gate layout. The layout has an
isosceles triangle of sites A (state input), B (memory output) and C
(state output), together with a site W (memory input) collinear with
B,C. These choices serve the lift calculation in the next file.

* Compare to a baseline price for sending state A → C and memory W → B.
* Arbitrary gates: gather the indices. Overhead O(R) despite possibly
  enormous state size.
* Low-rank corrections: factor between two nodes, using the logarithmic
  rank savings.
* Seam gates: place a node at each of A,B,C and one at the AC-midpoint.
  Vertical-tag cost is cheap. For aggregation, pay to move memory from W
  to B; the sum is priced at the sharp triangle width.

This gives a strict gap relative to the raw price benchmark.
Compare paper 1 §S, adapted here to the single-gate sensor formulation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor.Target

open MatrixApprox

variable (t : Target)

/-- Baseline price: two wires. -/
def baseline : ℝ := 2 * t.N + 2 * (1 + t.γ) * t.M

/-- A conservative raw price benchmark. -/
def benchmark : ℝ :=
  t.baseline + t.γ * (t.bitX + 2 * t.bitY) - 4 * t.C

/-! ## Plane geometry -/

def ht : ℝ := √(2 * t.γ + t.γ^2)
def siteA : Plane := !₂[-1, 0]
def siteC : Plane := !₂[1, 0]
def siteB : Plane := !₂[0, t.ht]
def siteW : Plane := !₂[-2, 3 * t.ht]
def mid : Plane := !₂[0, 0]
def quarter : Plane := !₂[-1/2, 0]

/-! ## Gate layout -/

def rawAt (w : Plane) : Layout Plane t.ports.Index :=
  ((Layout.atom siteC _).prod (Layout.atom t.siteB _)).prod
    ((Layout.atom siteA _).prod (Layout.atom w _))

abbrev raw := t.rawAt t.siteW
abbrev merged := t.rawAt t.siteB

/-! ## Rank pricing -/

/-! ## Seam pricing -/

end OAI.NumberTheory.Transcendence.Tensor.Sensor.Target
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_Lift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The single-gate sensor lift

We use a Laurent catalyst. This changes the construction of §S (paper 1)
and avoids a lower bound on an auxiliary product length for amortizing
a catalyst. Here the catalyst itself costs — and refunds — just one
W-to-C wire of alphabet X (up to O(1)).

Write x,w for X-labels. An added BC wire checks

    add xB wB = add xC wC.

On the ideal this forces xC = xW (using preservation of w). We want
also xW = xB; then necessarily all w match. Use catalyst wire
ends kW, kC ∈ X. Send both

    kW (from W), kC + xC (from C)

to B, where this time + is *integer* addition (enumerate X).
Check kW + xB = kC + xC. Then the sum of local exponents

    (xW² + 2*xW*kW) - 2*xC*(kC+xC) + xB²

on the ideal is (xW−xB)². Thus we can degenerate to exactly the
product of shared labels (including kW = kC), and compare prices by
the Laurent multiplicity theorem. Importantly, the degeneration
is priced on arbitrary raw tensors where the exponents need not be
nonnegative.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor.Target

open MatrixApprox _root_.OAI.NumberTheory.Transcendence.Tensor.Dual Classical

variable (t : Target)

/-! ## Lifted layout -/

abbrev Full :=
  (t.I × t.I) × (t.X × t.X × t.X) × (t.Y × t.Y) ×
    (t.X × t.X × t.X) × (t.Y × t.Y) × (t.X × t.X)

def full : Layout Plane t.Full :=
  (Layout.wire siteA siteC _).prod <|
  (Layout.triple siteA siteC t.siteB _).prod <|
  (Layout.wire siteA t.siteB _).prod <|
  (Layout.triple t.siteW siteC t.siteB _).prod <|
  (Layout.wire t.siteW siteC _).prod <|
  Layout.wire t.siteW siteC _

namespace Full
variable {t} (u : t.Full)

abbrev iA := u.1.1
abbrev iC := u.1.2
abbrev wA := u.2.1.1
abbrev wC := u.2.1.2.1
abbrev wB := u.2.1.2.2
abbrev hA := u.2.2.1.1
abbrev hB := u.2.2.1.2
abbrev xW := u.2.2.2.1.1
abbrev xC := u.2.2.2.1.2.1
abbrev xB := u.2.2.2.1.2.2
abbrev yW := u.2.2.2.2.1.1
abbrev yC := u.2.2.2.2.1.2
abbrev kW := u.2.2.2.2.2.1
abbrev kC := u.2.2.2.2.2.2

def aligned : Prop :=
  u.iA = u.iC ∧ (u.wA = u.wC ∧ u.wA = u.wB) ∧ u.hA = u.hB ∧
    (u.xW = u.xC ∧ u.xW = u.xB) ∧ u.yW = u.yC ∧ u.kW = u.kC

end Full

open Full

/-- Shared-label target. -/
def gold : t.Full → ℂ :=
  tmul (wire _ _) <| tmul (triple _ _) <| tmul (wire _ _) <|
    tmul (triple _ _) <| tmul (wire _ _) <| wire _ _

def standard : ℝ :=
  2 * t.bitI + (2 + t.γ) * t.bitX + (1 + t.γ) * t.bitY +
    3 * (1 + t.γ) * (2 * t.bitX + t.bitY)

/-! ## Lift with Laurent weights -/

abbrev Twice := Fin (2 * Fintype.card t.X)

/-- Integer encoding of X. -/
def code (x : t.X) : ℤ := (Fintype.equivFin t.X x).val

def plus (x y : t.X) : t.Twice :=
  ⟨(Fintype.equivFin _ x).val + (Fintype.equivFin _ y).val, by omega⟩

namespace Full
variable {t} (u : t.Full)

def zB := t.add u.xB u.wB

def zC := t.add u.xC u.wC

def gateIndex : t.ports.Index :=
  (((u.iC, u.wC, u.yC), u.zB, u.hB), (u.iA, u.wA, u.hA), u.xW, u.yW)

def check : Prop :=
  u.zB = u.zC ∧ t.plus u.kW u.xB = t.plus u.kC u.xC

def gateOK : Prop :=
  (u.iC = u.iA ∧ u.wC = u.wA ∧ u.yC = u.yW) ∧
    u.zB = t.add u.xW u.wA ∧ u.hB = u.hA

def weightW : ℤ := t.code u.xW ^ 2 + 2 * t.code u.xW * t.code u.kW

def weightC : ℤ := - 2 * t.code u.xC * (t.code u.kC + t.code u.xC)

def weightB : ℤ := t.code u.xB ^ 2

def weight : ℤ := u.weightW + u.weightC + u.weightB

end Full

def laurent : LaurentLift t.ports.Index t.Full where
  row := gateIndex
  sign u := if u.check then 1 else 0
  bound u := by split <;> norm_num
  degree := weight

/-! ## Pricing the lift -/

/-- Cost for the check (send three labels to B). -/
def extra : ℝ :=
  dist siteC t.siteB * bits t.Z +
    dist t.siteW t.siteB * bits t.X + dist siteC t.siteB * bits t.Twice

end OAI.NumberTheory.Transcendence.Tensor.Sensor.Target
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_Principle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sensor principle assembly interface

We derive the sensor from a separated, single-target core obligation. This way the
price/multiplicity argument does not need to know anything about the place transfer
argument; the interface is only the existence of an integral functional satisfying
some identities.
-/

section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

/-- Core multiplicity obstruction (on the target's compact port sizes only). -/
class SensorCore : Prop where
  core (s : Target) : s.Admissible → Core s

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic transfer in the sensor

We implement all the rules of the single-gate game from just the multiplicity core.
Work in dual form: we keep one integral functional fixed. Defeat of a gate will
mean it passes all the corresponding multiplicity tests after restriction to target
size, with allowed rank corrections.

* Field passage and closedness are free, because parameters can be moved polynomially.
* The arithmetic transfer rule is now the split-power step with multiplicity as fuel.
  To avoid any dependence on raw format sizes or heights of test parameters:
  (1) after fixing the gate we can sparsify the restriction (even if other
  continuations don't implement the same restrictions anymore!); and
  (2) it suffices to test on roots of unity.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open _root_.OAI.NumberTheory.Transcendence.Tensor.Dual MatrixApprox

namespace Impl
variable {p q : Ports} {K L : Type} {n : ℕ} {f : (Fin n → q.Index) → ℤ}
  {θ θ' r r' : ℝ}

section
variable [Field K] [Field L] {M X : Gate p K}

/-- Defeat = vanishing against all tests. -/
def Loses (f : (Fin n → q.Index) → ℤ) (θ r : ℝ) (M : Gate p K) : Prop :=
  ∀ (g : Restr p q K) (X : Gate q K), LowRank r X →
    ∀ B : Gate q K, PairVanishes f θ (Gate.asFn (g.act M + X)) B.asFn

open MvPolynomial

end

/-! ## Estimates at one place -/

open Real (exp)
open Matrix

/-! ## Transfer -/

open Arith Arith.Emb

/-! ## Constants -/

/-! ## Separation -/

end Impl

open Impl
open Real (exp)

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Tropical_Object
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

/-- A raw nonzero tensor. -/
structure Raw (S : Type) where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → ℂ
  ne_zero : val ≠ 0

attribute [instance] Raw.finite

variable {r s t : Raw S}

namespace Raw

abbrev of [Finite X] (L : Layout S X) (T : X → ℂ) (h : T ≠ 0) : Raw S := ⟨X, L, T, h⟩

lemma exists_ne (r : Raw S) : ∃ x, r.val x ≠ 0 := by
  by_contra! h
  exact r.ne_zero (funext h)

instance instNonemptyX (r : Raw S) : Nonempty r.X :=
  let ⟨x, _⟩ := r.exists_ne
  ⟨x⟩

def Iso (r s : Raw S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)

lemma Iso.refl (r : Raw S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩

lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩

lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩

def isoSetoid (S : Type) : Setoid (Raw S) :=
  ⟨Iso, Iso.refl, Iso.symm, Iso.trans⟩

end Raw

/-- Object (tensor up to layout isomorphism). -/
def Obj (S : Type) := Quotient (Raw.isoSetoid S)

def Raw.obj (r : Raw S) : Obj S := Quotient.mk _ r

lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Iso r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid S) r s⟩

@[elab_as_elim]
lemma Obj.induct {motive : Obj S → Prop} (o : Obj S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk

lemma Obj.exists_rep (o : Obj S) : ∃ r : Raw S, r.obj = o :=
  Quotient.mk_surjective o

/-! ### Commutative monoid -/

abbrev Raw.one (S : Type) : Raw S :=
  .of (.subsingle S Unit) (fun _ => 1) fun h => one_ne_zero (congrFun h ())

abbrev Raw.prod (r s : Raw S) : Raw S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val) fun h => by
    obtain ⟨x, hx⟩ := r.exists_ne
    obtain ⟨y, hy⟩ := s.exists_ne
    exact mul_ne_zero hx hy (congrFun h (x, y))

instance instOneObj : One (Obj S) := ⟨(Raw.one S).obj⟩

instance instMulObj : Mul (Obj S) where
  mul := Quotient.lift₂ (fun r s : Raw S => (r.prod s).obj) (by
    rintro r s r' s' ⟨e, he, hv⟩ ⟨f, hf, hw⟩
    exact Raw.obj_eq.mpr ⟨e.prodCongr f,
      fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
      fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩)

@[simp] lemma Raw.one_obj : (Raw.one S).obj = 1 := rfl

@[simp] lemma Raw.prod_obj (r s : Raw S) : (r.prod s).obj = r.obj * s.obj := rfl

instance instCommMonoidObj : CommMonoid (Obj S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩

namespace Raw

abbrev pi [Fintype I] (R : I → Raw S) : Raw S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val) fun h => by
    choose x hx using fun i => (R i).exists_ne
    have g : ∏ i, (R i).val (x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    exact g (congrFun h x)

@[simp] lemma pi_obj [Fintype I] (R : I → Raw S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩

abbrev power (r : Raw S) (n : ℕ) := pi (fun _ : Fin n => r)

@[simp] lemma power_obj (r : Raw S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Mapping sites -/

abbrev map (f : S → S') (r : Raw S) : Raw S' :=
  .of (r.lay.map f) r.val r.ne_zero

lemma map_prod (f : S → S') (r s : Raw S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L _ (r.prod s).ne_zero) (Layout.map_prod ..)

lemma map_one (f : S → S') : map f (one S) = one S' := by
  refine congrArg (fun L => of L _ (one S).ne_zero)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  ext
  simp

lemma map_map (f : S → S') (g : S' → S'') (r : Raw S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_comp ..).symm

lemma map_id (r : Raw S) : r.map id = r :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_id _)

lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩

end Raw

def Obj.map (f : S → S') : Obj S →* Obj S' where
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun _ _ h => Raw.obj_eq.mpr (Raw.Iso.map h f))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)

@[simp] lemma Raw.map_obj (f : S → S') (r : Raw S) :
    (r.map f).obj = Obj.map f r.obj := rfl

lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)

lemma Obj.map_id (x : Obj S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)

/-! ### Bounds -/

@[simp] lemma B_zero : B 0 = 1 := pow_zero _
lemma B_pos (k : ℕ) : 0 < B k := pow_pos (by norm_num) _
lemma B_nn (k : ℕ) : 0 ≤ B k := (B_pos k).le
lemma B_mono : Monotone B := fun _ _ h => pow_le_pow_right₀ (by norm_num) h
lemma one_le_B (k : ℕ) : 1 ≤ B k := B_zero ▸ B_mono (Nat.zero_le k)
lemma B_add (k l : ℕ) : B (k + l) = B k * B l := pow_add ..
lemma B_mul (k l : ℕ) : B (k * l) = B k ^ l := pow_mul ..
lemma B_inv_mono {k l} (h : k ≤ l) : (B l)⁻¹ ≤ (B k)⁻¹ :=
  inv_anti₀ (B_pos k) (B_mono h)

lemma exists_le_B (x : ℝ) : ∃ k, x ≤ B k :=
  (pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)).imp (fun _ => le_of_lt)

lemma exists_forall_le_B {J : Type*} [Finite J] (f : J → ℝ) : ∃ k, ∀ j, f j ≤ B k := by
  obtain ⟨x, hx⟩ := (Set.finite_range f).bddAbove
  obtain ⟨k, hk⟩ := exists_le_B x
  exact ⟨k, fun j => le_trans (hx (Set.mem_range_self j)) hk⟩

structure Raw.Bounded (r : Raw S) (k : ℕ) : Prop where
  card : Nat.card r.X ≤ 2 ^ k
  norm_le (x) : ‖r.val x‖ ≤ B k
  lower : ∃ x, (B k)⁻¹ ≤ ‖r.val x‖

variable {k l : ℕ}

namespace Raw

lemma Bounded.mono (h : r.Bounded k) (hkl : k ≤ l) : r.Bounded l where
  card := h.card.trans (Nat.pow_le_pow_right (by decide) hkl)
  norm_le x := (h.norm_le x).trans (B_mono hkl)
  lower := h.lower.imp fun _ hx => (B_inv_mono hkl).trans hx

lemma Bounded.iso (h : r.Bounded k) (e : r.Iso s) : s.Bounded k := by
  obtain ⟨f, _, hv⟩ := e
  refine ⟨by rw [← Nat.card_congr f]; exact h.card, fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := f.surjective y
    rw [← hv]
    exact h.norm_le _
  · obtain ⟨x, hx⟩ := h.lower
    exact ⟨f x, by rw [← hv]; exact hx⟩

lemma exists_bounded (r : Raw S) : ∃ k, r.Bounded k := by
  obtain ⟨x, hx⟩ := r.exists_ne
  obtain ⟨m, hm⟩ := exists_le_B ‖r.val x‖⁻¹
  obtain ⟨n, hn⟩ := exists_forall_le_B (fun y => ‖r.val y‖)
  exact ⟨Nat.card r.X + m + n,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    fun y => (hn y).trans (B_mono (by omega)),
    x, (B_inv_mono (show m ≤ _ by omega)).trans (by
      simpa using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hx)) hm)⟩

lemma bounded_one : (one S).Bounded 0 :=
  ⟨by change Nat.card Unit ≤ _; simp,
   fun _ => (norm_one.trans B_zero.symm).le,
   (), by change _ ≤ ‖(1:ℂ)‖; simp⟩

lemma Bounded.prod (h : r.Bounded k) (g : s.Bounded l) :
    (r.prod s).Bounded (k + l) where
  card := by
    change Nat.card (r.X × s.X) ≤ _
    rw [Nat.card_prod, pow_add]
    exact Nat.mul_le_mul h.card g.card
  norm_le x := by
    change ‖r.val x.1 * s.val x.2‖ ≤ _
    rw [norm_mul, B_add]
    exact mul_le_mul (h.norm_le _) (g.norm_le _) (norm_nonneg _) (B_nn _)
  lower := by
    obtain ⟨x, hx⟩ := h.lower
    obtain ⟨y, hy⟩ := g.lower
    refine ⟨(x, y), ?_⟩
    change _ ≤ ‖r.val x * s.val y‖
    rw [norm_mul, B_add, mul_inv]
    exact mul_le_mul hx hy (inv_nonneg.mpr (B_nn _)) (norm_nonneg _)

lemma Bounded.map (h : r.Bounded k) (f : S → S') : (r.map f).Bounded k :=
  ⟨h.card, h.norm_le, h.lower⟩

lemma lower_factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    ∃ y, (B (k + l))⁻¹ ≤ ‖s.val y‖ := by
  obtain ⟨⟨x, y⟩, hg⟩ := g.lower
  change _ ≤ ‖r.val x * s.val y‖ at hg
  rw [norm_mul] at hg
  refine ⟨y, ?_⟩
  rw [B_add, mul_inv, inv_mul_le_iff₀ (B_pos _)]
  exact hg.trans (mul_le_mul_of_nonneg_right (h.norm_le _) (norm_nonneg _))

end Raw

variable {x y : Obj S}

namespace Obj

def Bounded (x : Obj S) (k : ℕ) : Prop :=
  Quotient.lift (fun r : Raw S => r.Bounded k) (fun _ _ e => propext
    ⟨fun h => h.iso e, fun h => h.iso (Raw.Iso.symm e)⟩) x

@[simp] lemma bounded_obj : r.obj.Bounded k ↔ r.Bounded k := Iff.rfl

lemma Bounded.mono (h : x.Bounded k) (hkl : k ≤ l) : x.Bounded l := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).mono hkl

lemma exists_bounded (x : Obj S) : ∃ k, x.Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact r.exists_bounded

lemma bounded_one : (1 : Obj S).Bounded 0 := Raw.bounded_one

lemma Bounded.mul (h : x.Bounded k) (g : y.Bounded l) : (x * y).Bounded (k + l) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact (bounded_obj.mp h).prod (bounded_obj.mp g)

lemma Bounded.pow (h : x.Bounded k) (n : ℕ) : (x ^ n).Bounded (k * n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact bounded_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

lemma bounded_prod {a : I → Obj S} {b : I → ℕ} (s : Finset I)
    (h : ∀ i, (a i).Bounded (b i)) :
    (∏ i ∈ s, a i).Bounded (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact bounded_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

lemma Bounded.map (h : x.Bounded k) (f : S → S') : (map f x).Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).map f

end Obj

/-! ### Allowed objects -/

variable {m : Mode}

namespace Obj

def Allowed (x : Obj S) (m : Mode) : Prop :=
  Quotient.lift (fun r : Raw S => m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) (by
    rintro r s ⟨e, _, he⟩
    simp_rw [he]
    exact congrArg (fun P => m = .mod → P)
      (propext (e.surjective.forall (p := fun i => s.val i = 0 ∨ s.val i = 1)).symm)) x

lemma allowed_obj : r.obj.Allowed m ↔ (m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) := Iff.rfl

@[simp] lemma allowed_strict (x : Obj S) : x.Allowed .strict := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simp [allowed_obj]

lemma allowed_one : (1 : Obj S).Allowed m := by
  rw [← Raw.one_obj, allowed_obj]
  exact fun _ _ => .inr rfl

lemma Allowed.mul (h : x.Allowed m) (g : y.Allowed m) : (x * y).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, allowed_obj]
  rintro hm ⟨i, j⟩
  change r.val i * s.val j = _ ∨ r.val i * s.val j = _
  rcases allowed_obj.mp h hm i with h|h <;>
    rcases allowed_obj.mp g hm j with g|g <;> simp [h, g]

lemma Allowed.pow (h : x.Allowed m) (n : ℕ) : (x ^ n).Allowed m := by
  induction n with
  | zero => rw [pow_zero]; exact allowed_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma allowed_prod {a : I → Obj S} (s : Finset I)
    (h : ∀ i, (a i).Allowed m) : (∏ i ∈ s, a i).Allowed m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact allowed_one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

lemma Allowed.map (h : x.Allowed m) (f : S → S') : (map f x).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rw [allowed_obj] at h; rw [← Raw.map_obj, allowed_obj]
  exact h

end Obj

/-! ### Wires -/

open Classical

namespace Raw

abbrev edge (a b : S) (X : Type) [Finite X] [Nonempty X] : Raw S :=
  .of (.wire a b X) (wire X ℂ) (by
    intro h
    have := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
    simp [wire] at this)

variable (a b : S) [Finite X] [Nonempty X]

lemma edge_allowed : (edge a b X).obj.Allowed m := by
  rw [Obj.allowed_obj]
  intro _ x
  change wire X ℂ x = _ ∨ wire X ℂ x = _
  unfold wire
  split
  · exact .inr rfl
  · exact .inl rfl

lemma map_edge (f : S → S') : (edge a b X).map f = edge (f a) (f b) X := by
  refine congrArg (fun L => of L _ (edge a b X).ne_zero)
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]

lemma edge_pow (n : ℕ) :
    (edge a b X).obj ^ n = (edge a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X ℂ (p i) = wire _ ℂ (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]

variable [Fintype S]

/-- Star of wires sharing one endpoint. -/
abbrev star (a : S) (X : Type) [Finite X] [Nonempty X] :=
  pi (fun b => edge a b X)

lemma star_obj : (star a X).obj = ∏ b, (edge a b X).obj := pi_obj _

lemma star_allowed : (star a X).obj.Allowed m := by
  rw [star_obj]
  exact Obj.allowed_prod _ (fun _ => edge_allowed _ _)

lemma star_pow (n : ℕ) :
    (star a X).obj ^ n = (star a (Fin n → X)).obj := by
  simp_rw [star_obj, ← Finset.prod_pow, edge_pow]

end Raw

/-! ### One bounded restriction -/

/-- `Realizes r L k T`: `T` in layout `L` is realized from `r` by local restriction
with all kernel entries bounded in norm by `2^k`. Cf. `Layout.Res`. -/
def Realizes (r : Raw S) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
    (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ᶠ i, r.val i * F (i, x)

lemma norm_total_le {J : Type*} [Fintype J] {f : J → ℂ} {a : ℝ}
    (hc : Nat.card J ≤ 2 ^ k) (ha : 0 ≤ a) (h : ∀ j, ‖f j‖ ≤ a) :
    ‖∑ j, f j‖ ≤ B k * a := by
  refine (norm_sum_le_of_le _ (fun j _ => h j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, B]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha

namespace Realizes

variable {L : Layout S X} {M : Layout S Y} {T : X → ℂ}

lemma iff_sum [Fintype r.X] : Realizes r L k T ↔
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ i, r.val i * F (i, x) := by
  simp only [Realizes, finsum_eq_sum_of_fintype]

lemma congr (h : Realizes r L k T) {T'} (e : ∀ x, T x = T' x) :
    Realizes r L k T' := funext e ▸ h

lemma mono (h : Realizes r L k T) (hkl : k ≤ l) : Realizes r L l T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, hp, fun p => (hb p).trans (B_mono hkl), he⟩

lemma map (h : Realizes r L k T) (f : S → S') :
    Realizes (r.map f) (L.map f) k T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, Layout.map_prod .. ▸ hp.map f, hb, he⟩

lemma pull (h : Realizes r L k T) {f : Y → X} (hf : M.Local L f) :
    Realizes r M k (fun y => T (f y)) := by
  obtain ⟨F, hp, hb, he⟩ := h
  have a : (r.lay.prod M).Local (r.lay.prod L) (fun p => (p.1, f p.2)) :=
    fun i _ _ g => ⟨g.1, hf i g.2⟩
  exact ⟨_, hp.pull a, fun _ => hb _, fun _ => he _⟩

lemma source (h : Realizes r L k T) (e : r.obj = s.obj) : Realizes s L k T := by
  obtain ⟨F, hp, hb, he⟩ := h
  obtain ⟨f, hf, hv⟩ := Raw.obj_eq.mp e.symm
  have a : (s.lay.prod L).Local (r.lay.prod L) (fun p => (f p.1, p.2)) :=
    fun i _ _ g => ⟨hf i g.1, g.2⟩
  refine ⟨_, hp.pull a, fun _ => hb _, fun x => ?_⟩
  rw [he]
  exact (finsum_eq_of_bijective f f.bijective (fun i => by rw [hv])).symm

lemma local_mul {f : X → r.X} (hf : L.Local r.lay f)
    {g : X → ℂ} (hg : L.Pure g) (hb : ∀ x, ‖g x‖ ≤ B k) :
    Realizes r L k (fun x => r.val (f x) * g x) := by
  let := Fintype.ofFinite r.X
  let a := r.lay.local_snd L
  refine iff_sum.mpr ⟨_,
    (hg.pull a).mul (Layout.pure_eq (r.lay.local_fst L) (hf.comp a)), ?_, ?_⟩
  · intro p
    split
    · rw [mul_one]; exact hb _
    · rw [mul_zero, norm_zero]; exact B_nn _
  · intro x
    simp

lemma refl (r : Raw S) (k : ℕ) : Realizes r r.lay k r.val := by
  simpa using local_mul (r := r) (k := k) r.lay.local_id
    (r.lay.pure_const (1:ℂ)) (by intro; rw [norm_one]; exact one_le_B _)

lemma factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    Realizes (r.prod s) r.lay (k + l) r.val := by
  obtain ⟨y, hy⟩ := Raw.lower_factor h g
  have hn := inv_pos.mpr (B_pos (k + l))
  have hne := norm_pos_iff.mp (hn.trans_le hy)
  have hf : r.lay.Local (r.prod s).lay (fun x => (x, y)) :=
    r.lay.local_id.prod (r.lay.local_const s.lay y)
  refine (local_mul hf (r.lay.pure_const (s.val y)⁻¹) ?_).congr (fun x => ?_)
  · intro x
    rw [norm_inv]
    simpa using inv_anti₀ hn hy
  · exact mul_inv_cancel_right₀ hne _

lemma of_dvd (h : r.Bounded k) (g : s.Bounded l) (d : r.obj ∣ s.obj) :
    Realizes s r.lay (k + l) r.val := by
  obtain ⟨x, e⟩ := d
  obtain ⟨t, rfl⟩ := x.exists_rep
  rw [← Raw.prod_obj] at e
  exact (factor h (g.iso (Raw.obj_eq.mp e))).source e.symm

lemma prod (h : Realizes r L k T) {U} (g : Realizes s M l U) :
    Realizes (r.prod s) (L.prod M) (k + l) (tmul T U) := by
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨G, gp, gb, ge⟩ := iff_sum.mp g
  let D := (r.lay.prod s.lay).prod (L.prod M)
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2.1)) :=
    fun _ _ _ h => ⟨h.1.1, h.2.1⟩
  have b : D.Local (s.lay.prod M) (fun p => (p.1.2, p.2.2)) :=
    fun _ _ _ h => ⟨h.1.2, h.2.2⟩
  refine iff_sum.mpr ⟨_, (hp.pull a).mul (gp.pull b), ?_, ?_⟩
  · intro p
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro p
    rw [tmul_apply, he, ge, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_mul_mul_comm (r.val i) _ (s.val j) _

lemma change_target (h : Realizes r s.lay k s.val) (e : s.obj = t.obj) :
    Realizes r t.lay k t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp e.symm
  (h.pull hf).congr (fun _ => (hv _).symm)

lemma power (h : Realizes r s.lay k s.val) (n : ℕ) :
    Realizes (r.power n) (s.power n).lay (k * n) (s.power n).val := by
  induction n with
  | zero =>
    exact change_target (refl _ _) (by simp)
  | succ n ih =>
    rw [Nat.mul_succ]
    have g : Realizes _ ((s.power n).prod s).lay _ ((s.power n).prod s).val := ih.prod h
    exact change_target (g.source (by simp [pow_succ])) (by simp [pow_succ])

lemma exists_of_res [Finite X] (h : r.lay.Res r.val L T) : ∃ k, Realizes r L k T := by
  obtain ⟨F, hp, he⟩ := h
  obtain ⟨k, hk⟩ := exists_forall_le_B (fun p => ‖F p‖)
  exact ⟨k, F, hp, hk, he⟩

/-- Compose another pure kernel, paying for its size and the intermediate dimension. -/
lemma post [Fintype X] (h : Realizes r L k T) {G : X × Y → ℂ}
    (gp : (L.prod M).Pure G) (gb : ∀ p, ‖G p‖ ≤ B l)
    {d : ℕ} (hc : Nat.card X ≤ 2 ^ d) :
    Realizes r M (d + (k + l)) (fun y => ∑ x, T x * G (x, y)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  let D := (r.lay.prod M).prod L
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have b : D.Local (L.prod M) (fun p => (p.2, p.1.2)) :=
    fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine iff_sum.mpr ⟨_, ((hp.pull a).mul (gp.pull b)).contract, ?_, ?_⟩
  · intro p
    rw [B_add]
    refine norm_total_le hc (B_nn _) (fun x => ?_)
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro y
    simp_rw [he, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- Multiplexing using wires. For each label i, push r forward by an i-dependent
local map and multiply by a scalar. Add these using one restriction, consuming only
one r (and a star of label wires). -/
lemma mux [Fintype S] [Fintype r.X] [Fintype I] [Nonempty I] [DecidableEq X]
    (a : S) (f : I → r.X → X) (hf : ∀ i, r.lay.Local L (f i))
    (c : I → ℂ) (hc : ∀ i, ‖c i‖ ≤ B k) :
    Realizes (r.prod (Raw.star a I)) L k
      (fun x => ∑ i, ∑ u, if f i u = x then r.val u * c i else 0) := by
  let D : Layout S ((r.X × (S → I × I)) × X) := (r.lay.prod (Raw.star a I).lay).prod L
  -- Center reads first endpoints; select only constant labels and apply the scalar.
  let weight (g : S → I) : ℂ := if ∀ b, g b = g a then c (g a) else 0
  let w (l : S → I × I) := weight (fun b => (l b).1)
  have hw : D.At a (fun p => w p.1.2) :=
    fun _ _ h => congrArg weight (funext (fun b => (h.1.2 b).1 rfl))
  -- Each site reads its label at second endpoint and applies the local function.
  let gate (b : S) (p : ((r.X × (S → I × I)) × X)) : ℂ :=
    if L.coord b (f (p.1.2 b).2 p.1.1) = L.coord b p.2 then 1 else 0
  have hg (b : S) : D.At b (gate b) := by
    intro p q h
    dsimp only [gate]
    simp only [(h.1.2 b).2 rfl,
      (L.coord_eq_iff ..).mpr h.2,
      (L.coord_eq_iff ..).mpr (hf (q.1.2 b).2 b h.1.1)]
  let F (p : ((r.X × (S → I × I)) × X)) := w p.1.2 * ∏ b, gate b p
  refine iff_sum.mpr ⟨F, hw.pure.mul (Layout.pure_prod (fun b _ => (hg b).pure)), ?_, ?_⟩
  · intro p
    have hw : ‖w p.1.2‖ ≤ B k := by
      dsimp only [w, weight]
      split
      · exact hc _
      · rw [norm_zero]; exact B_nn _
    simp only [F, gate, Finset.prod_boole]
    split
    · rw [mul_one]; exact hw
    · rw [mul_zero, norm_zero]; exact B_nn _
  intro x
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  let d (i : I) (_ : S) := (i, i)
  refine Fintype.sum_of_injective d
    (fun _ _ h => congrArg Prod.fst (congrFun h a)) _ _ ?_ ?_
  · intro l hl
    change r.val u * (∏ b, wire I ℂ (l b)) * _ = 0
    by_cases he : ∀ b, (l b).1 = (l b).2
    · have hn : ¬ ∀ b, (l b).1 = (l a).1 := fun h =>
        hl ⟨(l a).1, funext fun b => Prod.ext (h b).symm ((h b).symm.trans (he b))⟩
      simp [F, w, weight, hn]
    · simp [wire, Finset.prod_boole, he]
  · intro i
    have eq : (∀ b, L.rel b (f i u) x) ↔ f i u = x :=
      ⟨L.separate, fun h => h ▸ fun _ => L.refl ..⟩
    change _ = r.val u * (∏ b, wire I ℂ (d i b)) * _
    simp [d, wire, F, w, weight, gate, Finset.prod_boole, eq]

lemma from_star [Fintype S] [Finite I] [Nonempty I]
    (a : S) (hc : Nat.card r.X ≤ Nat.card I) (h : ∀ x, ‖r.val x‖ ≤ B k) :
    Realizes (Raw.star a I) r.lay k r.val := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite r.X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨g, hg⟩ := e.injective.hasLeftInverse
  let c (i : I) := if e (g i) = i then r.val (g i) else 0
  have hb (i) : ‖c i‖ ≤ B k := by
    dsimp only [c]
    split
    · exact h _
    · rw [norm_zero]; exact B_nn _
  have hm := mux (L := r.lay) (r := Raw.one S) a
    (fun i _ => g i) (fun _ => Layout.local_const _ _ _) c hb
  refine (hm.source (by simp)).congr ?_
  intro x
  change ∑ i, ∑ _ : Unit, (if g i = x then 1 * c i else 0) = _
  simp only [Fintype.sum_unique, one_mul]
  rw [Finset.sum_eq_single_of_mem (e x) (Finset.mem_univ _)]
  · simp [c, hg x]
  · intro i _ hne
    split
    · rename_i hi; simp [c, hi, Ne.symm hne]
    · rfl

end Realizes

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Tropical_Simulation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

local notation "gi" => GaussianInt.toComplex

variable {S S' X Y I : Type} {m : Mode}
variable {p q d k l : ℕ}

/-- Approximate agreement in the given mode and precision. -/
def Close : Mode → ℕ → ℂ → ℂ → Prop
  | .strict, _, x, y => x = y
  | .mod, p, x, y => ∃ a, ‖x - y - 2 ^ p * gi a‖ ≤ (B p)⁻¹

lemma inv_B_nn (k : ℕ) : 0 ≤ (B k)⁻¹ := inv_nonneg.mpr (B_nn k)

lemma B_mul_inv (k l : ℕ) : B k * (B (l + k))⁻¹ = (B l)⁻¹ := by
  rw [add_comm, B_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (B_pos k).ne', one_mul]

lemma half_B (k : ℕ) : (B (k + 1))⁻¹ + (B (k + 1))⁻¹ = (B k)⁻¹ := by
  rw [← two_mul, show (2 : ℝ) = B 1 from (pow_one _).symm, B_mul_inv]

section Close
variable {x y z : ℂ}

lemma Close.of_norm (h : ‖x - y‖ ≤ (B p)⁻¹) : Close .mod p x y :=
  ⟨0, by simpa using h⟩

lemma Close.refl (x : ℂ) : Close m p x x := by
  cases m with
  | strict => rfl
  | mod => exact .of_norm (by rw [sub_self, norm_zero]; exact inv_B_nn _)

lemma Close.mono (h : Close m q x y) (hp : p ≤ q) : Close m p x y := by
  cases m with
  | strict => exact h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    refine ⟨2 ^ k * a, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add]
    exact ha.trans (B_inv_mono hp)

lemma Close.sum [Fintype I] {f g : I → ℂ} (hc : Nat.card I ≤ 2 ^ k)
    (h : ∀ i, Close m (p + k) (f i) (g i)) :
    Close m p (∑ i, f i) (∑ i, g i) := by
  cases m with
  | strict => exact Finset.sum_congr rfl fun i _ => h i
  | mod =>
    simp only [Close] at h
    choose a ha using h
    refine ⟨2 ^ k * ∑ i, a i, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add, map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact (norm_total_le hc (inv_B_nn _) ha).trans_eq (B_mul_inv ..)

lemma Close.trans (h : Close m (p + 1) x y) (g : Close m (p + 1) y z) :
    Close m p x z := by
  cases m with
  | strict => exact Eq.trans h g
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    refine ⟨2 * (a + b), ?_⟩
    rw [map_mul, map_ofNat, ← mul_assoc, ← pow_succ, map_add, mul_add,
      ← sub_add_sub_cancel x y z, add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add ha hb).trans_eq (half_B _))

lemma Close.mul (h : Close m (p + k) x y)
    (hz : m = .mod → Dyadic k z ∧ ‖z‖ ≤ B k) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨⟨b, hb⟩, hn⟩ := hz rfl
    refine ⟨b * a, ?_⟩
    rw [map_mul, ← hb, mul_right_comm (2 ^ k), ← mul_assoc, ← mul_assoc,
      ← pow_add, ← sub_mul, ← sub_mul, norm_mul, mul_comm]
    exact (mul_le_mul hn ha (norm_nonneg _) (B_nn _)).trans_eq (B_mul_inv ..)

lemma Close.mul_bit (h : Close m p x y) (hz : m = .mod → z = 0 ∨ z = 1) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    rcases hz rfl with rfl | rfl
    · rw [mul_zero, mul_zero]
      exact .refl _
    · rwa [mul_one, mul_one]

end Close

/-! ### Rounding pure tensors -/

lemma bounded_factors [Fintype S] [Nonempty S] [Finite X]
    {L : Layout S X} {F : X → ℂ} (hp : L.Pure F) (hb : ∀ x, ‖F x‖ ≤ B k) :
    ∃ f : S → X → ℂ, (∀ s, L.At s (f s)) ∧
      (∀ s x, ‖f s x‖ ≤ B k) ∧ ∀ x, F x = ∏ s, f s x := by
  classical
  by_cases h : ∀ x, F x = 0
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro _ _; rw [norm_zero]; exact B_nn _
    · intro x; simp [h]
  obtain ⟨y, hy⟩ := not_forall.mp h
  have : Nonempty X := ⟨y⟩
  obtain ⟨g, hg, he⟩ := hp.factor_all
  choose p hmax using fun s => Finite.exists_max (fun x => ‖g s x‖)
  obtain ⟨z, hz⟩ := L.glue y p
  have hm (s x) : ‖g s x‖ ≤ ‖g s z‖ := by
    rw [hg s _ _ (hz s)]
    exact hmax s x
  have hn (s) : 0 < ‖g s z‖ := by
    change F y ≠ 0 at hy
    rw [he, Finset.prod_ne_zero_iff] at hy
    exact (norm_pos_iff.mpr (hy _ (Finset.mem_univ s))).trans_le (hm s y)
  have hz0 : F z ≠ 0 := by
    rw [he, Finset.prod_ne_zero_iff]
    exact fun s _ => norm_pos_iff.mp (hn s)
  let a := Classical.arbitrary S
  let c (s : S) := if s = a then F z else 1
  refine ⟨fun s x => c s * (g s x / g s z), ?_, ?_, ?_⟩
  · exact fun s => (hg s).then_apply (fun w => c s * (w / g s z))
  · intro s x
    rw [norm_mul, norm_div]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hn s)).mpr (hm s x))).trans ?_
    dsimp only [c]
    split
    · exact hb z
    · rw [norm_one]; exact one_le_B _
  · intro x
    have hc : ∏ s, c s = F z := by simp [c]
    rw [Finset.prod_mul_distrib, hc, Finset.prod_div_distrib, ← he x, ← he z,
      mul_div_cancel₀ _ hz0]

lemma norm_prod_B (s : Finset I) {f : I → ℂ} (hf : ∀ i, ‖f i‖ ≤ B k) :
    ‖∏ i ∈ s, f i‖ ≤ B (k * s.card) := by
  rw [norm_prod, B_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hf i)

lemma perturb_prod (s : Finset I) {f g : I → ℂ} {ε : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ B k) (hg : ∀ i, ‖g i‖ ≤ B k)
    (hε : 0 ≤ ε) (he : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ B ((k + 1) * s.card) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert i s hi ih =>
    let l := (k + 1) * s.card
    have ew : B ((k + 1) * (insert i s).card) * ε =
        B k * (B l * ε) + B (l + k) * ε := by
      rw [Finset.card_insert_of_notMem hi, mul_add, mul_one,
        ← add_assoc, B_add _ 1, show B 1 = 2 from pow_one _]
      change B (l + k) * 2 * ε = _
      rw [mul_two, add_mul, B_add, mul_comm (B l), mul_assoc]
    rw [ew, Finset.prod_insert hi, Finset.prod_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _).trans ?_
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, mul_comm ‖f i - g i‖]
    refine add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) (B_nn _))
      (mul_le_mul ?_ (he i) (norm_nonneg _) (B_nn _))
    refine (norm_prod_B s hg).trans (B_mono ?_)
    unfold l
    rw [Nat.add_mul]
    omega

lemma exists_dyadic (p : ℕ) (z : ℂ) :
    ∃ w, Dyadic p w ∧ ‖z - w‖ ≤ (B p)⁻¹ := by
  let y := 2 ^ p * z
  let a : GaussianInt := ⟨round y.re, round y.im⟩
  let w := gi a / 2 ^ p
  have e : 2 ^ p * w = gi a := mul_div_cancel₀ _ (by simp)
  refine ⟨w, ⟨a, e⟩, ?_⟩
  rw [← one_div, le_div_iff₀' (B_pos p)]
  rw [show B p = ‖(2:ℂ) ^ p‖ by simp [B], ← norm_mul, mul_sub, e]
  refine (Complex.norm_le_abs_re_add_abs_im (y - gi a)).trans ?_
  rw [Complex.sub_re, Complex.sub_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  exact (add_le_add (abs_sub_round _) (abs_sub_round _)).trans (by norm_num)

section Round
variable [Fintype S] [Nonempty S]
  {r : Raw S} {L : Layout S X} {T : X → ℂ}

lemma Realizes.round_factors [Fintype r.X] [Finite X]
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    ∃ g : S → r.X × X → ℂ,
      (∀ s, (r.lay.prod L).At s (g s)) ∧
      (∀ s p, Dyadic (roundCost S * k) (g s p)) ∧
      (∀ s p, ‖g s p‖ ≤ B (roundCost S * k)) ∧
      ∀ x, Close .mod k (T x) (∑ i, r.val i * ∏ s, g s (i, x)) := by
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨f, hf, hfb, hfe⟩ := bounded_factors hp hb
  let q := roundCost S * k
  choose d hd de using exists_dyadic q
  let g s p := d (f s p)
  have gb (s p) : ‖g s p‖ ≤ B (k + 1) := by
    refine (norm_le_insert' (g s p) (f s p)).trans ?_
    rw [B_add, show B 1 = 2 from pow_one _, mul_two]
    rw [norm_sub_rev]
    exact add_le_add (hfb s p) ((de _).trans ((inv_le_one_of_one_le₀ (one_le_B _)).trans (one_le_B _)))
  have hq : q = 3 * k + (3 * k) * Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, mul_right_comm, ← add_mul]
    rfl
  refine ⟨g, fun s => (hf s).then_apply d, fun _ _ => hd _,
    fun s p => (gb s p).trans (B_mono (show k + 1 ≤ q by omega)), fun x => ?_⟩
  rw [he]
  refine Close.sum hr.card fun i => Close.of_norm ?_
  rw [← mul_sub, norm_mul, ← B_mul_inv k]
  refine mul_le_mul (hr.norm_le i) ?_ (norm_nonneg _) (B_nn _)
  rw [hfe]
  refine (perturb_prod Finset.univ
    (fun s => (hfb s _).trans (B_mono (Nat.le_succ k)))
    (fun s => gb s _) (inv_B_nn q) (fun _ => de _)).trans ?_
  rw [Finset.card_univ, hq, show k + k + k = 3 * k by omega, ← B_mul_inv (3 * k * Fintype.card S) (3 * k)]
  exact mul_le_mul_of_nonneg_right (B_mono (Nat.mul_le_mul_right _ (by omega))) (inv_B_nn _)

lemma Realizes.round_kernel [Fintype r.X] [Finite X] (m : Mode)
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    let d := roundCost S * k * Fintype.card S
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B d) ∧ (∀ p, m = .mod → Dyadic d (F p)) ∧
      ∀ x, Close m k (T x) (∑ i, r.val i * F (i, x)) := by
  cases m with
  | strict =>
    obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
    refine ⟨F, hp, fun p => (hb p).trans (B_mono ?_), by simp, he⟩
    exact le_trans (Nat.le_mul_of_pos_left k (by unfold roundCost; omega))
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  | mod =>
    obtain ⟨g, hg, hd, hb, he⟩ := h.round_factors hk hr
    refine ⟨_, Layout.pure_prod (fun s _ => (hg s).pure), ?_, ?_, he⟩
    · intro p
      simpa using norm_prod_B Finset.univ (fun s => hb s p)
    · intro p _
      choose a ha using fun s => hd s p
      exact ⟨∏ s, a s, by
        rw [map_prod]
        simp_rw [← ha, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        rw [pow_mul]⟩

end Round

/-! ### Simulations -/

/-- One piece is available from a supply. -/
def Avail (A : Set (Obj S)) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ r : Raw S, r.obj ∈ A ∧ Realizes r L k T

/-- Simulate `T` from resources `A`, in mode `m` at precision `p`, with entropy budget `h`
and kernel bound parameter `k`. -/
def Sim (m : Mode) (A : Set (Obj S)) (p h k : ℕ) (L : Layout S X) (T : X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (G : I → X → ℂ), Nat.card I ≤ 2 ^ h ∧
    (∀ i, Avail A L k (G i)) ∧ ∀ x, Close m p (T x) (∑ i, G i x)

variable {A D : Set (Obj S)} {L : Layout S X} {M : Layout S Y}
variable {T U : X → ℂ} {r s t : Raw S} {h e : ℕ}

lemma Avail.sim (ha : Avail A L k T) : Sim m A p h k L T :=
  ⟨Unit, inferInstance, fun _ => T, by rw [Nat.card_unique]; exact Nat.one_le_pow _ _ (by decide),
    fun _ => ha, fun x => by rw [Fintype.sum_unique]; exact Close.refl _⟩

lemma Realizes.sim (hr : r.obj ∈ A) (hg : Realizes r L k T) : Sim m A p h k L T :=
  Avail.sim ⟨_, hr, hg⟩

namespace Sim

lemma congr (hs : Sim m A p h k L T) (he : ∀ x, T x = U x) :
    Sim m A p h k L U :=
  funext he ▸ hs

lemma mono (hs : Sim m A p h k L T) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Sim m A q e l L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc.trans (Nat.pow_le_pow_right (by decide) hh), fun i => ?_,
    fun x => (he x).mono hp⟩
  obtain ⟨r, hr, h⟩ := hg i
  exact ⟨r, hr, h.mono hk⟩

lemma of_strict (hs : Sim .strict A q h k L T) : Sim m A p h k L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  exact ⟨I, inst, G, hc, hg, fun x => by
    rw [show T x = _ from he x]; exact Close.refl _⟩

lemma of_close (hs : Sim m A (p + 1) h k L T) (hu : ∀ x, Close m (p + 1) (U x) (T x)) :
    Sim m A p h k L U :=
  let ⟨I, inst, G, hc, hg, he⟩ := hs
  ⟨I, inst, G, hc, hg, fun x => (hu x).trans (he x)⟩

lemma pull (hs : Sim m A p h k L T) {f : Y → X} (hf : M.Local L f) :
    Sim m A p h k M (fun y => T (f y)) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => G i (f y), hc, fun i => ?_, fun _ => he _⟩
  obtain ⟨r, hr, g⟩ := hg i
  exact ⟨r, hr, g.pull hf⟩

lemma iso (hs : Sim m A p h k r.lay r.val) (eq : r.obj = t.obj) :
    Sim m A p h k t.lay t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp eq.symm
  (hs.pull hf).congr (fun _ => (hv _).symm)

/-- A site mapping chosen independently on each supplying object. -/
lemma relocate (hs : Sim m A p h k L T) {L' : Layout S' X} {A' : Set (Obj S')}
    (hf : ∀ x ∈ A, ∃ f : S → S', L.map f = L' ∧ Obj.map f x ∈ A') :
    Sim m A' p h k L' T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc, fun i => ?_, he⟩
  obtain ⟨r, hr, g⟩ := hg i
  obtain ⟨f, rfl, h⟩ := hf _ hr
  exact ⟨r.map f, h, g.map f⟩

lemma prod (hs : Sim m A p h k L T) (r : Raw S) (hr : r.obj.Allowed m)
    (hD : ∀ x ∈ A, x * r.obj ∈ D) :
    Sim m D p h k (L.prod r.lay) (tmul T r.val) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i => tmul (G i) r.val, hc, fun i => ?_, ?_⟩
  · obtain ⟨s, hs, g⟩ := hg i
    exact ⟨s.prod r, hD _ hs, g.prod (Realizes.refl r 0)⟩
  · intro x
    simp only [tmul_apply, ← Finset.sum_mul]
    exact (he x.1).mul_bit (fun hm => Obj.allowed_obj.mp hr hm _)

lemma sum [Fintype I] {G : I → X → ℂ} (hc : Nat.card I ≤ 2 ^ e)
    (hs : ∀ i, Sim m A (p + e) h k L (G i)) :
    Sim m A p (e + h) k L (fun x => ∑ i, G i x) := by
  unfold Sim at hs
  choose J inst G' hcard hg he using hs
  refine ⟨Sigma J, inferInstance, fun ij => G' ij.1 ij.2, ?_, fun ij => hg _ _, ?_⟩
  · simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_sigma, pow_add]
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hcard i)).trans (by
      rw [Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc)
  · intro x
    rw [Fintype.sum_sigma]
    exact Close.sum hc fun i => he i x

lemma post [Fintype X] (hs : Sim m A (p + d + l) h k L T)
    (hc : Nat.card X ≤ 2 ^ d) {F : X × Y → ℂ} (hp : (L.prod M).Pure F)
    (hb : ∀ p, ‖F p‖ ≤ B l) (hd : ∀ p, m = .mod → Dyadic l (F p)) :
    Sim m A p h (d + (k + l)) M (fun y => ∑ x, T x * F (x, y)) := by
  obtain ⟨I, inst, G, hcard, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => ∑ x, G i x * F (x, y), hcard, fun i => ?_, ?_⟩
  · obtain ⟨r, hr, g⟩ := hg i
    exact ⟨r, hr, g.post hp hb hc⟩
  · intro y
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Close.sum hc (fun x => (he x).mul (fun hm => ⟨hd _ hm, hb _⟩))

lemma realize [Fintype S] [Nonempty S] [Finite Y] (hq : p + 1 ≤ q)
    (hr : r.Bounded q)
    (hs : Sim m A (q + q + roundCost S * q * Fintype.card S) h k r.lay r.val)
    {G : Y → ℂ} (hg : Realizes r M q G) :
    Sim m A p h (q + (k + roundCost S * q * Fintype.card S)) M G := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, hd, he⟩ := hg.round_kernel m (by omega) hr
  exact ((hs.post hr.card hp hb hd).mono hq le_rfl le_rfl).of_close
    (fun y => (he y).mono hq)

lemma compose [Fintype S] [Nonempty S] [Finite X]
    (hs : Sim m A (p + 1) e q L T) (hq : p + 1 + e + 1 ≤ q)
    (hb : ∀ x ∈ A, x.Bounded q)
    (hi : ∀ r : Raw S, r.obj ∈ A → Sim m D (inner S * q) h k r.lay r.val) :
    Sim m D p (e + h) (inner S * q + k) L T := by
  have eq : inner S * q = q + q + roundCost S * q * Fintype.card S := by
    rw [inner, Nat.card_eq_fintype_card, add_mul, two_mul, mul_right_comm]
  rw [eq] at hi
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine (sum hc (fun i => ?_)).of_close he
  obtain ⟨r, hr, g⟩ := hg i
  exact ((hi r hr).realize hq (Obj.bounded_obj.mp (hb _ hr)) g).mono le_rfl le_rfl (by omega)

end Sim

/-! ### Comparisons of menus -/

open scoped Pointwise

/-- At one length (precision, entropy and kernel-bound bits are parameters). -/
def Play (m : Mode) (p h k : ℕ) (A D : Set (Obj S)) : Prop :=
  ∀ r : Raw S, r.obj ∈ A → Sim m D p h k r.lay r.val

namespace Play

lemma mk (hs : ∀ x ∈ A, ∃ r : Raw S, r.obj = x ∧ Sim m D p h k r.lay r.val) :
    Play m p h k A D :=
  fun _ hx =>
    let ⟨_, eq, hs⟩ := hs _ hx
    hs.iso eq

lemma singleton (hs : Sim m D p h k r.lay r.val) : Play m p h k {r.obj} D :=
  mk (by rintro _ rfl; exact ⟨_, rfl, hs⟩)

lemma of_subset (hs : A ⊆ D) : Play m p h k A D :=
  fun _ hx => Realizes.sim (hs hx) (Realizes.refl _ _)

lemma of_dvd (ha : ∀ x ∈ A, x.Bounded k) (hd : ∀ y ∈ D, y.Bounded l)
    (g : ∀ x ∈ A, ∃ y ∈ D, x ∣ y) :
    Play m p h (k + l) A D := by
  intro r hr
  obtain ⟨y, hy, d⟩ := g _ hr
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact Realizes.sim hy (.of_dvd (ha _ hr) (hd _ hy) d)

lemma mul (hs : Play m p h k A D)
    (C : Set (Obj S)) (hc : ∀ z ∈ C, z.Allowed m) :
    Play m p h k (A * C) (D * C) := by
  apply mk
  intro _ hw
  obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨t, rfl⟩ := z.exists_rep
  exact ⟨r.prod t, rfl,
    (hs r hx).prod t (hc _ hz) (fun _ hy => Set.mul_mem_mul hy hz)⟩

lemma map (hs : Play m p h k A D) (f : S → S') :
    Play m p h k (Obj.map f '' A) (Obj.map f '' D) := by
  apply mk
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r.map f, rfl, (hs r hx).relocate
    (fun _ hy => ⟨f, rfl, Set.mem_image_of_mem _ hy⟩)⟩

lemma retract (f : S → S') {C : Set (Obj S')} (hs : Play m p h k (Obj.map f '' A) C)
    (move : ∀ z ∈ C, ∃ g, g ∘ f = id ∧ Obj.map g z ∈ D) :
    Play m p h k A D := by
  intro r hr
  refine (hs (r.map f) (Set.mem_image_of_mem _ hr)).relocate ?_
  intro z hz
  obtain ⟨g, he, hm⟩ := move z hz
  exact ⟨g, by change (r.lay.map f).map g = _; rw [← Layout.map_comp, he, Layout.map_id], hm⟩

end Play

open Filter

/-- An asymptotic comparison at precision rate p (bits per length)
and entropy budget 1/d (we will quantify over positive d). -/
def Run (m : Mode) (p d : ℕ) (a b : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, Play m (p * n) (n / d) (k * n) (a n) (b n)

/-- Exponential bound. -/
def ExpBound (a : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (k * n)

variable {a b c : ℕ → Set (Obj S)}

namespace Run

lemma of_subset (hs : ∀ n, a n ⊆ b n) : Run m p d a b :=
  ⟨0, Eventually.of_forall fun n => Play.of_subset (hs n)⟩

lemma of_strict (hs : Run .strict q d a b) : Run m p d a b :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono (fun _ g _ hx => (g _ hx).of_strict)⟩

lemma union (hs : Run m p d a c) (ht : Run m p d b c) :
    Run m p d (fun n => a n ∪ b n) c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' r (hr | hr)
  · exact (g r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_left ..))
  · exact (g' r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_right ..))

lemma mul (hs : Run m p d a b) (c : ℕ → Set (Obj S)) (hc : ∀ n, ∀ z ∈ c n, Obj.Allowed z m) :
    Run m p d (fun n => a n * c n) (fun n => b n * c n) :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono fun n g => g.mul _ (hc n)⟩

lemma of_dvd (ha : ExpBound a) (hb : ExpBound b)
    (g : ∀ᶠ n in atTop, ∀ x ∈ a n, ∃ y ∈ b n, x ∣ y) :
    Run m p d a b := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl, g] with n hk hl hg
  rw [add_mul]
  exact Play.of_dvd hk hl hg

lemma compose [Fintype S] [Nonempty S] (hs : Run m (p + 1) (d * 2) a b)
    (hb : ExpBound b)
    (hi : ∀ q, Run m q (d * 2) b c) : Run m p d a c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := hb
  let q := k + l + (p + 3)
  obtain ⟨u, hu⟩ := hi (Sim.inner S * q)
  refine ⟨Sim.inner S * q + u, ?_⟩
  filter_upwards [hk, hl, hu, eventually_ge_atTop 1] with n g hl gu hn
  rw [add_mul, mul_assoc]
  rw [mul_assoc] at gu
  intro r hr
  have g' := (g r hr).mono (q := p * n + 1) (by rw [add_mul]; omega) le_rfl
    (Nat.mul_le_mul_right n (show k ≤ q by dsimp [q]; omega))
  have cost : n / (d * 2) + n / (d * 2) ≤ n / d := by rw [← Nat.div_div_eq_div_mul]; omega
  refine (g'.compose ?_ ?_ gu).mono le_rfl cost le_rfl
  · have := Nat.div_le_self n (d * 2)
    unfold q
    rw [add_mul, add_mul p]
    omega
  · exact fun _ hx => (hl _ hx).mono (Nat.mul_le_mul_right _ (by dsimp [q]; omega))

end Run

lemma ExpBound.sample (ha : ExpBound a) (hk : 0 < k) : ExpBound (fun n => a (n / k)) := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu] with n h
  exact fun _ hx => (h _ hx).mono (Nat.mul_le_mul_left u (Nat.div_le_self ..))

lemma ExpBound.union (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n ∪ b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' x (hx|hx)
  · exact (g x hx).mono (Nat.mul_le_mul_right _ (le_max_left ..))
  · exact (g' x hx).mono (Nat.mul_le_mul_right _ (le_max_right ..))

lemma ExpBound.mul (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n * b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl] with n g g'
  intro _ h
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp h
  rw [add_mul]
  exact (g x hx).mul (g' y hy)

lemma expBound_const (x : Obj S) : ExpBound (fun _ => {x}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  refine ⟨k, ?_⟩
  filter_upwards [eventually_gt_atTop 0]
  rintro n hn _ rfl
  exact hk.mono (Nat.le_mul_of_pos_right k hn)

lemma expBound_ray (x : Obj S) : ExpBound (fun n => {x ^ n}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  exact ⟨k, Eventually.of_forall (by rintro n _ rfl; exact hk.pow n)⟩

lemma ExpBound.map (ha : ExpBound a) (f : S → S') :
    ExpBound (fun n => Obj.map f '' a n) :=
  let ⟨k, hk⟩ := ha
  ⟨k, hk.mono (by rintro n g _ ⟨x, hx, rfl⟩; exact (g x hx).map f)⟩

lemma Run.power_res (hrs : r.lay.Res r.val s.lay s.val) :
    Run m p d (fun n => {s.obj ^ n}) (fun n => {r.obj ^ n}) := by
  obtain ⟨k, hk⟩ := Realizes.exists_of_res hrs
  refine ⟨k, Eventually.of_forall (fun n => ?_)⟩
  dsimp only
  rw [← Raw.power_obj, ← Raw.power_obj]
  exact Play.singleton ((hk.power n).sim (Set.mem_singleton _))

lemma ExpBound.from_star [Fintype S] (ha : ExpBound a) (s : S) (m : Mode) :
    ∃ k : ℕ, ∀ p d, Run m p d a (fun n => {(Raw.star s (Fin 2)).obj ^ (k * n)}) := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, fun p d => ⟨k, hk.mono (fun n g r hr => ?_)⟩⟩
  have hb := Obj.bounded_obj.mp (g _ hr)
  dsimp only
  rw [Raw.star_pow]
  refine Realizes.sim (Set.mem_singleton _) (.from_star s ?_ hb.norm_le)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact hb.card

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Tropical_Trajectory
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open scoped Pointwise
open Filter

@[ext]
structure Traj (S : Type) (m : Mode) where
  atN : ℕ → Set (Obj S)
  nonempty (n) : (atN n).Nonempty
  allowed (n) : ∀ x ∈ atN n, x.Allowed m
  bound : ExpBound atN

variable {S S' S'' : Type} {m : Mode}

namespace Traj

@[simp] lemma atN_inj {x y : Traj S m} : x.atN = y.atN ↔ x = y :=
  ⟨Traj.ext, congrArg _⟩

lemma extn {x y : Traj S m} (h : ∀ n, x.atN n = y.atN n) : x = y :=
  Traj.ext (funext h)

instance instPartialOrder : PartialOrder (Traj S m) := PartialOrder.lift atN (fun _ _ => Traj.ext)

instance instSemilatticeSup : SemilatticeSup (Traj S m) where
  sup x y := {
    atN n := x.atN n ∪ y.atN n
    nonempty n := (x.nonempty n).mono Set.subset_union_left
    allowed n z hz := hz.elim (x.allowed n z) (y.allowed n z)
    bound := x.bound.union y.bound
  }
  le_sup_left _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ := Set.subset_union_right
  sup_le _ _ _ h g n := Set.union_subset (h n) (g n)

def konst (x : Obj S) (hx : x.Allowed m) : Traj S m where
  atN _ := {x}
  nonempty _ := Set.singleton_nonempty _
  allowed := by rintro _ _ rfl; exact hx
  bound := expBound_const _

instance instOne : One (Traj S m) := ⟨konst 1 Obj.allowed_one⟩

instance instMul : Mul (Traj S m) where
  mul x y := {
    atN n := x.atN n * y.atN n
    nonempty n := (x.nonempty n).mul (y.nonempty n)
    allowed n := by
      rintro _ h
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp h
      exact (x.allowed n a ha).mul (y.allowed n b hb)
    bound := x.bound.mul y.bound
  }

instance instCommMonoid : CommMonoid (Traj S m) where
  one_mul x := extn fun n => one_mul (x.atN n)
  mul_one x := extn fun n => mul_one (x.atN n)
  mul_assoc x y z := extn fun n => mul_assoc (x.atN n) (y.atN n) (z.atN n)
  mul_comm x y := extn fun n => mul_comm (x.atN n) (y.atN n)

instance instSupDistrib : SupDistrib (Traj S m) where
  sup_mul _ _ _ := extn fun _ => Set.union_mul

def eval (n : ℕ) : Traj S m →* Set (Obj S) where
  toFun x := x.atN n
  map_mul' _ _ := rfl
  map_one' := rfl

@[simp] lemma one_atN (n : ℕ) : (1 : Traj S m).atN n = 1 := rfl

@[simp] lemma mul_atN (x y : Traj S m) (n) :
    (x * y).atN n = x.atN n * y.atN n := rfl

@[simp] lemma pow_atN (x : Traj S m) (k n : ℕ) :
    (x ^ k).atN n = x.atN n ^ k := map_pow (eval n) x k

@[simp] lemma sup_atN (x y : Traj S m) (n) :
    (x ⊔ y).atN n = x.atN n ∪ y.atN n := rfl

lemma le_iff {x y : Traj S m} : x ≤ y ↔ ∀ n, x.atN n ⊆ y.atN n := Iff.rfl

def map (f : S → S') : Traj S m →* Traj S' m where
  toFun x := {
    atN n := Obj.map f '' x.atN n
    nonempty n := (x.nonempty n).image _
    allowed := by
      rintro n _ ⟨a, ha, rfl⟩
      exact (x.allowed _ a ha).map _
    bound := x.bound.map _
  }
  map_one' := extn fun _ => show Obj.map f '' {1} = {1} by rw [Set.image_singleton, map_one]
  map_mul' _ _ := extn fun _ => Set.image_mul _

@[simp] lemma map_atN (f : S → S') (x : Traj S m) (n) :
    (map f x).atN n = Obj.map f '' x.atN n := rfl

lemma map_sup (f : S → S') (x y : Traj S m) : map f (x ⊔ y) = map f x ⊔ map f y :=
  extn fun _ => Set.image_union ..

lemma map_map (f : S → S') (g : S' → S'') (x : Traj S m) :
    map g (map f x) = map (g ∘ f) x := by
  refine extn (fun n => ?_)
  rw [map_atN, map_atN, map_atN, Set.image_image, funext (Obj.map_map f g)]

@[simp] lemma map_id (x : Traj S m) : map id x = x := by
  refine extn (fun n => ?_)
  rw [map_atN, show (Obj.map id : Obj S → Obj S) = id from funext Obj.map_id, Set.image_id]

def sample {k : ℕ} (hk : 0 < k) : Traj S m →* Traj S m where
  toFun x := {
    atN n := x.atN (n / k)
    nonempty _ := x.nonempty _
    allowed _ := x.allowed _
    bound := x.bound.sample hk
  }
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma sample_atN {k : ℕ} (hk : 0 < k) (x : Traj S m) (n) :
    (sample hk x).atN n = x.atN (n / k) := rfl

/-- Change mode of trajectory from modular to strict (more objects allowed). -/
def lift : Traj S .mod →* Traj S .strict where
  toFun x := {
    atN := x.atN
    nonempty := x.nonempty
    allowed := fun _ _ _ => Obj.allowed_strict _
    bound := x.bound
  }
  map_one' := rfl
  map_mul' _ _ := rfl

end Traj

/-- Transaction (simulation) preorder: arbitrarily high precision rate
and low entropy rate. -/
def Tx (x y : Traj S m) : Prop :=
  ∀ p d, 0 < d → Run m p d x.atN y.atN

variable {x y z : Traj S m}

lemma Tx.of_le (h : x ≤ y) : Tx x y := fun _ _ _ => Run.of_subset h

lemma Tx.of_dvd (h : ∀ᶠ n in atTop, ∀ a ∈ x.atN n, ∃ b ∈ y.atN n, a ∣ b) : Tx x y :=
  fun _ _ _ => Run.of_dvd x.bound y.bound h

lemma Tx.trans [Fintype S] [Nonempty S] (h : Tx x y) (g : Tx y z) : Tx x z :=
  fun p d hd =>
    have hpos : 0 < d * 2 := by omega
    (h (p + 1) _ hpos).compose y.bound (fun q => g q _ hpos)

lemma tx_compatible [Fintype S] [Nonempty S] : Compatible (Tx (S := S) (m := m)) where
  of_le := Tx.of_le
  trans := Tx.trans
  mul_right z h p d hd := (h p d hd).mul _ z.allowed
  sup_le h g p d hd := (h p d hd).union (g p d hd)
  one_le x := by
    refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
    obtain ⟨b, hb⟩ := x.nonempty n
    exact ⟨b, hb, by rw [Set.mem_one.mp ha]; exact one_dvd _⟩

lemma Tx.map (h : Tx x y) (f : S → S') : Tx (Traj.map f x) (Traj.map f y) :=
  fun p d hd =>
    let ⟨k, hk⟩ := h p d hd
    ⟨k, hk.mono (fun _ g => g.map f)⟩

/-! ### Individual objects and units -/

open Classical in
/-- Powers trajectory. Defaults to one for disallowed objects. -/
def ray (m : Mode) (a : Obj S) : Traj S m :=
  if ha : a.Allowed m then
    ⟨(fun n => {a ^ n}), (fun _ => Set.singleton_nonempty _),
      (by rintro n _ rfl; exact ha.pow n), expBound_ray _⟩
  else 1

variable {a b : Obj S}

lemma ray_atN (ha : a.Allowed m) (n) : (ray m a).atN n = {a ^ n} := by
  rw [ray, dite_eq_left ha]

lemma ray_one : ray m (1 : Obj S) = 1 :=
  Traj.extn fun n => by rw [ray_atN Obj.allowed_one, one_pow]; rfl

lemma ray_mul (ha : a.Allowed m) (hb : b.Allowed m) :
    ray m (a * b) = ray m a * ray m b :=
  Traj.extn fun n => by
    rw [ray_atN (ha.mul hb), Traj.mul_atN, ray_atN ha, ray_atN hb,
      Set.singleton_mul_singleton, mul_pow]

lemma ray_pow (ha : a.Allowed m) (k : ℕ) :
    ray m (a ^ k) = ray m a ^ k :=
  Traj.extn fun n => by
    rw [ray_atN (ha.pow k), Traj.pow_atN, ray_atN ha, Set.singleton_pow,
      ← pow_mul, ← pow_mul, mul_comm]

lemma ray_prod {I : Type} (s : Finset I) {f : I → Obj S} (hf : ∀ i, (f i).Allowed m) :
    ray m (∏ i ∈ s, f i) = ∏ i ∈ s, ray m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ray_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ray_mul (hf i) (Obj.allowed_prod _ hf), ih]

lemma map_ray (ha : a.Allowed m) (f : S → S') :
    Traj.map f (ray m a) = ray m (Obj.map f a) :=
  Traj.extn fun n => by
    rw [Traj.map_atN, ray_atN ha, ray_atN (ha.map f), Set.image_singleton, map_pow]

lemma lift_ray (ha : a.Allowed .mod) :
    Traj.lift (ray .mod a) = ray .strict a :=
  Traj.extn fun n => (ray_atN ha n).trans (ray_atN (Obj.allowed_strict a) n).symm

lemma Tx.ray_res {r s : Raw S} (hr : r.obj.Allowed m) (hs : s.obj.Allowed m)
    (h : r.lay.Res r.val s.lay s.val) :
    Tx (ray m s.obj) (ray m r.obj) := by
  intro p d _
  rw [funext (ray_atN hr), funext (ray_atN hs)]
  exact Run.power_res h

lemma star_unit [Fintype S] (s : S) :
    IsPowerUnit Tx (ray m (Raw.star s (Fin 2)).obj) := by
  intro x
  obtain ⟨k, hk⟩ := x.bound.from_star s m
  refine ⟨k, ?_⟩
  have ha : (Raw.star s (Fin 2)).obj.Allowed m := Raw.star_allowed _
  rw [← ray_pow ha]
  intro p d _
  rw [funext (ray_atN (ha.pow k))]
  simp_rw [← pow_mul]
  exact hk p d

section Finite
variable [Fintype S] [Nonempty S]

/-! ### Root-stable comparison -/

/-- The two directions of stability under sampling at n/k and taking kth power.
We need one direction for each side of the desired comparison. -/
structure Stable (x : Traj S m) : Prop where
  entry {k : ℕ} (hk : 0 < k) : Tx x (Traj.sample hk (x ^ k))
  exit {k : ℕ} (hk : 0 < k) : Tx (Traj.sample hk (x ^ k)) x

/-! ### Price extensions -/

lemma IsPrice.extend_strict {v : Traj S .mod → ℝ} (hv : IsPrice Tx v) :
    ∃ w, IsPrice Tx w ∧ ∀ x, w (Traj.lift x) = v x := by
  let s := Classical.arbitrary S
  refine tx_compatible.extend_image hv Traj.lift (fun _ _ => rfl)
    (fun _ _ h p d hd => (h p d hd).of_strict) (u := ray .mod (Raw.star s (Fin 2)).obj) ?_
  rw [lift_ray (Raw.star_allowed _)]
  exact star_unit s

end Finite

/-- Relocate sites; choice of where they go can depend on the object in the menu. -/
def Moves (f : S → S') (u : Traj S' m) (x : Traj S m) : Prop :=
  ∀ n a, a ∈ u.atN n → ∃ g, g ∘ f = id ∧ Obj.map g a ∈ x.atN n

variable {f : S → S'} {u w : Traj S' m}

lemma Moves.retract {g : S' → S} (hg : g ∘ f = id) (u : Traj S' m) :
    Moves f u (Traj.map g u) :=
  fun _ _ ha => ⟨g, hg, Set.mem_image_of_mem _ ha⟩

lemma Moves.sup (h : Moves f u x) (h' : Moves f w y) : Moves f (u ⊔ w) (x ⊔ y) := by
  rintro n a (ha|ha)
  · obtain ⟨g, e, hg⟩ := h _ _ ha; exact ⟨g, e, .inl hg⟩
  · obtain ⟨g, e, hg⟩ := h' _ _ ha; exact ⟨g, e, .inr hg⟩

lemma Moves.transfer (h : Moves f u y) (g : Tx (Traj.map f x) u) : Tx x y :=
  fun p d hd =>
    let ⟨k, hk⟩ := g p d hd
    ⟨k, hk.mono (fun n hn => Play.retract f hn (h n))⟩

lemma IsPrice.site_extend [Fintype S'] [Nonempty S']
    {v : Traj S m → ℝ} (hv : IsPrice Tx v)
    (f : S → S') (g h : S' → S) (hg : g ∘ f = id) (hh : h ∘ f = id)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ v', IsPrice Tx v' ∧ (∀ x, v' (Traj.map f x) = v x) ∧
      (∀ u, v' u ≤ (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) := by
  refine tx_compatible.extend_move (star_unit (Classical.arbitrary S')) hv (Traj.map f)
    (fun u => (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) ?_ ?_ (Moves f)
    (fun _ _ _ _ => Moves.sup) (fun _ _ _ h hm => hm.transfer h) ?_
  · intro u w
    rw [map_mul, map_mul, hv.mul, hv.mul, mul_add, mul_add, add_add_add_comm]
  · intro x
    rw [Traj.map_map, Traj.map_map, hg, hh, Traj.map_id, ← add_mul, sub_add_cancel, one_mul]
  · intro u
    have e (r : ℝ) : r ≤ (1-t) * r + t * r := by rw [← add_mul, sub_add_cancel, one_mul]
    rcases le_total (v (Traj.map g u)) (v (Traj.map h u)) with le | le
    · exact ⟨_, Moves.retract hg u,
        (e _).trans (add_le_add_right (mul_le_mul_of_nonneg_left le ht.1) _)⟩
    · exact ⟨_, Moves.retract hh u, (e _).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ht.2)) _)⟩

lemma IsPrice.comap {v : Traj S' m → ℝ} (hv : IsPrice Tx v) (f : S → S') :
    IsPrice Tx (fun x => v (Traj.map f x)) where
  mono h := hv.mono (h.map f)
  mul x y := by rw [map_mul, hv.mul]
  sup x y := by rw [Traj.map_sup, hv.sup]

/-! ### Baskets -/

structure Basket (S : Type) (m : Mode) (I : Type) where
  letter : I → Obj S
  allowed (i) : (letter i).Allowed m
  weight : I → ℝ
  pos (i) : 0 < weight i

namespace Basket

variable {I : Type} [Fintype I] (b : Basket S m I)

def cost (p : I → ℕ) : ℝ := ∑ i, (p i : ℝ) * b.weight i

def pack (p : I → ℕ) : Obj S := ∏ i, b.letter i ^ p i

lemma pack_zero : b.pack 0 = 1 := by simp [pack]
lemma cost_zero : b.cost 0 = 0 := by simp [cost]

lemma pack_add (p q) : b.pack (p + q) = b.pack p * b.pack q := by
  simp only [pack, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma cost_add (p q) : b.cost (p + q) = b.cost p + b.cost q := by
  simp only [cost, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

lemma pack_scale (p : I → ℕ) (k : ℕ) :
    b.pack (fun i => p i * k) = b.pack p ^ k := by
  simp only [pack, pow_mul, Finset.prod_pow]

lemma cost_scale (p : I → ℕ) (k : ℕ) :
    b.cost (fun i => p i * k) = b.cost p * k := by
  simp only [cost, Nat.cast_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..

lemma pack_allowed (p) : (b.pack p).Allowed m :=
  Obj.allowed_prod _ fun i => (b.allowed i).pow _

lemma cost_mono : Monotone b.cost :=
  fun _ _ h => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (b.pos i).le

lemma le_cost (p : I → ℕ) (i) : p i * b.weight i ≤ b.cost p :=
  Finset.single_le_sum (f := fun i => (p i : ℝ) * b.weight i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (b.pos i).le) (Finset.mem_univ i)

lemma pack_dvd {p q} (h : p ≤ q) : b.pack p ∣ b.pack q :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h i)

def menu (c : ℝ) : Set (Obj S) :=
  {x | ∃ p, b.cost p ≤ c ∧ b.pack p = x}

/-- One kind of letter. -/
lemma pow_mem (i) (k : ℕ) {c : ℝ} (h : k * b.weight i ≤ c) :
    b.letter i ^ k ∈ b.menu c := by
  classical
  refine ⟨fun j => if j = i then k else 0, ?_, ?_⟩
  · simpa [cost, apply_ite] using h
  · simp [pack, apply_ite]

lemma one_mem {c : ℝ} (hc : 0 ≤ c) : 1 ∈ b.menu c :=
  ⟨0, by simpa [b.cost_zero], b.pack_zero⟩

lemma menu_mono {c d} (h : c ≤ d) : b.menu c ⊆ b.menu d := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.trans h, rfl⟩

lemma mul_mem {c d x y} (hx : x ∈ b.menu c) (hy : y ∈ b.menu d) :
    x * y ∈ b.menu (c + d) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨p + q, by rw [b.cost_add]; exact add_le_add hp hq, b.pack_add ..⟩

lemma menu_pow (c : ℝ) (k : ℕ) : b.menu c ^ k ⊆ b.menu (k * c) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Set.singleton_subset_iff.mpr (b.one_mem le_rfl)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    intro _ h
    obtain ⟨_, hx, _, hy, rfl⟩ := Set.mem_mul.mp h
    exact b.mul_mem (ih hx) hy

lemma word_mem {J : Type} (s : Finset J) (f : J → I) :
    (∏ j ∈ s, b.letter (f j)) ∈ b.menu (∑ j ∈ s, b.weight (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact b.one_mem le_rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    refine b.mul_mem ?_ ih
    rw [← pow_one (b.letter (f j))]
    exact b.pow_mem _ _ (by simp)

/-- Each multiplicity is linear in the budget. -/
lemma counts_bounded : ∃ C : I → ℕ, ∀ (n : ℕ) (p : I → ℕ), b.cost p ≤ n →
    ∀ i, p i ≤ C i * n := by
  choose C hC using fun i => exists_nat_gt (b.weight i)⁻¹
  refine ⟨C, ?_⟩
  intro n p hp i
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC i).le (Nat.cast_nonneg n))
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (b.pos i)]
  exact (b.le_cost p i).trans hp

lemma finite_cost (c : ℝ) : Set.Finite {p | b.cost p ≤ c} := by
  obtain ⟨C, hC⟩ := b.counts_bounded
  obtain ⟨n, hn⟩ := exists_nat_gt c
  exact (Set.Finite.pi' (fun i => Set.finite_Iic (C i * n))).subset
    (fun p hp => hC n p ((show b.cost p ≤ c from hp).trans hn.le))

def traj : Traj S m where
  atN n := b.menu n
  nonempty n := ⟨_, b.one_mem (Nat.cast_nonneg n)⟩
  allowed := by rintro _ _ ⟨p, _, rfl⟩; exact b.pack_allowed p
  bound := by
    obtain ⟨C, hC⟩ := b.counts_bounded
    choose k hk using fun i => (b.letter i).exists_bounded
    refine ⟨∑ i, k i * C i, Eventually.of_forall ?_⟩
    rintro n _ ⟨p, hp, rfl⟩
    rw [Finset.sum_mul]
    exact Obj.bounded_prod _ fun i => ((hk i).pow _).mono (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (hC n p hp i))

lemma traj_atN (n) : b.traj.atN n = b.menu n := rfl

def asStrict (b : Basket S .mod I) : Basket S .strict I where
  letter := b.letter
  allowed _ := Obj.allowed_strict _
  weight := b.weight
  pos := b.pos

/-! #### Stability -/

variable [Fintype S] [Nonempty S]

/-! #### Basket prices -/

variable {v : Traj S m → ℝ}

omit [Fintype S] [Nonempty S] in
lemma price_pack_le (hv : IsPrice Tx v) {L : ℝ}
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) (p : I → ℕ) :
    v (ray m (b.pack p)) ≤ b.cost p * L := by
  rw [pack, ray_prod _ (fun i => (b.allowed i).pow (p i)), hv.prod, cost, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [ray_pow (b.allowed i), hv.pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

omit [Fintype S] [Nonempty S] in
lemma rounded_pack (n : ℕ) (hn : 0 < n) (c : ℝ)
    {x} (hx : x ∈ b.menu (c * n)) :
    ∃ q, b.cost q ≤ c + b.cost 1 ∧ x ∣ b.pack q ^ n := by
  obtain ⟨p, hp, rfl⟩ := hx
  let u i := p i / n
  refine ⟨u + 1, ?_, ?_⟩
  · rw [cost_add]
    refine add_le_add_left ?_ _
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), ← b.cost_scale]
    exact (b.cost_mono (fun i => Nat.div_mul_le_self (p i) n)).trans hp
  · rw [← b.pack_scale]
    refine b.pack_dvd (fun i => ?_)
    change p i ≤ (p i / n + 1) * n
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add hn).le

omit [Fintype S] [Nonempty S] in
/-- Basket price is at most a nonnegative bound on the price-to-weight ratio of
each letter.

We compare basket powers with a *finite* join of rays: at length n we round up to
multiplicities that are multiples of n; with k copies of the basket to start with,
the relative cost overhead can be made arbitrarily small. -/
lemma price_le (hv : IsPrice Tx v) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) :
    v b.traj ≤ L := by
  refine le_of_amortized (b.cost 1 * L) (fun k _ => ?_)
  let s := (b.finite_cost (k + b.cost 1)).toFinset
  have hs {q} : q ∈ s ↔ b.cost q ≤ k + b.cost 1 := Set.Finite.mem_toFinset _
  have hne : s.Nonempty :=
    ⟨1, hs.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  let R q := ray m (b.pack q)
  have g : Tx (b.traj ^ k) (s.sup' hne R) := by
    apply Tx.of_dvd
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Traj.pow_atN, traj_atN]
    intro x hx
    obtain ⟨q, hq, hd⟩ := b.rounded_pack n hn _ (b.menu_pow _ k hx)
    refine ⟨_, Traj.le_iff.mp (Finset.le_sup' R (hs.mpr hq)) n ?_, hd⟩
    change _ ∈ (ray m (b.pack q)).atN n
    rw [ray_atN (b.pack_allowed q)]
    exact Set.mem_singleton _
  rw [← hv.pow, ← add_mul]
  refine (hv.mono g).trans ?_
  rw [Finset.apply_sup'_eq_sup'_comp hne v hv.sup]
  exact Finset.sup'_le _ _ fun q hq =>
    (b.price_pack_le hv h q).trans (mul_le_mul_of_nonneg_right (hs.mp hq) hL)

end Basket

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_WireGeometry_LogPrice
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry interface: deriving the laws from prices -/

section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

/-- Log prices at finitely many sites. Values on zero tensors don't matter. -/
structure LogPrice (S : Type) where
  val : ∀ {X : Type} [Finite X], Layout S X → (X → ℂ) → ℝ
  d : Distance S
  penalty : ℝ
  penalty_nonneg : 0 ≤ penalty
  restriction : ∀ {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S X} {T : X → ℂ} {M : Layout S Y} {U : Y → ℂ},
    U ≠ 0 → L.Res T M U → val M U ≤ val L T
  prod : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T : X → ℂ} {U : Y → ℂ},
    T ≠ 0 → U ≠ 0 → val (L.prod M) (tmul T U) = val L T + val M U
  pow : ∀ {X : Type} [Finite X] (L : Layout S X) {T : X → ℂ},
    T ≠ 0 → ∀ n, val (L.pow n) (tpow T n) = n * val L T
  wire : ∀ (s t : S) (X : Type) [Finite X] [Nonempty X],
    val (Layout.wire s t X) (wire X ℂ) = d s t * bits X
  add : ∀ {X : Type} [Finite X] (L : Layout S X) {T U : X → ℂ},
    T ≠ 0 → U ≠ 0 → T + U ≠ 0 → val L (T + U) ≤ max (val L T) (val L U) + penalty

class PriceGeometry : Prop where
  laws {S : Type} [Finite S] [Nonempty S] (P : LogPrice S) : WireLaws P.d

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire laws for tropical tensor prices

* A price evaluates on wires of given endpoints proportionally to log dimension.
* Prices in strict mode induce `LogPrice`. We prove an ordinary sum inequality
  charging for sharing the index along a star of wires. This uses word types
  (subexponential count) and baskets.
* In either mode there results a family of wire metrics for the metric geometry
  interface. For Kirszbraun we give the additional constraint of extending
  any fixed price.

We rely on `WireGeometry` results as explicit assembly hypotheses as needed.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter

variable {S S' X Y I : Type} {m : Mode}

/-! ### Wire prices -/

/-- The price of a binary wire. -/
def distOf (v : Traj S m → ℝ) : Distance S := fun a b =>
  v (ray m (Raw.edge a b (Fin 2)).obj)

variable {v : Traj S m → ℝ}

lemma distOf_pull (f : S' → S) :
    distOf (fun x => v (Traj.map f x)) = (distOf v : Distance S).pull f := by
  funext a b
  dsimp only [distOf, Distance.pull]
  rw [map_ray (Raw.edge_allowed a b), ← Raw.map_obj, Raw.map_edge]

lemma bits_fin_two : bits (Fin 2) = 1 := by norm_num [bits_eq]

lemma bits_le_bits [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    bits X ≤ bits Y ↔ Fintype.card X ≤ Fintype.card Y := by
  rw [bits_le_iff, rpow_bits, Nat.cast_le]

lemma Tx.edge_mono [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (h : bits X ≤ bits Y) :
    Tx (ray m (Raw.edge a b X).obj) (ray m (Raw.edge a b Y).obj) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (bits_le_bits.mp h)
  apply Tx.ray_res (Raw.edge_allowed _ _) (Raw.edge_allowed _ _)
  have hf : (Layout.wire a b X).Local (.wire a b Y) (fun p => (e p.1, e p.2)) :=
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩
  have eq : (fun p => wire Y ℂ (e p.1, e p.2)) = wire X ℂ :=
    funext fun _ => if_congr e.injective.eq_iff rfl rfl
  change (Layout.wire a b Y).Res (wire Y ℂ) (.wire a b X) (wire X ℂ)
  exact eq ▸ Layout.res_pull (wire Y ℂ) hf

lemma IsPrice.edge_compare (hv : IsPrice Tx v)
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (n k : ℕ) (h : n * bits X ≤ k * bits Y) :
    n * v (ray m (Raw.edge a b X).obj) ≤ k * v (ray m (Raw.edge a b Y).obj) := by
  simp only [← hv.pow, ← ray_pow (Raw.edge_allowed a b), Raw.edge_pow]
  exact hv.mono (.edge_mono _ _ (by simpa only [bits_fun, Nat.card_fin]))

variable [Fintype S] [Nonempty S]

lemma IsPrice.edge (hv : IsPrice Tx v) (a b : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.edge a b X).obj) = distOf v a b * bits X := by
  unfold distOf
  rw [mul_comm]
  apply le_antisymm <;> apply le_of_amortized (v (ray m (Raw.edge a b (Fin 2)).obj)) <;>
    intro n hn
  · refine (hv.edge_compare a b n ⌈n * bits X⌉₊ (Y := Fin 2) ?_).trans ?_
    · rw [bits_fin_two, mul_one]
      exact Nat.le_ceil _
    rw [← mul_assoc, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))).le
      (hv.nonneg tx_compatible _)
  · rw [← mul_assoc]
    refine le_trans ?_ (add_le_add_left (hv.edge_compare a b ⌊n * bits X⌋₊ n
      (X := Fin 2) (by
        rw [bits_fin_two, mul_one]
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)))) _)
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (hv.nonneg tx_compatible _)

lemma IsPrice.star_price (hv : IsPrice Tx v) (a : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.star a X).obj) = (∑ b, distOf v a b) * bits X := by
  rw [Raw.star_obj, ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge, Finset.sum_mul]

/-! ### Ordinary sums -/

omit [Nonempty S] in
/-- Sum labels differing by permutations or more generally layout isomorphisms.
The representative index i need not satisfy P; P may even be empty. -/
lemma Realizes.sum_mux (a : S)
    [Finite X] (L : Layout S X) [Fintype I] [Nonempty I]
    (U : I → X → ℂ) (hU : ∀ i, U i ≠ 0)
    (P : I → Prop) [DecidablePred P] (i : I)
    (h : ∀ j, P j →
     (Raw.of L _ (hU i)).obj = (Raw.of L _ (hU j)).obj) :
    Realizes ((Raw.of L _ (hU i)).prod (Raw.star a I)) L 0
      (fun x => ∑ j, if P j then U j x else 0) := by
  classical
  let := Fintype.ofFinite X
  have hex (j) : ∃ e : X ≃ X, L.Local L e ∧ (P j → ∀ x, U i x = U j (e x)) := by
    by_cases hj : P j
    · obtain ⟨e, hl, he⟩ := Raw.obj_eq.mp (h _ hj)
      exact ⟨e, hl, fun _ => he⟩
    exact ⟨Equiv.refl _, L.local_id, fun g => (hj g).elim⟩
  choose e hl he using hex
  refine (mux a _ hl (fun j => if P j then 1 else 0) (by intro; split <;> simp)).congr ?_
  intro x
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : P j
  · rw [Finset.sum_eq_single ((e j).symm x)]
    · simpa only [Equiv.apply_symm_apply, hj, ite_true, if_true, mul_one, eq_self_iff_true] using
        he j hj ((e j).symm x)
    · intro b _ hb
      apply ite_eq_right
      intro hb'
      exact hb ((e j).injective (hb'.trans ((e j).apply_symm_apply x).symm))
    · simp
  · simp [hj]

def summands [Finite X] (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0) :
    Basket S .strict I where
  letter i := (Raw.of L _ (hT i)).obj
  allowed _ := Obj.allowed_strict _
  weight _ := 1
  pos _ := one_pos

omit [Nonempty S] in
lemma Tx.ordinary_sum [Finite X] [Fintype I] [Nonempty I]
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) (a : S) :
    Tx (ray .strict (Raw.of L _ hs).obj)
      ((summands L T hT).traj * ray .strict (Raw.star a I).obj) := by
  classical
  intro p d hd
  refine ⟨0, ?_⟩
  have hpos : 0 < (2 * (d:ℝ))⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop (2 * d), eventually_bits_types I hpos] with n hn hbits
  rw [zero_mul, ray_atN (Obj.allowed_strict _), ← Raw.power_obj]
  apply Play.singleton
  let r i := Raw.of L _ (hT i)
  let R (f : Fin n → I) := Raw.pi (fun j => r (f j))
  let U (f : Fin n → I) : (Fin n → X) → ℂ := (R f).val
  refine ⟨I → Fin (n + 1), inferInstance,
    (fun c x => ∑ f, if wordType f = c then U f x else 0),
    card_small_of_rate d n hd hn _ ((bits_le_iff _ _).mp hbits), fun c => ?_, ?_⟩

  · let f := Classical.epsilon (fun f => wordType f = c)
    refine ⟨(R f).prod (Raw.star a (Fin n → I)), ?_, Realizes.sum_mux a (L.pow n) U
      (fun g => (R g).ne_zero) (fun g => wordType g = c) f ?_⟩
    · rw [Raw.prod_obj, Traj.mul_atN, ray_atN (Obj.allowed_strict _), Raw.star_pow]
      refine Set.mul_mem_mul ?_ (Set.mem_singleton _)
      unfold R
      rw [Raw.pi_obj]
      apply (summands L T hT).menu_mono _ ((summands L T hT).word_mem Finset.univ f)
      simp [summands]
    · intro g hg
      have hf : wordType f = c := Classical.epsilon_spec (p := fun f => wordType f = c) ⟨g, hg⟩
      obtain ⟨e, he⟩ := perm_of_wordType_eq (hf.trans hg.symm)
      change (R f).obj = (R g).obj
      simp only [R, Raw.pi_obj]
      exact Fintype.prod_equiv e _ _ (fun j => by rw [he])
  · intro x
    change ∏ j, (∑ i, T i) (x j) = _
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq]
    exact Fintype.prod_sum _

def charge (v : Traj S m → ℝ) : ℝ :=
  ∑ b, distOf v (Classical.arbitrary S) b

lemma IsPrice.charge_nonneg (hv : IsPrice Tx v) : 0 ≤ charge v :=
  Finset.sum_nonneg (fun _ _ => hv.nonneg tx_compatible _)

section Strict

variable {w : Traj S .strict → ℝ}

open Classical in
def valOf (w : Traj S .strict → ℝ) [Finite X] (L : Layout S X) (T : X → ℂ) : ℝ :=
  if h : T ≠ 0 then w (ray .strict (Raw.of L T h).obj) else 0

omit [Fintype S] [Nonempty S] in
lemma valOf_ne [Finite X] (L : Layout S X) {T : X → ℂ} (h : T ≠ 0) :
    valOf w L T = w (ray .strict (Raw.of L T h).obj) :=
  dite_eq_left h

omit [Fintype S] [Nonempty S] in
lemma valOf_raw (r : Raw S) :
    valOf w r.lay r.val = w (ray .strict r.obj) :=
  valOf_ne _ r.ne_zero

lemma IsPrice.sum_nonzero [Finite X] [Fintype I] [Nonempty I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) {p : ℝ}
    (h : ∀ i, valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * bits I := by
  simp only [valOf_ne _ (hT _)] at h
  rw [valOf_ne _ hs]
  refine (hw.mono (.ordinary_sum L T hT hs (Classical.arbitrary _))).trans ?_
  rw [hw.mul, hw.star_price]

  refine add_le_add ((summands L T hT).price_le hw ?_ ?_) le_rfl
  · exact (hw.nonneg tx_compatible _).trans (h (Classical.arbitrary I))
  · intro i
    change _ ≤ 1 * p
    rw [one_mul]
    exact h i

lemma IsPrice.sum_val [Finite X] [Fintype I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hs : ∑ i, T i ≠ 0) {p e : ℝ}
    (hc : (Fintype.card I : ℝ) ≤ (2:ℝ) ^ e)
    (h : ∀ i, T i ≠ 0 → valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * e := by
  classical
  let J := {i // T i ≠ 0}
  have eq : ∑ i : J, T i = ∑ i, T i :=
    Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => not_not.mp (fun g => hi ⟨⟨i, g⟩, rfl⟩)) (fun _ => rfl)
  rw [← eq] at hs ⊢
  have : Nonempty J := not_isEmpty_iff.mp (fun _ => hs (Fintype.sum_empty _))
  refine (hw.sum_nonzero L _ (fun i => i.property) hs
    (fun i => h i i.property)).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr ?_) hw.charge_nonneg
  exact (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hc

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_res [Finite X] [Finite Y]
    {L : Layout S X} {T} {M : Layout S Y} {U}
    (hw : IsPrice Tx w) (hU : U ≠ 0) (h : L.Res T M U) :
    valOf w M U ≤ valOf w L T := by
  have hT : T ≠ 0 := by
    rintro rfl
    obtain ⟨F, _, he⟩ := h
    exact hU (funext (fun y => by simp [he]))
  rw [valOf_ne _ hU, valOf_ne _ hT]
  exact hw.mono (.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _) h)

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_pow [Finite X] (hw : IsPrice Tx w)
    (L : Layout S X) {T : X → ℂ} (hT : T ≠ 0) (n : ℕ) :
    valOf w (L.pow n) (tpow T n) = n * valOf w L T :=
  (valOf_raw ((Raw.of L T hT).power n)).trans (by
    rw [Raw.power_obj, ray_pow (Obj.allowed_strict _), hw.pow, valOf_ne _ hT])

def logPrice (hw : IsPrice Tx w) : LogPrice S where
  val := valOf w
  d := distOf w
  penalty := charge w
  penalty_nonneg := hw.charge_nonneg
  restriction := hw.val_res
  prod L M _ _ hT hU :=
    (valOf_raw ((Raw.of L _ hT).prod (Raw.of M _ hU))).trans (by
      rw [Raw.prod_obj, ray_mul (Obj.allowed_strict _) (Obj.allowed_strict _), hw.mul,
        valOf_ne _ hT, valOf_ne _ hU])
  pow := hw.val_pow
  wire a b X _ _ := (valOf_raw (Raw.edge a b X)).trans (hw.edge a b X)
  add L T U hT hU h := by
    let V (i : Bool) := if i then T else U
    have hv : ∀ i, V i ≠ 0 := by
      rintro (_|_)
      · exact hU
      · exact hT
    have he : ∑ i, V i = T + U := by simp [V]
    rw [← he] at h ⊢
    rw [← mul_one (charge _), ← bits_bool]
    apply hw.sum_nonzero L V hv h
    rintro (_|_)
    · exact le_max_right _ _
    · exact le_max_left _ _

end Strict

/-! ### The family for metric geometry -/

lemma IsPrice.wireLaws [PriceGeometry] (hv : IsPrice Tx v) : WireLaws (distOf v) := by
  cases m with
  | strict => exact PriceGeometry.laws (logPrice hv)
  | mod =>
    obtain ⟨w, hw, he⟩ := hv.extend_strict
    have eq : distOf v = distOf w := by
      funext a b
      dsimp only [distOf]
      rw [← he, lift_ray (Raw.edge_allowed a b)]
    rw [eq]
    exact PriceGeometry.laws (logPrice hw)

lemma closed_distOf (P : (Traj S m → ℝ) → Prop) (hP : IsClosed {v|P v}) :
    IsClosed {d | ∃ v, IsPrice Tx v ∧ P v ∧ distOf v = d} := by
  refine isClosed_of_closure_subset fun d hd => ?_
  let a := Classical.arbitrary S
  let g (d : Distance S) := ∑ b, d a b
  let R := g d + 1
  have ho : IsOpen {d' | g d' < R} :=
    isOpen_lt (continuous_finsetSum _ fun b _ => (continuous_apply b).comp
      (continuous_apply a)) continuous_const
  let K := {v | IsPrice Tx v ∧ v (ray m (Raw.star a (Fin 2)).obj) ≤ R} ∩ {v | P v}
  have hk : IsCompact K := (tx_compatible.isCompact_price (star_unit a) R).inter_right hP
  have hc : IsClosed (distOf '' K) := (hk.image (continuous_pi fun _ =>
    continuous_pi fun _ => continuous_apply _)).isClosed
  have hi : d ∈ distOf '' K := by
    refine closure_minimal ?_ hc (ho.inter_closure ⟨lt_add_one (g d), hd⟩)
    rintro _ ⟨h, v, hv, hp, rfl⟩
    refine ⟨v, ⟨⟨hv, ?_⟩, hp⟩, rfl⟩
    rw [hv.star_price, bits_fin_two, mul_one]
    exact le_of_lt h
  obtain ⟨v, ⟨⟨hv, _⟩, hp⟩, eq⟩ := hi
  exact ⟨v, hv, hp, eq⟩

section Geometry
variable [PriceGeometry]

lemma IsPrice.insert (hv : IsPrice Tx v) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map some x) = v x) ∧
      (distOf w).pull some = distOf v ∧ Between (distOf w) (some a) (some b) none t := by
  obtain ⟨w, hw, he, h⟩ := hv.site_extend some (fun x => x.getD a) (fun x => x.getD b)
    rfl rfl ht
  have eq : (distOf w).pull some = distOf v := by rw [← distOf_pull, funext he]
  refine ⟨w, hw, he, eq, ?_⟩
  have hd (x y) : distOf w x y ≤
      (1-t) * distOf v (x.getD a) (y.getD a) + t * distOf v (x.getD b) (y.getD b) := by
    apply (h _).trans
    rw [map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge,
      map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge]
    exact le_rfl
  have l := hd (some a) none
  have r := hd none (some b)
  simp only [Option.getD_some, Option.getD_none, hv.wireLaws.self, mul_zero,
    add_zero, zero_add] at l r
  have he' : distOf v a b = distOf w (some a) (some b) := congrFun (congrFun eq.symm a) b
  rw [he'] at l r
  have tri := hw.wireLaws.triangle (some a) none (some b)
  constructor <;> linarith only [l, r, tri]

def wireFamily (m : Mode) : Family where
  good {S} _ _ d := ∃ v : Traj S m → ℝ, IsPrice Tx v ∧ distOf v = d
  closed S _ _ := by
    simpa only [true_and] using closed_distOf
      (fun _ : Traj S m → ℝ => True) isClosed_univ
  pull := by
    rintro _ _ _ _ _ _ _ ⟨v, hv, rfl⟩ f
    exact ⟨_, hv.comap f, distOf_pull f⟩
  smul := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ _ hs
    exact ⟨_, hv.scale hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ a b _ ht
    obtain ⟨w, hw, _, he, hb⟩ := hv.insert a b ht
    exact ⟨_, ⟨w, hw, rfl⟩, he, hb⟩
  laws := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩
    exact hv.wireLaws

def pin (v : Traj S m → ℝ) : Constraint (wireFamily m) S where
  holds f d := ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧ distOf w = d
  closed f := closed_distOf (fun w => ∀ x, w (Traj.map f x) = v x) (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_eq (continuous_apply _) continuous_const))
  good := by
    rintro _ _ _ _ _ ⟨w, hw, _, rfl⟩
    exact ⟨w, hw, rfl⟩
  pull := by
    rintro _ _ _ _ _ _ _ f _ ⟨w, hw, he, rfl⟩
    exact ⟨_, hw.comap f, (fun x => by rw [Traj.map_map, he]), distOf_pull f⟩
  insert := by
    rintro _ _ _ _ _ ⟨w, hw, he, rfl⟩ a b _ ht
    obtain ⟨w', hw', he', hr, hb⟩ := hw.insert a b ht
    exact ⟨_, ⟨w', hw', (fun x => by rw [← Traj.map_map, he', he]), rfl⟩, hr, hb⟩

variable [MetricResults]

lemma IsPrice.extend_plane (hv : IsPrice Tx v) [Fintype S'] [Nonempty S']
    (f : S → S') (hf : Function.Injective f) (p : S' → Plane)
    {s : ℝ} (hs : 0 ≤ s) (hd : ∀ a b, distOf v a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧
      ∀ a b, distOf w a b ≤ s * dist (p a) (p b) := by
  have h : (pin v).holds id (distOf v) := ⟨v, hv, (fun x => by rw [Traj.map_id]), rfl⟩
  obtain ⟨_, ⟨w, hw, he, rfl⟩, _, hg⟩ := MetricResults.extend _ (pin v) h f hf p hs hd
  exact ⟨w, hw, he, hg⟩

end Geometry

/-! ### Upper bounds from the synthetic predicate -/

abbrev Raw.wires (W : Wires S') : Raw S' :=
  .pi fun i => .edge (W.src i) (W.dst i) (W.alphabet i)

lemma IsPrice.wires_map (hv : IsPrice Tx v) (W : Wires S') (f : S' → S) :
    v (ray m ((Raw.wires W).map f).obj) =
      ∑ i, distOf v (f (W.src i)) (f (W.dst i)) * bits (W.alphabet i) := by
  rw [Raw.map_obj, Raw.wires, Raw.pi_obj, map_prod]
  simp only [← Raw.map_obj, Raw.map_edge]
  rw [ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge]

/-- A set of all the endpoints. -/
def endpoints (W : Wires S') : Set S' :=
  Set.range W.src ∪ Set.range W.dst

lemma endpoints_finite (W : Wires S') : (endpoints W).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

lemma src_mem (W : Wires S') (i) : W.src i ∈ endpoints W := .inl ⟨_, rfl⟩
lemma dst_mem (W : Wires S') (i) : W.dst i ∈ endpoints W := .inr ⟨_, rfl⟩

/-- Model a finite subset of sites by a finite type, with a retraction onto it. -/
lemma finite_sites (A : Set Plane) (h : A.Finite) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (q : J → Plane) (r : Plane → J),
      Function.Injective q ∧ ∀ x ∈ A, q (r x) = x := by
  let D := insert (0 : Plane) A
  let q : D → Plane := Subtype.val
  have : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D, (h.insert 0).fintype, inferInstance, q, r, Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x, Set.mem_insert_of_mem _ hx⟩)⟩

variable [PriceGeometry] [MetricResults] {w : Traj S .strict → ℝ} {p : S → Plane}
variable {s : ℝ} (hw : IsPrice Tx w) (hp : Function.Injective p) (hs : 0 ≤ s)
  (hd : ∀ a b, distOf w a b ≤ s * dist (p a) (p b))
include hw hp hs hd
variable [Finite X] {L : Layout S X} {T : X → ℂ} {c : ℝ}

/-- One wire network, possibly using sites outside the terminals.
Extend the price to all sites used, keeping the Lipschitz bound. -/
lemma IsPrice.val_supply (hT : T ≠ 0) (h : Supply (L.map p) T c) :
    valOf w L T ≤ s * c := by
  obtain ⟨W, hcost, hres⟩ := h
  obtain ⟨J, _, _, q, r, _, hr⟩ := finite_sites _ ((endpoints_finite W).union (Set.finite_range p))
  let f := r ∘ p
  have hf (x) : q (f x) = p x := hr _ (.inr ⟨_, rfl⟩)
  have hi : Function.Injective f :=
    fun _ _ g => hp (by rw [← hf, ← hf, g])
  obtain ⟨u, hu, he, hg⟩ := hw.extend_plane f hi q hs (by simp_rw [hf]; exact hd)
  have hx : Tx (ray .strict ((Raw.of L _ hT).map f).obj)
      (ray .strict ((Raw.wires W).map r).obj) := by
    apply Tx.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _)
    have hk := hres.map r
    rw [← Layout.map_comp] at hk
    exact hk
  rw [valOf_ne _ hT, ← he, map_ray (Obj.allowed_strict _), ← Raw.map_obj]
  refine (hu.mono hx).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hcost hs))
  rw [hu.wires_map, Wires.cost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hg _ _).trans ?_) (bits_nonneg _)
  rw [hr _ (.inl (src_mem W i)), hr _ (.inl (dst_mem W i))]

theorem IsPrice.val_tp (hT : T ≠ 0) (h : TP (L.map p) T c) :
    valOf w L T ≤ s * c := by
  have step (ε : ℝ) (hε : 0 < ε) : valOf w L T ≤ s * (c+ε) + charge w * ε := by
    obtain ⟨n, ⟨I, _, U, hc, hU, he⟩, hn⟩ := ((h ε hε).and (eventually_gt_atTop 0)).exists
    have hne : ∑ i, U i ≠ 0 := he ▸ ((Raw.of L _ hT).power n).ne_zero
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), mul_comm,
      ← hw.val_pow L hT, he, add_mul, mul_assoc, mul_assoc]
    refine hw.sum_val (L.pow n) U hne hc (fun i hi => hw.val_supply hp hs hd hi ?_)
    rw [Layout.pow, Layout.map_pi]
    exact hU i
  refine le_of_amortized (s + charge w) (fun k hk => ?_)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left (step _ (inv_pos.mpr hk')) hk'.le).trans ?_
  exact le_of_eq (by field_simp <;> ring)

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Tropical_Block
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The block obstruction

We suppose that in modular mode, prices realizing the plane are available.
Then fixed-alphabet block discounts at every precision and entropy would
give a modular transaction comparing a product of wires to a strictly
cheaper basket of wires. This contradiction establishes `BlockObstruction`.

For each requested rate, we pass through the discount's alphabet
as an intermediate supply. It is obtained by a *strict* transaction
from the cheaper basket, using our pricing of the synthetic predicate
and tropical comparison. Thus the complex tensors in the alphabet
don't have to be resources in modular mode.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter
variable {S : Type}

/-- A wire basket, at Euclidean budget P. -/
def budget {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P) :
    Basket S .mod {x : S × S // x.1 ≠ x.2} where
  letter x := (Raw.edge x.val.1 x.val.2 (Fin 2)).obj
  allowed _ := Raw.edge_allowed _ _
  weight x := dist (p x.val.1) (p x.val.2) / P
  pos x := div_pos (dist_pos.mpr (hp.ne x.property)) hP

open Classical

section Budget

variable {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P)
variable [Fintype S]

variable [Nonempty S] [PriceGeometry]

variable [MetricResults]

include hp in
lemma nonneg_of_tp {r : Raw S} {c : ℝ} (h : TP (r.lay.map p) r.val c) : 0 ≤ c := by
  have g := isPrice_zero.val_tp hp zero_le_one (fun _ _ => by
    rw [one_mul]; exact dist_nonneg) r.ne_zero h
  rw [one_mul, valOf_raw] at g
  exact g

end Budget

/-! ### Block simulations -/

namespace Discount

structure Model (S : Type) (W : Wires Plane) where
  p : S → Plane
  inj : Function.Injective p
  f : Plane → S
  eq : ∀ x ∈ endpoints W, p (f x) = x

variable {W : Wires Plane} (M : Model S W)

abbrev target := (Raw.wires W).map M.f

lemma layout_target : (target M).lay.map M.p = W.layout := by
  change ((W.layout).map M.f).map M.p = _
  rw [← Layout.map_comp]
  simp [Wires.layout, Layout.wire, M.eq _ (src_mem W _), M.eq _ (dst_mem W _)]

variable {δ η : ℝ} {q : ℕ} (D : BlockDiscount W δ q η)

abbrev block := Raw.pi (fun _ : D.H => target M)

abbrev letter (i : {i // D.z i ≠ 0}) :=
  Raw.of (block M D).lay (D.z i) i.property

lemma letter_tp (i) :
    TP ((letter M D i).lay.map M.p) (letter M D i).val (D.price i) := by
  change TP ((Layout.pi fun _ => (target M).lay).map M.p) (D.z i) _
  rw [Layout.map_pi, layout_target]
  exact D.tp i

variable [Fintype S] [Nonempty S] [PriceGeometry] [MetricResults]

include M in
lemma price_nonneg (i : D.I) (hi : D.z i ≠ 0) : 0 ≤ D.price i :=
  nonneg_of_tp M.inj (letter_tp M D ⟨i, hi⟩)

variable (hδ : 0 < δ) (hP : 0 < W.cost - δ/2)

def alphabet : Basket S .strict {i // D.z i ≠ 0} where
  letter i := (letter M D i).obj
  allowed _ := Obj.allowed_strict _
  weight i := (D.price i + (Fintype.card D.H)* (δ/4)) / (W.cost-δ/2)
  pos i := div_pos (add_pos_of_nonneg_of_pos (price_nonneg M D i i.property)
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity))) hP

end Discount

open Discount

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Tropical_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A non-tree modular price and conclusion of block obstruction

If all modular prices satisfy the tree four-point condition, basket comparison
gives a modular transaction for resolving a crossing into planar wires on a square.
This contradicts the diagonal obstruction. We check the exact interface here,
including coefficient magnitude and reality.

This completes the implication from the metric and diagonal inputs to
the block obstruction, as an assembly step at the end.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

namespace Square

open WireGeometry Diagonal Crossing Filter

abbrev pair (a b c d : S) (w : ℕ) :=
  (Raw.edge a b (Label w)).prod (Raw.edge c d (Label w))

abbrev cross := pair 0 2 1 3
abbrev horiz := pair 0 1 2 3
abbrev vert := pair 1 2 0 3

lemma pair_allowed {a b c d w} :
    (pair a b c d w).obj.Allowed .mod :=
  (Raw.edge_allowed _ _).mul (Raw.edge_allowed _ _)

def sides : Basket S .mod Bool where
  letter := fun
    | false => (horiz 1).obj
    | true => (vert 1).obj
  allowed := by rintro (_|_) <;> exact pair_allowed
  weight _ := 1
  pos _ := one_pos

abbrev boundary (u v) := (horiz u).prod (vert v)

/-! ### Real tables from a complex dyadic contraction -/

variable {u v w : ℕ}

abbrev diag (i j : Label u) (a b : Label v) : (boundary u v).X :=
  (((i, i), (j, j)), ((a, a), (b, b)))

abbrev same (x : Label w) : (cross w).X := ((x, x), (x, x))

def amount (t : _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term w) (x : (cross w).X) : ℝ :=
  (2:ℝ) ^ t.e * (t.contract x.1.1 x.2.1 x.1.2 x.2.2 : ℝ)

end Square

open WireGeometry Diagonal

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_WireGeometry_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Filter Topology

abbrev W (X : Type) := wire X ℂ
abbrev wl {S : Type} := @Layout.wire S

variable {X Y R R' : Type}

def Works [Fintype R] [Fintype R'] (f : Cut X Y R) (g : Cut X Y R') :=
  tmul (W X) (W Y) = f.eval + g.eval ∘ rev

/-! ## The shifted decomposition -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-- Predicate on dimension rates and scale, with all the types existential. -/
def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut X Y R) (g : Cut X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g

/-! ## A charge calculus (compare TP) -/

namespace LogPrice

variable {S : Type} (P : LogPrice S)

def Charge [Finite X] (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  T ≠ 0 → P.val L T ≤ p

section Cut

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

def cost (x y z w p p' : S) (t u v : ℝ) :=
  t * (P.d x p + P.d y p') + u * (P.d z p + P.d w p') + v * P.d p p'

end Cut

/-! ## Splitting a moving leg

We now aim at joint convexity. Given a tensor with two movable legs,
we use the unbalanced decomposition to split the first one, relative
to a chosen pair of sites a,b. Specifically, we view that leg as
attached to an output leg by an identity wire, take a power, add a large
auxiliary wire between a and b, and apply the decomposition to this
pair of wires.

A summand has high price (for any chosen target placement). Each
summand has upper bounds when placing the output along [a,b]. After
accounting for auxiliary wire cost:

* It costs no more than the parent at the same position, since the
  replacement can be done right there.
* The plus summand costs at most the parent's cost with first leg at
  b, plus cut size excess (over the auxiliary wire size) times distance
  from b. Indeed the cut separates output (and auxiliary a) from input
  (and auxiliary b). The other summand satisfies the bound with a,b
  reversed.

Thus we get a new landscape of two-leg placement costs with **one**
of two shifted bounds. We allow affine rescaling throughout.
-/

variable {Z I : Type}
abbrev placed (X Z : Type) (L : Layout S I) (x y : S) :=
  (Layout.atom x X).prod ((Layout.atom y Z).prod L)

/-- f is an affine rescaling of a two-leg cost. -/
def Landscape (f : S → S → ℝ) : Prop :=
  ∃ (X Z I : Type) (_ : Fintype X) (_ : Fintype Z) (_ : Fintype I)
    (L : Layout S I) (T : X × Z × I → ℂ) (k b : ℝ),
    T ≠ 0 ∧ 0 < k ∧ ∀ x y, P.val (placed X Z L x y) T = k * f x y + b

variable {P} {f : S → S → ℝ}

variable (P)

/-- Bounds for the new cost g, comparing back to f.
c is the shift, including error. -/
def PullTo (a b : S) (f g : S → S → ℝ) (c : ℝ) : Prop :=
  ∀ {x : S} {t : ℝ}, t ∈ Set.Icc (0:ℝ) 1 → Between P.d a b x t → ∀ y,
    g x y ≤ f x y ∧ g x y ≤ f b y + (1-t)*c

/-- Goal of splitting, with chosen target placement x,y. -/
def SplitGoal (f : S → S → ℝ) (a b x y : S) (c ε : ℝ) : Prop :=
  ∃ g, P.Landscape g ∧ f x y ≤ g x y + ε ∧
    (P.PullTo a b f g (c+ε) ∨ P.PullTo b a f g (-c+ε))

/-! ## Coupling two moves

First split to interpolate one leg by balancing both outcomes at the
usual interpolated value. Then we start with the bound obtained by
independent moves and bootstrap it to synchronized moves. This avoids
compactness/exposure arguments about low-discrepancy tensors. In fact
any universal coupling bound bootstraps to one with both off-diagonal
masses halved: apply the bound to the landscape from another split. One
of the off-diagonal outcomes can be charged to a diagonal one (plus the
shift), and we can set the shift to equalize.
-/

open Set

end LogPrice

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end


