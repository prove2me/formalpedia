-- Prove2me | Definitions.hex_4a.hex_76.Def_OAIQ841OZ002
-- name    : OAIQ841OZ002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T10:49:19.188433+00:00
-- url     : https://prove2.me/theorems/4a76ced2-2bff-59cd-96c7-5bb67cd027e1
-- title:
--   Definitions bundle OAIQ841OZ002 of the split of OpenAI, Algebraic independence of odd zeta values
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1735 declarations of OpenAI's Lean: 1448 definitions, 50 inductive types or structures, 17 instances and 220 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Arc.Terrain.Moderate.trBound`, `OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.sc`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.Claim`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.Dual`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.Hyp`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.Near`, `OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierProof.rad`, `OAI.NumberTheory.Transcendence.Gauss.GraphStep`, `OAI.NumberTheory.Transcendence.Gauss.IsGraph`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_0`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_100`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_104`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_107`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_109`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1098`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_112`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_116`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_117`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11713`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11723`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11727`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11731`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11741`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11744`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11746`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11750`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11754`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11760`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11765`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11778`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11782`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11790`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_118`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11817`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11823`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11825`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11827`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11832` and 1458 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Arc_Short`, `Transcendence_Arith_Diophantine_Fixed`, `Transcendence_Arith_Galois`, `Transcendence_Arith_Geometry_Transference`, `Transcendence_Arith_Scl_Simplex`, `Transcendence_Curves_Localization_Carrier`, `Transcendence_Curves_Patching`, `Transcendence_Deep_Gauss_Overfield`, `Transcendence_Deep_N_Orthogonal`, `Transcendence_Deep_N_Trace`, `Transcendence_MixedTate_LoopD_Scales`, `Transcendence_MixedTate_LoopD_Transfer`, `Transcendence_Mobile_Carry`, `Transcendence_Mobile_Good`, `Transcendence_Mobile_Scales`, `Transcendence_Mobile_Steps`, `Transcendence_Mobile_Transfer`, `Transcendence_PadicLogarithms_Log_Approximation`, `Transcendence_Shared_Compound`, `Transcendence_Shared_JetMat`, `Transcendence_Shared_TaylorShift`, `Transcendence_Tensor_Diagonal_BoundCore`, `Transcendence_Tensor_Diagonal_Clip`, `Transcendence_Tensor_Diagonal_DSL`, `Transcendence_Tensor_Diagonal_DSLArithmetic`, `Transcendence_Tensor_Diagonal_DSLGrid`, `Transcendence_Tensor_Diagonal_DSLLift`, `Transcendence_Tensor_Diagonal_DSLRealize`, `Transcendence_Tensor_Diagonal_DiskBasic`, `Transcendence_Tensor_Diagonal_DiskCable`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_GrammarExpand`, `Transcendence_Tensor_Diagonal_GrammarKnit`, `Transcendence_Tensor_Diagonal_GrammarProject`, `Transcendence_Tensor_Diagonal_GrammarReset`, `Transcendence_Tensor_Diagonal_GrammarStep`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_Host`, `Transcendence_Tensor_Diagonal_HostCargo`, `Transcendence_Tensor_Diagonal_HostNetwork`, `Transcendence_Tensor_Diagonal_HostPacket`, `Transcendence_Tensor_Diagonal_HostSimulate`, `Transcendence_Tensor_Diagonal_HostVerify`, `Transcendence_Tensor_Diagonal_Jobs`, `Transcendence_Tensor_Diagonal_MesoSpec`, `Transcendence_Tensor_Diagonal_Near`, `Transcendence_Tensor_Diagonal_PatchCrossing`, `Transcendence_Tensor_Diagonal_PatchCut`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchInitial`, `Transcendence_Tensor_Diagonal_PatchNetwork`, `Transcendence_Tensor_Diagonal_PatchPolygon`, `Transcendence_Tensor_Diagonal_PatchStraighten`, `Transcendence_Tensor_Diagonal_PatchUncross`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_PhaseALoom`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_Scale`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorGraded`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SocketCharge`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Diagonal_SoupCalculus`, `Transcendence_Tensor_Diagonal_SoupFast`, `Transcendence_Tensor_Dual_LaurentSpec`, `Transcendence_Tensor_Dual_Multiplicity`, `Transcendence_Tensor_Dual_Separation`, `Transcendence_Tensor_Dual_Spec`, `Transcendence_Tensor_Dual_SplitPower`, `Transcendence_Tensor_Dual_SplitPowerLocal`, `Transcendence_Tensor_Dual_Symmetric`, `Transcendence_Tensor_Dual_TorusInterpolation`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Price`, `Transcendence_Tensor_Price_Sums`, `Transcendence_Tensor_Price_Width`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_Grid`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Table`, `Transcendence_Tensor_Robust_TablePush`, `Transcendence_Tensor_Sensor_GateAPI`, `Transcendence_Tensor_Sensor_Transfer`, `Transcendence_Tensor_Tropical_Crossing`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Separation`, `Transcendence_Tensor_Tropical_Simulation`, `Transcendence_Tensor_WireGeometry_Comparison`, `Transcendence_Tensor_WireGeometry_Crossing`, `Transcendence_Tensor_WireGeometry_Defs`, `Transcendence_Tensor_WireGeometry_Kirsz`, `Transcendence_Tensor_WireGeometry_Realize`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ841OZ005`, `OAIQ841OZ006` and `OAIQ841OZ007`; the statements `OAI_NumberTheory_Transcendence_Tensor_Diagonal_NoCrossing_assembled`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_total_contents`, `OAI_NumberTheory_Transcendence_Tensor_WireGeometry_MetricResults_assembled` and `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled_s841`; the proofs of `OAI_NumberTheory_Transcendence_Arith_TransferLaws_assembled`, `OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_total_contents`, `OAI_NumberTheory_Transcendence_Tensor_WireGeometry_MetricResults_assembled` and `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled_s841`.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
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
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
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
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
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
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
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
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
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
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix

noncomputable section
section
-- module Solutions.OAIQ841OZ.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434

/-- Mathlib's newer `TensorProduct.inductionOn` (no `zero` case: it is the `tmul` case at
`0 ⊗ₜ 0`); ours has only `TensorProduct.induction_on`, which asks for one. Not named
`TensorProduct.inductionOn`: inside `namespace OAI` that would make `open TensorProduct` open
`OAI.TensorProduct` instead of Mathlib's. -/
@[elab_as_elim]
theorem tensorInductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add
/-- Mathlib's newer case names for `FreeGroup.induction_on` (`one`, where ours says `C1`). -/
@[elab_as_elim]
theorem freeGroupInductionOn {α : Type*} {C : FreeGroup α → Prop} (z : FreeGroup α) (one : C 1)
    (of : ∀ x, C (FreeGroup.of x)) (inv_of : ∀ x, C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹)
    (mul : ∀ x y, C x → C y → C (x * y)) : C z :=
  FreeGroup.induction_on z one of inv_of mul
/-- The first projection of a probability measure on a product: found by instance search in d13f23b
(total `Measure.map`), here a measurable map. -/
instance isProbabilityMeasure_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.fst) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
instance isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.snd) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
instance isProbabilityMeasure_map_subtype_val {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {μ : MeasureTheory.Measure {a // p a}} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Subtype.val) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
/-- Mathlib d13f23b's `YoungDiagram.card_transpose`. -/
@[simp]
theorem _root_.YoungDiagram.card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  unfold YoungDiagram.card
  apply Finset.card_bij (fun c _ => c.swap)
  · intro c hc
    have : c ∈ μ.transpose := hc
    rw [YoungDiagram.mem_transpose] at this
    exact this
  · intro a _ b _ h
    simpa using h
  · intro b hb
    refine ⟨b.swap, ?_, by simp⟩
    show b.swap ∈ μ.transpose
    rw [YoungDiagram.mem_transpose]
    simpa using hb
/-- For a measurable equivalence `e`, `IsProbabilityMeasure (μ.map e)` is found by instance search
(Mathlib d13f23b finds it for every map `f`: there `Measure.map` of a non-measurable map is a Dirac
mass, here it is `0`, so only the measurable case can be shimmed). -/
instance isProbabilityMeasure_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (e : α ≃ᵐ β) : MeasureTheory.IsProbabilityMeasure (μ.map e) :=
  MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
/-- `simp` closes `2 ≤ ∞` in `WithTop ℕ∞` (the smoothness order) in Mathlib d13f23b; ours has the
lemma only for `1` and casts (AffineBernstein, `isSymmSndFDerivAt (by simp)`, 2026-10-26). -/
@[simp]
theorem ofNat_le_infty (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ENat.LEInfty.out
section Y
instance closedSubmoduleNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedAddCommGroup K :=
  inferInstanceAs (NormedAddCommGroup K.toSubmodule)
instance closedSubmoduleNormedSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedSpace 𝕜 K :=
  inferInstanceAs (NormedSpace 𝕜 K.toSubmodule)
instance closedSubmoduleInner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : InnerProductSpace 𝕜 K :=
  inferInstanceAs (InnerProductSpace 𝕜 K.toSubmodule)
end Y

/-- The underlying ⋆-subalgebra of a von Neumann algebra is norm closed, found by instance search in
d13f23b (Kadison similarity, oaiq-075). -/
instance vonNeumannToStarSubalgebraIsClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : VonNeumannAlgebra H) : IsClosed (P.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  have := Set.isClosed_centralizer (Set.centralizer (P.carrier))
  rw [P.centralizer_centralizer'] at this
  exact this
/-- A closed non-unital ⋆-subalgebra of a C⋆-algebra is star ordered (d13f23b's `Subtype.starOrderedRing` is an
instance for every closed non-unital ⋆-subalgebra class; OpenAI's projection corners rely on it, q360). -/
instance nonUnitalStarSubalgebraStarOrderedRing {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] : StarOrderedRing S := by
  refine StarOrderedRing.of_nonneg_iff' (fun {a b} h c => ?_) (fun {s} => ?_)
  · show ((c : A) + (a : A)) ≤ (c : A) + (b : A)
    exact add_le_add le_rfl (show (a : A) ≤ (b : A) from h)
  · constructor
    · intro hs
      have hs' : (0 : A) ≤ (s : A) := hs
      have hmem : CFC.sqrt (s : A) ∈ S := by
        rw [CFC.sqrt_eq_real_sqrt _ hs']
        exact cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := S) _ s.property
      refine ⟨⟨CFC.sqrt (s : A), hmem⟩, Subtype.ext ?_⟩
      show (s : A) = star (CFC.sqrt (s : A)) * CFC.sqrt (s : A)
      rw [CFC.sqrt_nonneg _ |>.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hs']
    · rintro ⟨t, rfl⟩
      show (0 : A) ≤ star (t : A) * (t : A)
      exact star_mul_self_nonneg _
/-- A closed commutative ⋆-subalgebra of a C⋆-algebra is a commutative C⋆-algebra, found by instance search
in d13f23b (Kadison similarity, oaiq-075). A def, made a local instance by the port only in modules naming
`CommCStarAlgebra` or `IsMulCommutative` (`oaiport.comm_cstar_line`): as a global instance it made `whnf` time out in
FactorGeneration modules with their own `CStarAlgebra` instances on a subalgebra (oaiq-122). -/
@[reducible]
noncomputable def starSubalgebraCommCStarAlgebra {B : Type*} [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] [IsMulCommutative A] : CommCStarAlgebra A :=
  { StarSubalgebra.cstarAlgebra A with
    mul_comm := fun a b => IsMulCommutative.is_comm.comm a b }
section OAIVecLookup
variable {α : Type _}
@[simp] theorem vecCons3_one (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] theorem vecCons3_two (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
@[simp] theorem vecCons4_one (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
@[simp] theorem vecCons4_two (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
@[simp] theorem vecCons4_three (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
end OAIVecLookup
section OAIVecTail
variable {α : Type _}
@[simp] theorem vecConsTail1_1 (x : α) (f : Fin 1 → α) : (Matrix.vecCons x f : Fin 2 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_1 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_2 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_1 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail3_2 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_3 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_1 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail4_2 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail4_3 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_4 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 4 = f 3 := rfl
end OAIVecTail
@[simp] theorem fin3_mk_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
@[simp] theorem fin3_mk_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
@[simp] theorem fin3_mk_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
@[simp] theorem fin4_mk_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
@[simp] theorem fin4_mk_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
@[simp] theorem fin4_mk_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[simp] theorem fin4_mk_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
@[simp] theorem fin5_mk_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
@[simp] theorem fin5_mk_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
@[simp] theorem fin5_mk_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
@[simp] theorem fin5_mk_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
@[simp] theorem fin5_mk_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl
/-- `norm_num` cannot decide equalities of `Fin` literals here (oaiq-091). -/
@[simp] theorem fin3_lit_0_1 : ((0 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_2_0 : ((2 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_2_1 : ((2 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_1 : ((0 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_2 : ((0 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_0_3 : ((0 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_1_0 : ((1 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_1_2 : ((1 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_1_3 : ((1 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_2_0 : ((2 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_2_1 : ((2 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_2_3 : ((2 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_3_0 : ((3 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_3_1 : ((3 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_3_2 : ((3 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_1 : ((0 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_0_2 : ((0 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_3 : ((0 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_0_4 : ((0 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_1_0 : ((1 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_1_2 : ((1 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_1_3 : ((1 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_1_4 : ((1 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_2_0 : ((2 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_2_1 : ((2 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_2_3 : ((2 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_2_4 : ((2 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_3_0 : ((3 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_3_1 : ((3 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_3_2 : ((3 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_3_4 : ((3 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_4_0 : ((4 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_4_1 : ((4 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_4_2 : ((4 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_4_3 : ((4 : Fin 5) = 3) ↔ False := by decide
/-- Mathlib d13f23b's `MeasurableSpace Circle` (Mathlib.MeasureTheory.Group.Circle): the subtype structure. A def,
turned on as a local instance in the modules that use the characters `𝐞`/`fourierChar`/`probChar` (q141). -/
@[reducible] def circleMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype (· ∈ Submonoid.unitSphere ℂ)
end OAICompat434

end OAI
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Galois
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

section Instances

variable {L M : Type*} [Field L] [CharZero L] [Field M] [CharZero M]
  (S T : IntermediateField ℚ L) [NumberField S] [NumberField T]

instance numberField_sup : NumberField ↥(S ⊔ T) :=
  NumberField.of_module_finite ℚ _

instance numberField_map (i : L →ₐ[ℚ] M) : NumberField (S.map i) :=
  NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv

end Instances

/-! ### Number fields inside `ℂ` -/

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_JetMat
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrices on jets

`jetMat` is multiplication by a power series matrix on finite jets. `translateMat` records
Taylor coefficients of a polynomial at a new center. Matrices act from the left throughout.
These will be the building blocks for continuation gates on curves.
-/

section

noncomputable section
namespace OAI.NumberTheory.Transcendence

open scoped Kronecker
variable {α β γ R S : Type*}

section jetMat
open PowerSeries

variable [Semiring R]

variable (n : ℕ) (f : Matrix α β R⟦X⟧)

/-- First coefficients of a series matrix. -/
def jetCols (n : ℕ) (f : Matrix α β R⟦X⟧) : Matrix (α × Fin n) β R :=
  Matrix.of (fun i j => coeff i.2 (f i.1 j))

@[simp] theorem jetCols_apply (i j) :
    jetCols n f i j = coeff i.2 (f i.1 j) := rfl

end jetMat

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_Short
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short paths across scenes

From controlled growth on edges and unipotence of the terrain
transport, we control even the integral transport matrices at a match.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc
open Matrix Filter
open Real (exp)

variable {ι : Type} [DecidableEq ι] [Fintype ι]

namespace Terrain.Moderate

variable {gr : ι → ℕ} {C H R : ℝ}
variable {A : Finset ℂ}
  {S : Type}
  [Fintype S]
variable {N : ℕ}

def trBound (ι : Type) [Fintype ι] (C R : ℝ) (N : ℕ) : ℝ :=
  Fintype.card ι * (1 + N * (Fintype.card ι * exp (C * R))) ^ Fintype.card ι

end Terrain.Moderate

open Terrain.Moderate

end OAI.NumberTheory.Transcendence.Arc
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Diophantine_Fixed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diophantine transfer and fixed degrees

* Pay fixed powers in degrees and a fixed degree-polynomial factor in height
  to eliminate any fixed number of successive root choices. The bound
  on absolute log size of nonzero values then grows by a constant factor.
* Similar transfer from integer coefficients, paying also with number field degree.
* First application: finite-type measures. (Later also used for growing degrees.)
-/

section

namespace OAI.NumberTheory.Transcendence.Arith.Dioph

open MvPolynomial Real

variable {K ι κ : Type*} [NormedField K]


variable [CharZero K]

-- drift: our Mathlib's instance is stated for `IntermediateField.algebra'`, which does not
-- unify with `DivisionRing.toRatAlgebra` at instance transparency.
instance instIsAlgebraicAlgClosureRat : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K) :=
  algebraicClosure.isAlgebraic ℚ K

/-! ## Finite generation -/

/-! ## Fixed-degree bounds -/

end OAI.NumberTheory.Transcendence.Arith.Dioph
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Geometry_Transference
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A polynomial-loss transference principle, by hyperplane induction

We prove the estimates for Euclidean space and deduce the variant for
a complex matrix via an ellipsoid (image of Euclidean ball). This discharges
the TransferLaws assembly node.

For the Euclidean version we argue by induction on dimension n at scales
h fixed, primal radius n^(3/2)/h, dual radius √n h.

* If the group has a short nonzero vector (length ≤ 2n/h), project
  transversely. Dual tests for the projection are tests for the original;
  rounding along the segment contributes squared error ≤ (n/h)^2.
* If the group doesn't span, pass to a hyperplane after noting the target
  can have at most a small error in the transverse direction by the tests.
* Otherwise it's a lattice and Blichfeldt implies the existence of a short
  **dual** vector w (length ≤ h), made primitive. Translate the target by
  a lattice point to make its pairing with w small; by testing multiples of
  w it's even very small (≤ ‖w‖/h). Now intersect with the kernel of w,
  projecting the target into this hyperplane. A dual test here can be
  interpolated between two lifts differing by w that show up in the original
  test, establishing the induction hypothesis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open Module (Basis finrank)
open scoped Classical


open scoped RealInnerProductSpace

namespace TransferProof
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def Dual (Γ : Submodule ℤ E) (y : E) : Prop :=
  ∀ z ∈ Γ, ∃ n : ℤ, ⟪y, z⟫ = n

open Submodule

def Near (r : ℝ) := ∃ n : ℤ, |r-n| ≤ 1/8
def Hyp (n : ℕ) (h : ℝ) (Γ : Submodule ℤ E) (x : E) :=
  ∀ y, Dual Γ y → ‖y‖^2 ≤ n * h^2 → Near ⟪y, x⟫

def Claim (h : ℝ) (n : ℕ) : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F], finrank ℝ F = n →
  ∀ (Λ : Submodule ℤ F) (u : F), Hyp n h Λ u →
  ∃ z ∈ Λ, ‖u-z‖^2 * h^2 ≤ (n:ℝ)^3

open WithLp

open Matrix

end TransferProof

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Simplex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Incremental sparse linear feasibility

A small dual-simplex engine for `scl`. We work homogeneously; for a finite
system with some strict inequalities, feasibility is equivalent by scaling
to feasibility replacing open zero bounds by one.
Row coefficients and infeasibility certificates are integers. The procedure
is an untrusted oracle; its certificates are turned into Lean proofs
separately.

## API

Open `OAI.NumberTheory.Transcendence.Arith.Scl`. The variables are `x[0]`, ..., `x[n-1]`,
ranging freely over the rationals or reals.

* Make a tableau `let t := Simplex.init n`.
* Assert constraints with `t := t.push rel form`. This doesn't yet check
  feasibility. `form` is a list of pairs `(variable index, coefficient)`,
  denoting a sum of terms. Variable indices must be less than `n`. A
  constraint is oriented `0 ≤ form` for `rel = .le` (similarly `.lt`, `.eq`).
* Use `t.repair pivotBudget`. If feasible, expect `some (.ok t')`,
  an updated tableau on the same system; can continue incrementally.
  If infeasible, expect `some (.error cert)`, a sparse certificate.
  `cert` is a list of pairs `(n + constraint index, coefficient)`.
  Constraint indices are 0-based, in order of assertion. Coefficients
  nonzero, positive except possibly for equations. The corresponding
  combination of constraints should be `0 < 0`. (Of course the user
  must produce the actual Lean proof in a separate step.)
  `none` means pivot budget would be exceeded.

## Implementation

Call the linear form of a constraint its slack variable. Each original
or slack variable has a nominal value (zero in general, one for strict
slacks). `Table.nonbasic` gives the nonbasic variables: the original
variables are linear forms on these (hence so are the slacks).
The current assignment sets the nonbasic variables to their nominal
values.

Repair picks the first violated constraint, computes its row on
nonbasic variables, and looks for a nonbasic variable which could
move in a feasible direction to restore this constraint. If there is
none we have a conflict: multiplying out the row gives our certificate.
Otherwise pivot, ignoring possible violation of other constraints
(which will be caught in subsequent iterations if still violated). The
sparse implementation has explicit rows only for the originals, and
keeps a conservative bitset of possibly violated constraints.

Intended for sparse, short forms in hundreds or maybe a few thousands
of variables; there's recursive code along lists of terms.
-/

meta section
namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Simplex

@[inline] def sc (k : Int) (p : Nat × Int) :=
  if k == 1 then p else (p.1, k*p.2)

end Simplex
end OAI.NumberTheory.Transcendence.Arith.Scl
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Carrier
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A polynomial-size alphabet of loops

Proves `CarrierClaim`. Each point is assigned a marker on a finite
mesh, in a controlled fashion: points in the core have nearby markers;
tiny edges (even outside the core) become edges between markers, with
a commuting transport square. Each general edge is a product of
32 tiny ones.

To construct the markers we project radially onto a circle when very
far out or very close to a puncture. This leaves every point deep in
the core, from which we discretize. Tiny edges near ends hence have
nearby projections and are sent to edges.

## Preliminaries on grids and refinement

Metric estimates for `GridPoint`; `Short.refine`, refining polygons
on specified mesh.
-/

noncomputable section

open Set Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}
variable {n m : ℕ} {R : ℝ}

namespace CarrierProof

/-! ## Radial projection -/

open AffineMap

def rad (s : ℝ) (a z : ℂ) : ℂ :=
  lineMap a z (s / dist z a)

/-! ## Clipping -/

/-! ## Grid markers -/

/-! ## Bounded paths to the markers -/

/-! ## Alphabet -/

end CarrierProof

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Patching
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

open TensorProduct

namespace Pair

open Submonoid

lemma locFunc {B R : Type} [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R]
    (s : A) [IsLocalization.Away (algebraMap A B s) R] :
    IsLocalizedModule (powers s) ((Algebra.linearMap B R).restrictScalars A) :=
  IsLocalizedModule.restrictScalars_powers s _

attribute [local instance] locFunc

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
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Gauss_Overfield
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of Gauss fields

Some API to get existence of completions and completed algebraic
closures, particularly for the Gauss setup. The constructions via
uniform-space completion and spectral norm parallel Mathlib's
`PadicComplex`.

* `Gauss.exists_completion`, `exists_closure`, `exists_algClosed`,
  `exists_completedGauss`, `exists_isGauss`.
* `Gauss.exists_iso_extension` (dense extension of norm-preserving maps).
* `Gauss.exists_abs_extension` along arbitrary field extensions
  (in characteristic zero).
* `IsGauss`: substitution; closed subfield; values; extension of
  constants to closure; degree over the power-substituted subfield
  (`finrank_pow`).
-/

section
noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Gauss

/-! Extension of nonarchimedean absolute values along arbitrary field
extensions. The arbitrary transcendence degree step is by Zorn. -/

variable {L : Type*} [Field L]

structure GraphStep (s : Set (L × ℝ)) (x y : L) (a b : ℝ) : Prop where
  unique : x = y → a = b
  nonneg : 0 ≤ a
  zero : a = 0 ↔ x = 0
  neg : (-x, a) ∈ s
  inv : (x⁻¹, a⁻¹) ∈ s
  mul : (x * y, a * b) ∈ s
  add : ∃ c ≤ max a b, (x + y, c) ∈ s

structure IsGraph (s : Set (L × ℝ)) : Prop where
  zero : (0, 0) ∈ s
  one : (1, 1) ∈ s
  step {x y : L} {a b : ℝ} : (x, a) ∈ s → (y, b) ∈ s → GraphStep s x y a b

end OAI.NumberTheory.Transcendence.Gauss
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_N_Orthogonal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Orthogonal bases

Ultrametric Gram–Schmidt in finite dimension.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Module

/-- Discreteness on the right at positive scales. -/
def DiscreteValues (V : Type*) [Norm V] : Prop :=
  ∀ d : ℝ, 0 < d → ∃ r > d, ∀ x : V, ‖x‖ < r → ‖x‖ ≤ d

variable {K V : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]


variable {ι : Type*} [Fintype ι]

/-- Quantitative (non-normalized) ultrametric orthogonality. -/
def IsFrame (K : Type*) [NontriviallyNormedField K] [NormedSpace K V] (e : ι → V) (c : ℝ) : Prop :=
  (∀ i, e i ≠ 0) ∧ ∀ (a : ι → K) (i : ι),
    ‖a i • e i‖ ≤ c * ‖∑ j, a j • e j‖

end OAI.NumberTheory.Transcendence.Ultrametric
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_N_Trace
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trace gap and base change

A real-valued alternative to the different: least (infimal) norm
of an element with trace one. In finite separable extensions of
complete ultrametric fields it bounds every diagonal projector
after splitting, with equality in orthogonal coordinates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Module
open scoped Classical

section Gap

variable (K L : Type*) [Field K] [NormedField L] [Algebra K L]

/-- Real-valued gap in the trace: the infimum norm of an element of trace one. -/
def traceGap : ℝ :=
  sInf (norm '' {x | Algebra.trace K L x = 1})

end Gap

end OAI.NumberTheory.Transcendence.Ultrametric
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

section Saw
variable {n : ℕ}

variable [NeZero n]

def potential (t : ℤ) (x : ZMod n) : ℤ :=
  if 0 ≤ t then x.val else - (x.val : ℤ)

end Saw

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)

end OAI.NumberTheory.Transcendence.Mobile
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

open Mobile Filter

@[reducible] noncomputable def ec53842_526_1_3 :
    [self : OfNat Real (nat_lit 2)] → Real :=
  @OfNat.ofNat Real (nat_lit 2)

@[reducible] noncomputable def ec53842_526_1_4 :
    Nat → Prop :=
  fun (p : Nat) ↦ Nat.Prime p

@[reducible] noncomputable def ec53842_526_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383))

@[reducible] noncomputable def ec53842_526_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec53842_526_1_16 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec53842_526_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 34359738366361599))

@[reducible] noncomputable def ec53842_526_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1572863999999))

@[reducible] noncomputable def ec53842_526_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 499))

@[reducible] noncomputable def ec53842_526_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 262143))

@[reducible] noncomputable def ec53842_526_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1599))

@[reducible] noncomputable def ec53842_526_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec53842_526_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec53842_526_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 299))

@[reducible] noncomputable def ec53842_526_1_36 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767))

@[reducible] noncomputable def ec53842_526_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 536870911999999))

@[reducible] noncomputable def ec53842_526_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

@[reducible] noncomputable def ec53842_526_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec53842_526_1_45 :
    Nat → Nat → Prop :=
  @LE.le Nat instLENat

@[reducible] noncomputable def ec53842_526_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107374182399))

@[reducible] noncomputable def ec53842_526_1_51 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec53842_526_1_53 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 155))

@[reducible] noncomputable def ec53842_526_1_57 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 524287999974))

@[reducible] noncomputable def ec53842_526_1_59 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799))

@[reducible] noncomputable def ec53842_526_1_60 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4999))

@[reducible] noncomputable def ec53842_526_1_61 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 720895))

@[reducible] noncomputable def ec53842_526_1_64 :
    Filter Nat :=
  @Filter.atTop Nat Nat.instPreorder

@[reducible] noncomputable def ec53842_526_1_67 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 74))

@[reducible] noncomputable def ec53842_526_1_69 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec53842_526_1_74 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99999))

@[reducible] noncomputable def ec53842_526_1_81 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec53842_526_1_84 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec53842_526_1_86 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 50465865727999))

@[reducible] noncomputable def ec53842_526_1_87 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 214748364799))

@[reducible] noncomputable def ec53842_526_1_89 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 35668509048224572506111))

@[reducible] noncomputable def ec53842_526_1_92 :
    Real → Real :=
  @Neg.neg Real Real.instNeg

@[reducible] noncomputable def ec53842_526_1_93 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10))

@[reducible] noncomputable def ec53842_526_1_97 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 103079215103999999))

@[reducible] noncomputable def ec53842_526_1_100 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12671))

@[reducible] noncomputable def ec53842_526_1_102 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec53842_526_1_108 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2399))

@[reducible] noncomputable def ec53842_526_1_112 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 157286399))

@[reducible] noncomputable def ec53842_526_1_113 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 175919712960510361599))

@[reducible] noncomputable def ec53842_526_1_116 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5242879))

@[reducible] noncomputable def ec53842_526_1_118 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

@[reducible] noncomputable def ec53842_526_1_119 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26214399))

@[reducible] noncomputable def ec53842_526_1_120 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

@[reducible] noncomputable def ec53842_526_1_121 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1073741823))

@[reducible] noncomputable def ec53842_526_1_122 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9999))

@[reducible] noncomputable def ec53842_526_1_123 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 72089599))

@[reducible] noncomputable def ec53842_526_1_127 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2699))

@[reducible] noncomputable def ec53842_526_1_129 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8))

@[reducible] noncomputable def ec53842_526_1_131 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2684321791999974))

@[reducible] noncomputable def ec53842_526_1_132 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec53842_526_1_134 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4915199))

@[reducible] noncomputable def ec53842_526_1_138 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec53842_526_1_139 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 524287))

@[reducible] noncomputable def ec53842_526_1_140 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec53842_526_1_150 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 639999))

@[reducible] noncomputable def ec53842_526_1_152 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799))

@[reducible] noncomputable def ec53842_526_1_153 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec53842_526_1_156 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec53842_526_1_157 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599))

@[reducible] noncomputable def ec53842_526_1_160 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec53842_526_1_164 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 37401142543751129340168896383))

@[reducible] noncomputable def ec53842_526_1_177 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat Real (nat_lit 2) :=
  @instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast

@[reducible] noncomputable def ec53842_526_1_198 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec53842_526_1_220 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec53842_526_1_225 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 90) (instOfNatNat (nat_lit 90))

@[reducible] noncomputable def ec53842_526_1_228 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec53842_526_1_229 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6000) (instOfNatNat (nat_lit 6000))

@[reducible] noncomputable def ec53842_526_1_234 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec53842_526_1_244 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec53842_526_1_251 :
    @Subtype Nat ec53842_526_1_4 → Nat :=
  @Subtype.val Nat ec53842_526_1_4

@[reducible] noncomputable def ec53842_526_1_253 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 25000) (instOfNatNat (nat_lit 25000))

@[reducible] noncomputable def ec53842_526_1_259 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec53842_526_1_260 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20000) (instOfNatNat (nat_lit 20000))

@[reducible] noncomputable def ec53842_526_1_272 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def ec53842_526_1_295 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 30000) (instOfNatNat (nat_lit 30000))

@[reducible] noncomputable def ec53842_526_1_298 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 12000) (instOfNatNat (nat_lit 12000))

@[reducible] noncomputable def ec53842_526_1_300 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec53842_526_1_302 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec53842_526_1_303 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec53842_526_1_307 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))

@[reducible] noncomputable def ec53842_526_1_335 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec53842_526_1_383 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec53842_526_1_404 :
    Nat → Nat → Nat :=
  @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)

@[reducible] noncomputable def ec53842_526_1_422 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec53842_526_1_473 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec53842_526_1_506 :
    Real :=
  @ec53842_526_1_3 (@ec53842_526_1_177 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec53842_526_1_520 :
    Real :=
  ec53842_526_1_140 ec53842_526_1_234

@[reducible] noncomputable def ec53842_526_1_540 :
    Real :=
  ec53842_526_1_140 ec53842_526_1_220

@[reducible] noncomputable def ec53842_526_1_544 :
    Real → Real → Real :=
  @HPow.hPow Real Real Real (@instHPow Real Real Real.instPow)

@[reducible] noncomputable def ec53842_526_1_558 :
    Real :=
  ec53842_526_1_140 ec53842_526_1_303

@[reducible] noncomputable def ec53842_526_1_560 :
    Real :=
  ec53842_526_1_140 ec53842_526_1_244

@[reducible] noncomputable def ec53842_526_1_563 :
    Real :=
  ec53842_526_1_140 ec53842_526_1_259

@[reducible] noncomputable def ec53842_526_1_570 :
    Real :=
  @ec53842_526_1_3 (@ec53842_526_1_177 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec53842_526_1_634 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec53842_526_1_1034 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec53842_526_1_1042 :
    Nat → Nat :=
  ec53842_526_1_422 ec53842_526_1_244

@[reducible] noncomputable def ec53842_526_1_1051 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec53842_526_1_1088 :
    Real → Real :=
  @HSub.hSub Real Real Real (@instHSub Real Real.instSub) ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_1278 :
    Real → Real :=
  ec53842_526_1_473 ec53842_526_1_570

@[reducible] noncomputable def ec53842_526_1_1475 :
    Nat → Nat :=
  ec53842_526_1_1051 ec53842_526_1_234

@[reducible] noncomputable def ec53842_526_1_1559 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec53842_526_1_1560 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec53842_526_1_1576 :
    Real :=
  @ec53842_526_1_3 (@ec53842_526_1_177 (@Nat.instAtLeastTwoHAddOfNat ec53842_526_1_259 (@Nat.instNeZeroSucc ec53842_526_1_303)))

@[reducible] noncomputable def ec53842_526_1_1604 :
    Nat → Real :=
  ec53842_526_1_1034 ec53842_526_1_506

@[reducible] noncomputable def ec53842_526_1_1609 :
    Nat → Real :=
  ec53842_526_1_1034 ec53842_526_1_520

@[reducible] noncomputable def ec53842_526_1_1724 :
    Real :=
  ec53842_526_1_92 ec53842_526_1_1560

@[reducible] noncomputable def ec53842_526_1_2002 :
    Real → Real :=
  ec53842_526_1_473 ec53842_526_1_1560

@[reducible] noncomputable def ec53842_526_1_2004 :
    Real → Real :=
  ec53842_526_1_473 ec53842_526_1_1559

@[reducible] noncomputable def ec53842_526_1_2226 :
    Real → Real :=
  ec53842_526_1_473 ec53842_526_1_1724

@[reducible] noncomputable def ec53842_526_1_2410 :
    Nat → Real :=
  ec53842_526_1_1034 ec53842_526_1_1576

@[reducible] noncomputable def ec53842_526_1_6433 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_138 (ec53842_526_1_140 s)

@[reducible] noncomputable def ec53842_526_1_6434 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_140 s)

@[reducible] noncomputable def ec53842_526_1_6436 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_526_1_1051 s ec53842_526_1_272

@[reducible] noncomputable def ec53842_526_1_6444 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_140 (ec53842_526_1_251 p)

@[reducible] noncomputable def ec53842_526_1_6447 :
    Nat.Primes → Nat → Nat :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1051 (ec53842_526_1_251 p)

@[reducible] noncomputable def ec53842_526_1_6448 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_2410 s)

@[reducible] noncomputable def ec53842_526_1_6449 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_526_1_1051 s ec53842_526_1_260

@[reducible] noncomputable def ec53842_526_1_6452 :
    Nat → Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_1034 (ec53842_526_1_140 s)

@[reducible] noncomputable def ec53842_526_1_6453 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_140 s)

@[reducible] noncomputable def ec53842_526_1_6455 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_526_1_1051 s ec53842_526_1_229

@[reducible] noncomputable def ec53842_526_1_6456 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_526_1_1051 s ec53842_526_1_228

@[reducible] noncomputable def ec53842_526_1_6459 :
    (b : Type) → Fintype b → Nat :=
  fun (b : Type) (inst : Fintype b) ↦ @Fintype.card b inst

@[reducible] noncomputable def ec53842_526_1_6469 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_140 (ec53842_526_1_6456 s)

@[reducible] noncomputable def ec53842_526_1_6472 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6452 s ec53842_526_1_272

@[reducible] noncomputable def ec53842_526_1_6473 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_140 (ec53842_526_1_6436 s)

@[reducible] noncomputable def ec53842_526_1_6475 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6448 s ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6477 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_526_1_1475 (ec53842_526_1_6455 s)

@[reducible] noncomputable def ec53842_526_1_6479 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6452 s ec53842_526_1_220

@[reducible] noncomputable def ec53842_526_1_6480 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6452 s ec53842_526_1_228

@[reducible] noncomputable def ec53842_526_1_6486 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_473 (ec53842_526_1_1604 s) B

@[reducible] noncomputable def ec53842_526_1_6493 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_140 (ec53842_526_1_6455 s)

@[reducible] noncomputable def ec53842_526_1_6495 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_1609 (ec53842_526_1_6455 s)

@[reducible] noncomputable def ec53842_526_1_6496 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6452 s ec53842_526_1_225

@[reducible] noncomputable def ec53842_526_1_6498 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6452 s ec53842_526_1_300

@[reducible] noncomputable def ec53842_526_1_6502 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6452 s ec53842_526_1_295

@[reducible] noncomputable def ec53842_526_1_6509 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6452 s ec53842_526_1_302

@[reducible] noncomputable def ec53842_526_1_6513 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_1609 (ec53842_526_1_6456 s)

@[reducible] noncomputable def ec53842_526_1_6514 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_526_1_1475 (ec53842_526_1_6456 s)

@[reducible] noncomputable def ec53842_526_1_6515 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6434 s ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6516 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6452 s ec53842_526_1_260

@[reducible] noncomputable def ec53842_526_1_6519 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_140 (ec53842_526_1_6459 b inst)

@[reducible] noncomputable def ec53842_526_1_6524 :
    (b : Type) → Fintype b → Nat :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_1042 (ec53842_526_1_6459 b inst)

@[reducible] noncomputable def ec53842_526_1_6526 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_1609 (ec53842_526_1_6436 s)

@[reducible] noncomputable def ec53842_526_1_6528 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_140 (ec53842_526_1_6449 s)

@[reducible] noncomputable def ec53842_526_1_6529 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_1088 (ec53842_526_1_6433 s)

@[reducible] noncomputable def ec53842_526_1_6531 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6452 s ec53842_526_1_229

@[reducible] noncomputable def ec53842_526_1_6535 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_526_1_1475 (ec53842_526_1_6436 s)

@[reducible] noncomputable def ec53842_526_1_6536 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6452 s ec53842_526_1_298

@[reducible] noncomputable def ec53842_526_1_6537 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6452 s ec53842_526_1_253

@[reducible] noncomputable def ec53842_526_1_6544 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6452 s ec53842_526_1_307

@[reducible] noncomputable def ec53842_526_1_6553 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6473 s)

@[reducible] noncomputable def ec53842_526_1_6561 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_6509 s)

@[reducible] noncomputable def ec53842_526_1_6563 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_6537 s)

@[reducible] noncomputable def ec53842_526_1_6569 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_140 (ec53842_526_1_6524 b inst)

@[reducible] noncomputable def ec53842_526_1_6572 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6528 s)

@[reducible] noncomputable def ec53842_526_1_6573 :
    (b : Type) → Fintype b → Nat :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_404 (ec53842_526_1_6459 b inst) ec53842_526_1_220

@[reducible] noncomputable def ec53842_526_1_6575 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_6498 s)

@[reducible] noncomputable def ec53842_526_1_6576 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6469 s)

@[reducible] noncomputable def ec53842_526_1_6586 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_6496 s)

@[reducible] noncomputable def ec53842_526_1_6588 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_2002 (ec53842_526_1_6536 s)

@[reducible] noncomputable def ec53842_526_1_6589 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_6502 s)

@[reducible] noncomputable def ec53842_526_1_6593 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_92 (ec53842_526_1_6544 s)

@[reducible] noncomputable def ec53842_526_1_6596 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ ec53842_526_1_16 (ec53842_526_1_6544 s)

@[reducible] noncomputable def ec53842_526_1_6600 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_2226 (ec53842_526_1_6536 s)

@[reducible] noncomputable def ec53842_526_1_6601 :
    (b : Type) → Fintype b → Nat → Nat :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_422 (ec53842_526_1_6524 b inst)

@[reducible] noncomputable def ec53842_526_1_6602 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_140 (ec53842_526_1_6514 s)

@[reducible] noncomputable def ec53842_526_1_6606 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_6544 s)

@[reducible] noncomputable def ec53842_526_1_6607 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_140 (ec53842_526_1_6535 s)

@[reducible] noncomputable def ec53842_526_1_6608 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_2004 (ec53842_526_1_6486 s B)

@[reducible] noncomputable def ec53842_526_1_6609 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_140 (ec53842_526_1_6477 s)

@[reducible] noncomputable def ec53842_526_1_6610 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_6479 s)

@[reducible] noncomputable def ec53842_526_1_6630 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_6588 s)

@[reducible] noncomputable def ec53842_526_1_6632 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_6600 s)

@[reducible] noncomputable def ec53842_526_1_6635 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ ec53842_526_1_16 (ec53842_526_1_6609 s)

@[reducible] noncomputable def ec53842_526_1_6638 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6576 s ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6639 :
    Nat → Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_1034 (ec53842_526_1_6602 s)

@[reducible] noncomputable def ec53842_526_1_6641 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_544 (ec53842_526_1_6602 s)

@[reducible] noncomputable def ec53842_526_1_6646 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_473 ec53842_526_1_560 (ec53842_526_1_6519 b inst)

@[reducible] noncomputable def ec53842_526_1_6653 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6610 s)

@[reducible] noncomputable def ec53842_526_1_6655 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.log (ec53842_526_1_6602 s)

@[reducible] noncomputable def ec53842_526_1_6664 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6589 s)

@[reducible] noncomputable def ec53842_526_1_6665 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ ec53842_526_1_16 (ec53842_526_1_6606 s)

@[reducible] noncomputable def ec53842_526_1_6671 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6572 s ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6685 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6602 s)

@[reducible] noncomputable def ec53842_526_1_6688 :
    (b : Type) → Fintype b → Real → Real :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_473 (ec53842_526_1_6569 b inst)

@[reducible] noncomputable def ec53842_526_1_6695 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_138 (ec53842_526_1_6586 s)

@[reducible] noncomputable def ec53842_526_1_6699 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_140 (ec53842_526_1_6573 b inst)

@[reducible] noncomputable def ec53842_526_1_6701 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6553 s ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6702 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6575 s)

@[reducible] noncomputable def ec53842_526_1_6716 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ ec53842_526_1_16 (ec53842_526_1_6561 s)

@[reducible] noncomputable def ec53842_526_1_6719 :
    Nat → Nat.Primes → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6447 p (ec53842_526_1_6449 s)

@[reducible] noncomputable def ec53842_526_1_6725 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_526_1_404 (ec53842_526_1_6535 s) ec53842_526_1_259

@[reducible] noncomputable def ec53842_526_1_6727 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_526_1_6593 s)

@[reducible] noncomputable def ec53842_526_1_6736 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_383 (ec53842_526_1_6608 s B)

@[reducible] noncomputable def ec53842_526_1_6747 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_140 (ec53842_526_1_6725 s)

@[reducible] noncomputable def ec53842_526_1_6748 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ ec53842_526_1_16 (ec53842_526_1_6630 s)

@[reducible] noncomputable def ec53842_526_1_6750 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6664 s B

@[reducible] noncomputable def ec53842_526_1_6759 :
    Nat → Nat.Primes → Nat → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_422 (ec53842_526_1_6719 s p)

@[reducible] noncomputable def ec53842_526_1_6761 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_1034 (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)

@[reducible] noncomputable def ec53842_526_1_6763 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6639 s ec53842_526_1_198

@[reducible] noncomputable def ec53842_526_1_6764 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_140 (ec53842_526_1_6719 s p)

@[reducible] noncomputable def ec53842_526_1_6777 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6688 b inst ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6778 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ ec53842_526_1_16 (ec53842_526_1_6655 s)

@[reducible] noncomputable def ec53842_526_1_6783 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6639 s ec53842_526_1_302

@[reducible] noncomputable def ec53842_526_1_6787 :
    (b : Type) → Fintype b → Real → Real :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_473 (ec53842_526_1_6699 b inst)

@[reducible] noncomputable def ec53842_526_1_6792 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6685 s ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6802 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_473 (ec53842_526_1_6563 s) B

@[reducible] noncomputable def ec53842_526_1_6805 :
    (b : Type) → Fintype b → Real → Real :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_473 (ec53842_526_1_6646 b inst)

@[reducible] noncomputable def ec53842_526_1_6816 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6805 b inst ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6825 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6747 s)

@[reducible] noncomputable def ec53842_526_1_6832 :
    Nat → Real → Real → Prop :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_16 (ec53842_526_1_6802 s B)

@[reducible] noncomputable def ec53842_526_1_6833 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_473 (ec53842_526_1_6764 s p)

@[reducible] noncomputable def ec53842_526_1_6844 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ Real.exp (ec53842_526_1_6802 s B)

@[reducible] noncomputable def ec53842_526_1_6855 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_634 (ec53842_526_1_6750 s B)

@[reducible] noncomputable def ec53842_526_1_6857 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_526_1_473 (ec53842_526_1_6783 s)

@[reducible] noncomputable def ec53842_526_1_6871 :
    (b : Type) → Fintype b → Real :=
  fun (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6787 b inst ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6890 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_1278 (ec53842_526_1_6750 s B)

@[reducible] noncomputable def ec53842_526_1_6914 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6825 s ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6933 :
    Nat → (b : Type) → Fintype b → Nat :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6601 b inst (ec53842_526_1_6514 s)

@[reducible] noncomputable def ec53842_526_1_6936 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6833 s p ec53842_526_1_335

@[reducible] noncomputable def ec53842_526_1_6976 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6448 s (ec53842_526_1_6761 s p)

@[reducible] noncomputable def ec53842_526_1_6978 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6641 s (ec53842_526_1_6529 s)

@[reducible] noncomputable def ec53842_526_1_6981 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_140 (ec53842_526_1_6933 s b inst)

@[reducible] noncomputable def ec53842_526_1_6996 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6833 s p (ec53842_526_1_2410 s)

@[reducible] noncomputable def ec53842_526_1_7005 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6448 s (ec53842_526_1_6763 s)

@[reducible] noncomputable def ec53842_526_1_7037 :
    Nat → (b : Type) → Fintype b → Real → Prop :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_16 (ec53842_526_1_6981 s b inst)

@[reducible] noncomputable def ec53842_526_1_7042 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ ec53842_526_1_16 (ec53842_526_1_7005 s)

@[reducible] noncomputable def ec53842_526_1_7046 :
    Nat → (b : Type) → Fintype b → Real → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_473 (ec53842_526_1_6981 s b inst)

@[reducible] noncomputable def ec53842_526_1_7048 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_634 (ec53842_526_1_6996 s p)

@[reducible] noncomputable def ec53842_526_1_7053 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6688 b inst (ec53842_526_1_6602 s)

@[reducible] noncomputable def ec53842_526_1_7055 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6805 b inst (ec53842_526_1_6513 s)

@[reducible] noncomputable def ec53842_526_1_7060 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6639 s (ec53842_526_1_6573 b inst)

@[reducible] noncomputable def ec53842_526_1_7093 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6685 s (ec53842_526_1_6646 b inst)

@[reducible] noncomputable def ec53842_526_1_7096 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6833 s p (ec53842_526_1_6475 s)

@[reducible] noncomputable def ec53842_526_1_7112 :
    Nat → (b : Type) → Fintype b → Real → Prop :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_16 (ec53842_526_1_7060 s b inst)

@[reducible] noncomputable def ec53842_526_1_7148 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6855 s B (ec53842_526_1_6586 s)

@[reducible] noncomputable def ec53842_526_1_7153 :
    Nat → Nat.Primes → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6759 s p (ec53842_526_1_6725 s)

@[reducible] noncomputable def ec53842_526_1_7155 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6688 b inst (ec53842_526_1_6792 s)

@[reducible] noncomputable def ec53842_526_1_7159 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7046 s b inst (ec53842_526_1_2410 s)

@[reducible] noncomputable def ec53842_526_1_7187 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_140 (ec53842_526_1_7153 s p)

@[reducible] noncomputable def ec53842_526_1_7192 :
    Nat → (b : Type) → Fintype b → Real → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_634 (ec53842_526_1_7159 s b inst)

@[reducible] noncomputable def ec53842_526_1_7200 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_473 (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)

@[reducible] noncomputable def ec53842_526_1_7207 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6685 s (ec53842_526_1_6816 b inst)

@[reducible] noncomputable def ec53842_526_1_7219 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6833 s p (ec53842_526_1_6747 s)

@[reducible] noncomputable def ec53842_526_1_7235 :
    Nat → Nat.Primes → Real → Prop :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_16 (ec53842_526_1_7187 s p)

@[reducible] noncomputable def ec53842_526_1_7241 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ Real.log (ec53842_526_1_7187 s p)

@[reducible] noncomputable def ec53842_526_1_7247 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6825 s (ec53842_526_1_6761 s p)

@[reducible] noncomputable def ec53842_526_1_7249 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6857 s (ec53842_526_1_6802 s B)

@[reducible] noncomputable def ec53842_526_1_7259 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_138 (ec53842_526_1_7187 s p)

@[reducible] noncomputable def ec53842_526_1_7278 :
    Nat → Nat.Primes → Real → Prop :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_16 (ec53842_526_1_7241 s p)

@[reducible] noncomputable def ec53842_526_1_7289 :
    Nat → Real → Real → Prop :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_16 (ec53842_526_1_7249 s B)

@[reducible] noncomputable def ec53842_526_1_7344 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6833 s p (ec53842_526_1_6914 s)

@[reducible] noncomputable def ec53842_526_1_7401 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6653 s (ec53842_526_1_7148 s B)

@[reducible] noncomputable def ec53842_526_1_7461 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_383 (ec53842_526_1_7401 s B)

@[reducible] noncomputable def ec53842_526_1_7483 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6702 s (ec53842_526_1_7249 s B)

@[reducible] noncomputable def ec53842_526_1_7494 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_6736 s B (ec53842_526_1_7241 s p)

@[reducible] noncomputable def ec53842_526_1_7506 :
    Nat → Real → Real → Prop :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_16 (ec53842_526_1_7483 s B)

@[reducible] noncomputable def ec53842_526_1_7515 :
    Nat → Nat.Primes → Real → Real → Prop :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_16 (ec53842_526_1_7494 s p B)

@[reducible] noncomputable def ec53842_526_1_7557 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7461 s B (ec53842_526_1_6486 s B)

@[reducible] noncomputable def ec53842_526_1_7566 :
    Nat → Real → Real → Prop :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_16 (ec53842_526_1_7557 s B)

@[reducible] noncomputable def ec53842_526_1_7573 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7048 s p (ec53842_526_1_7187 s p)

@[reducible] noncomputable def ec53842_526_1_7589 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_473 (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)

@[reducible] noncomputable def ec53842_526_1_7590 :
    Nat → Nat.Primes → Real → Prop :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_16 (ec53842_526_1_7573 s p)

@[reducible] noncomputable def ec53842_526_1_7625 :
    Nat → Nat.Primes → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7192 s b inst (ec53842_526_1_7187 s p)

@[reducible] noncomputable def ec53842_526_1_7639 :
    Nat → Nat.Primes → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_473 (ec53842_526_1_7159 s b inst) (ec53842_526_1_7259 s p)

@[reducible] noncomputable def ec53842_526_1_7641 :
    Nat → Nat.Primes → (b : Type) → Fintype b → Real → Prop :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_16 (ec53842_526_1_7625 s p b inst)

@[reducible] noncomputable def ec53842_526_1_10060 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6802 s B

@[reducible] noncomputable def ec53842_526_1_11041 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7401 s B

@[reducible] noncomputable def ec53842_526_1_11046 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6486 s B

@[reducible] noncomputable def ec53842_526_1_11048 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7557 s B

@[reducible] noncomputable def ec53842_526_1_11049 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6750 s B

@[reducible] noncomputable def ec53842_526_1_11056 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11049 s B

@[reducible] noncomputable def ec53842_526_1_11072 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11048 s B

@[reducible] noncomputable def ec53842_526_1_11076 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11046 s B

@[reducible] noncomputable def ec53842_526_1_11077 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11041 s B

@[reducible] noncomputable def ec53842_526_1_11103 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6981 s b inst

@[reducible] noncomputable def ec53842_526_1_11107 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7053 s b inst

@[reducible] noncomputable def ec53842_526_1_11183 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7187 s p

@[reducible] noncomputable def ec53842_526_1_11217 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7060 s b inst

@[reducible] noncomputable def ec53842_526_1_11259 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6890 s B

@[reducible] noncomputable def ec53842_526_1_11260 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7249 s B

@[reducible] noncomputable def ec53842_526_1_11270 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6844 s B

@[reducible] noncomputable def ec53842_526_1_11275 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7187 s p

@[reducible] noncomputable def ec53842_526_1_11277 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7219 s p

@[reducible] noncomputable def ec53842_526_1_11296 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6996 s p

@[reducible] noncomputable def ec53842_526_1_11297 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6764 s p

@[reducible] noncomputable def ec53842_526_1_11298 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7589 s p

@[reducible] noncomputable def ec53842_526_1_11308 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7483 s B

@[reducible] noncomputable def ec53842_526_1_11310 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7200 s B

@[reducible] noncomputable def ec53842_526_1_11311 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7249 s B

@[reducible] noncomputable def ec53842_526_1_11328 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6802 s B

@[reducible] noncomputable def ec53842_526_1_11329 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6486 s B

@[reducible] noncomputable def ec53842_526_1_11350 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_7494 s p B

@[reducible] noncomputable def ec53842_526_1_11358 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11329 s B

@[reducible] noncomputable def ec53842_526_1_11362 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11328 s B

@[reducible] noncomputable def ec53842_526_1_11373 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11350 s p B

@[reducible] noncomputable def ec53842_526_1_11407 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7159 s b inst

@[reducible] noncomputable def ec53842_526_1_11410 :
    Nat → Nat.Primes → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7639 s p b inst

namespace Engine

@[reducible] noncomputable def ec53842_1252_1_0 :
    Nat → Prop :=
  fun (p : Nat) ↦ Nat.Prime p

@[reducible] noncomputable def ec53842_1252_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec53842_1252_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1919))

@[reducible] noncomputable def ec53842_1252_1_5 :
    [self : OfNat Real (nat_lit 2)] → Real :=
  @OfNat.ofNat Real (nat_lit 2)

@[reducible] noncomputable def ec53842_1252_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 29899))

@[reducible] noncomputable def ec53842_1252_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 990999))

@[reducible] noncomputable def ec53842_1252_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 249999))

@[reducible] noncomputable def ec53842_1252_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6999))

@[reducible] noncomputable def ec53842_1252_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 11258999068426239))

@[reducible] noncomputable def ec53842_1252_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767))

@[reducible] noncomputable def ec53842_1252_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec53842_1252_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4501125726207999999))

@[reducible] noncomputable def ec53842_1252_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 524287999974))

@[reducible] noncomputable def ec53842_1252_1_33 :
    Real → Real → Real :=
  @Max.max Real Real.instMax

@[reducible] noncomputable def ec53842_1252_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 14))

@[reducible] noncomputable def ec53842_1252_1_36 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 720895))

@[reducible] noncomputable def ec53842_1252_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3145727))

@[reducible] noncomputable def ec53842_1252_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 819199))

@[reducible] noncomputable def ec53842_1252_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec53842_1252_1_42 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4503599627370495))

@[reducible] noncomputable def ec53842_1252_1_43 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 639))

@[reducible] noncomputable def ec53842_1252_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 89))

@[reducible] noncomputable def ec53842_1252_1_45 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 240844799))

@[reducible] noncomputable def ec53842_1252_1_46 :
    Nat → Nat → Prop :=
  @LE.le Nat instLENat

@[reducible] noncomputable def ec53842_1252_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1791999))

@[reducible] noncomputable def ec53842_1252_1_48 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 74448895))

@[reducible] noncomputable def ec53842_1252_1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 47244640255))

@[reducible] noncomputable def ec53842_1252_1_50 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6868172799))

@[reducible] noncomputable def ec53842_1252_1_51 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383999999))

@[reducible] noncomputable def ec53842_1252_1_53 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec53842_1252_1_54 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 327684))

@[reducible] noncomputable def ec53842_1252_1_57 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 78643198))

@[reducible] noncomputable def ec53842_1252_1_60 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 106954751999871))

@[reducible] noncomputable def ec53842_1252_1_61 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1089999))

@[reducible] noncomputable def ec53842_1252_1_64 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 262143))

@[reducible] noncomputable def ec53842_1252_1_65 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5734799))

@[reducible] noncomputable def ec53842_1252_1_67 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8191999))

@[reducible] noncomputable def ec53842_1252_1_70 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10133099161583615))

theorem ec53842_1252_1_71 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), Finite ι :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ @Finite.of_fintype ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_73 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4222124650659839999))

@[reducible] noncomputable def ec53842_1252_1_80 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

@[reducible] noncomputable def ec53842_1252_1_81 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26214399))

@[reducible] noncomputable def ec53842_1252_1_86 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 34))

@[reducible] noncomputable def ec53842_1252_1_88 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 458751999))

@[reducible] noncomputable def ec53842_1252_1_93 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 20971071))

@[reducible] noncomputable def ec53842_1252_1_96 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 327679))

@[reducible] noncomputable def ec53842_1252_1_98 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6755399441055743))

@[reducible] noncomputable def ec53842_1252_1_100 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 85899345919))

@[reducible] noncomputable def ec53842_1252_1_104 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec53842_1252_1_107 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4479))

@[reducible] noncomputable def ec53842_1252_1_109 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 599999))

@[reducible] noncomputable def ec53842_1252_1_112 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 64424509439999))

@[reducible] noncomputable def ec53842_1252_1_116 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 343597383679))

@[reducible] noncomputable def ec53842_1252_1_117 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 302231454903657293414399999929))

@[reducible] noncomputable def ec53842_1252_1_118 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2250673913778405375))

@[reducible] noncomputable def ec53842_1252_1_124 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2621439))

@[reducible] noncomputable def ec53842_1252_1_125 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 163199))

@[reducible] noncomputable def ec53842_1252_1_127 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99999))

@[reducible] noncomputable def ec53842_1252_1_131 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1310719))

@[reducible] noncomputable def ec53842_1252_1_137 :
    Real → Real :=
  @Neg.neg Real Real.instNeg

@[reducible] noncomputable def ec53842_1252_1_138 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 233499391999))

@[reducible] noncomputable def ec53842_1252_1_142 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 17179869183))

@[reducible] noncomputable def ec53842_1252_1_143 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 744488959999))

@[reducible] noncomputable def ec53842_1252_1_146 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec53842_1252_1_148 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 699))

@[reducible] noncomputable def ec53842_1252_1_151 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5242879))

@[reducible] noncomputable def ec53842_1252_1_152 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 399))

@[reducible] noncomputable def ec53842_1252_1_153 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 858993459199))

@[reducible] noncomputable def ec53842_1252_1_154 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 268251955199))

@[reducible] noncomputable def ec53842_1252_1_156 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2949114))

@[reducible] noncomputable def ec53842_1252_1_158 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2989999))

@[reducible] noncomputable def ec53842_1252_1_160 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 36700159))

@[reducible] noncomputable def ec53842_1252_1_161 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec53842_1252_1_162 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10879))

@[reducible] noncomputable def ec53842_1252_1_164 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2147483647))

@[reducible] noncomputable def ec53842_1252_1_165 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 119))

@[reducible] noncomputable def ec53842_1252_1_173 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18022399999))

@[reducible] noncomputable def ec53842_1252_1_174 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 442721857769029238783))

@[reducible] noncomputable def ec53842_1252_1_175 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5902958103587056517119))

@[reducible] noncomputable def ec53842_1252_1_176 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 786431))

@[reducible] noncomputable def ec53842_1252_1_178 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 34359738366361599))

@[reducible] noncomputable def ec53842_1252_1_179 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec53842_1252_1_180 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999))

@[reducible] noncomputable def ec53842_1252_1_184 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec53842_1252_1_185 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3758094745599))

@[reducible] noncomputable def ec53842_1252_1_188 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 489999))

@[reducible] noncomputable def ec53842_1252_1_190 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 417791999))

@[reducible] noncomputable def ec53842_1252_1_191 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2097087))

@[reducible] noncomputable def ec53842_1252_1_192 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 56294995342131199))

@[reducible] noncomputable def ec53842_1252_1_194 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383999))

@[reducible] noncomputable def ec53842_1252_1_197 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255824))

@[reducible] noncomputable def ec53842_1252_1_198 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4293792890879999))

@[reducible] noncomputable def ec53842_1252_1_199 :
    (ι : Type) → Fintype ι → Nat :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ @Fintype.card ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_206 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131891199))

@[reducible] noncomputable def ec53842_1252_1_207 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 249))

@[reducible] noncomputable def ec53842_1252_1_213 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10))

@[reducible] noncomputable def ec53842_1252_1_214 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 135106862921208037375))

@[reducible] noncomputable def ec53842_1252_1_216 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1374389534719))

@[reducible] noncomputable def ec53842_1252_1_218 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 449999))

@[reducible] noncomputable def ec53842_1252_1_220 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 524287999999))

@[reducible] noncomputable def ec53842_1252_1_221 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5499))

@[reducible] noncomputable def ec53842_1252_1_222 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec53842_1252_1_227 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 68681727))

@[reducible] noncomputable def ec53842_1252_1_229 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 171798691839))

@[reducible] noncomputable def ec53842_1252_1_230 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 940799))

@[reducible] noncomputable def ec53842_1252_1_234 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 29491199999))

@[reducible] noncomputable def ec53842_1252_1_236 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8))

@[reducible] noncomputable def ec53842_1252_1_238 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 524287))

@[reducible] noncomputable def ec53842_1252_1_239 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec53842_1252_1_242 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 180388626431999999))

@[reducible] noncomputable def ec53842_1252_1_246 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799))

@[reducible] noncomputable def ec53842_1252_1_247 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 68681727999999))

@[reducible] noncomputable def ec53842_1252_1_248 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec53842_1252_1_249 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32768))

@[reducible] noncomputable def ec53842_1252_1_250 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 45035996273704959))

@[reducible] noncomputable def ec53842_1252_1_251 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 91750399))

@[reducible] noncomputable def ec53842_1252_1_254 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19))

@[reducible] noncomputable def ec53842_1252_1_256 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 17240334807334911999999))

@[reducible] noncomputable def ec53842_1252_1_259 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 104799))

@[reducible] noncomputable def ec53842_1252_1_260 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 67553994410557439))

@[reducible] noncomputable def ec53842_1252_1_261 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec53842_1252_1_269 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 11821949021847551999999))

@[reducible] noncomputable def ec53842_1252_1_271 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 68719476735))

@[reducible] noncomputable def ec53842_1252_1_272 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 83031114314949025726016048218101514239))

@[reducible] noncomputable def ec53842_1252_1_278 :
    Filter Nat :=
  @Filter.atTop Nat Nat.instPreorder

@[reducible] noncomputable def ec53842_1252_1_280 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 544016618826583128145919999929))

@[reducible] noncomputable def ec53842_1252_1_281 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 633825300083891554708230059238359039))

@[reducible] noncomputable def ec53842_1252_1_282 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec53842_1252_1_286 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec53842_1252_1_287 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec53842_1252_1_289 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1291960694173859839999))

@[reducible] noncomputable def ec53842_1252_1_290 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4899))

@[reducible] noncomputable def ec53842_1252_1_291 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec53842_1252_1_292 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638369998))

@[reducible] noncomputable def ec53842_1252_1_294 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1724033480733491199))

@[reducible] noncomputable def ec53842_1252_1_295 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 638474899))

@[reducible] noncomputable def ec53842_1252_1_296 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6012954214399))

@[reducible] noncomputable def ec53842_1252_1_297 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 90071992547409919))

@[reducible] noncomputable def ec53842_1252_1_300 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1399))

@[reducible] noncomputable def ec53842_1252_1_301 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1125899906842623))

@[reducible] noncomputable def ec53842_1252_1_303 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 159))

@[reducible] noncomputable def ec53842_1252_1_304 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607999889))

@[reducible] noncomputable def ec53842_1252_1_307 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32112639999))

@[reducible] noncomputable def ec53842_1252_1_308 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec53842_1252_1_309 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

@[reducible] noncomputable def ec53842_1252_1_310 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1494999))

@[reducible] noncomputable def ec53842_1252_1_311 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec53842_1252_1_317 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 294910))

@[reducible] noncomputable def ec53842_1252_1_320 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 899999))

@[reducible] noncomputable def ec53842_1252_1_321 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2936012799871))

@[reducible] noncomputable def ec53842_1252_1_325 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat Real (nat_lit 2) :=
  @instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast

@[reducible] noncomputable def ec53842_1252_1_338 :
    Nat → Real :=
  fun (C : Nat) ↦ ec53842_1252_1_239 C

@[reducible] noncomputable def ec53842_1252_1_343 :
    Nat → Real :=
  fun (S : Nat) ↦ ec53842_1252_1_239 S

@[reducible] noncomputable def ec53842_1252_1_344 :
    Nat → Real :=
  fun (c : Nat) ↦ ec53842_1252_1_239 c

@[reducible] noncomputable def ec53842_1252_1_354 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec53842_1252_1_355 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec53842_1252_1_379 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec53842_1252_1_384 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 12000) (instOfNatNat (nat_lit 12000))

@[reducible] noncomputable def ec53842_1252_1_386 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))

@[reducible] noncomputable def ec53842_1252_1_426 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 30001) (instOfNatNat (nat_lit 30001))

@[reducible] noncomputable def ec53842_1252_1_452 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec53842_1252_1_456 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 90) (instOfNatNat (nat_lit 90))

@[reducible] noncomputable def ec53842_1252_1_457 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def ec53842_1252_1_478 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20000) (instOfNatNat (nat_lit 20000))

@[reducible] noncomputable def ec53842_1252_1_482 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec53842_1252_1_496 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec53842_1252_1_499 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 25000) (instOfNatNat (nat_lit 25000))

@[reducible] noncomputable def ec53842_1252_1_503 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec53842_1252_1_507 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 30000) (instOfNatNat (nat_lit 30000))

@[reducible] noncomputable def ec53842_1252_1_513 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec53842_1252_1_533 :
    @Subtype Nat ec53842_1252_1_0 → Nat :=
  @Subtype.val Nat ec53842_1252_1_0

@[reducible] noncomputable def ec53842_1252_1_536 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec53842_1252_1_537 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 11000) (instOfNatNat (nat_lit 11000))

@[reducible] noncomputable def ec53842_1252_1_558 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_239 (ec53842_1252_1_199 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_561 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec53842_1252_1_576 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec53842_1252_1_689 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec53842_1252_1_782 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec53842_1252_1_800 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec53842_1252_1_825 :
    Nat → Nat → Nat :=
  @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)

@[reducible] noncomputable def ec53842_1252_1_874 :
    Real :=
  ec53842_1252_1_239 ec53842_1252_1_452

@[reducible] noncomputable def ec53842_1252_1_886 :
    Real :=
  ec53842_1252_1_239 ec53842_1252_1_513

@[reducible] noncomputable def ec53842_1252_1_888 :
    Real :=
  @ec53842_1252_1_5 (@ec53842_1252_1_325 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec53842_1252_1_923 :
    Real :=
  ec53842_1252_1_239 ec53842_1252_1_482

@[reducible] noncomputable def ec53842_1252_1_927 :
    Real :=
  ec53842_1252_1_239 ec53842_1252_1_503

@[reducible] noncomputable def ec53842_1252_1_981 :
    Nat → Prop :=
  ec53842_1252_1_46 ec53842_1252_1_513

@[reducible] noncomputable def ec53842_1252_1_1098 :
    Real → Nat :=
  @Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing)

@[reducible] noncomputable def ec53842_1252_1_1280 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec53842_1252_1_1456 :
    Nat → Real → Real :=
  fun (c : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_344 c)

@[reducible] noncomputable def ec53842_1252_1_1796 :
    Nat → Nat :=
  ec53842_1252_1_689 ec53842_1252_1_452

@[reducible] noncomputable def ec53842_1252_1_1801 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec53842_1252_1_1814 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec53842_1252_1_2027 :
    (ι : Type) → Fintype ι → Real → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_782 (ec53842_1252_1_558 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_2145 :
    Real → Real :=
  ec53842_1252_1_800 ec53842_1252_1_888

@[reducible] noncomputable def ec53842_1252_1_2368 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_2027 ι ec_h0 (ec53842_1252_1_338 C)

@[reducible] noncomputable def ec53842_1252_1_2398 :
    Nat → Nat :=
  ec53842_1252_1_1814 ec53842_1252_1_513

@[reducible] noncomputable def ec53842_1252_1_2526 :
    Nat → Real :=
  fun (c : Nat) ↦ ec53842_1252_1_1456 c ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_2622 :
    Real :=
  @ec53842_1252_1_5 (@ec53842_1252_1_325 (@Nat.instAtLeastTwoHAddOfNat ec53842_1252_1_503 (@Nat.instNeZeroSucc ec53842_1252_1_482)))

@[reducible] noncomputable def ec53842_1252_1_2667 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_2027 ι ec_h0 ec53842_1252_1_561

@[reducible] noncomputable def ec53842_1252_1_2738 :
    Nat → Real :=
  ec53842_1252_1_1801 ec53842_1252_1_886

@[reducible] noncomputable def ec53842_1252_1_11713 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_1252_1_1814 s ec53842_1252_1_478

@[reducible] noncomputable def ec53842_1252_1_11723 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_1252_1_1814 s ec53842_1252_1_457

@[reducible] noncomputable def ec53842_1252_1_11727 :
    Nat → Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_1801 (ec53842_1252_1_239 s)

@[reducible] noncomputable def ec53842_1252_1_11731 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_2667 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11741 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_1252_1_1814 s ec53842_1252_1_386

@[reducible] noncomputable def ec53842_1252_1_11744 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_1252_1_1814 s ec53842_1252_1_379

@[reducible] noncomputable def ec53842_1252_1_11746 :
    (ι : Type) → Fintype ι → Real → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_2027 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11750 :
    Nat → Real → Real :=
  fun (d : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_239 d)

@[reducible] noncomputable def ec53842_1252_1_11754 :
    Nat → Nat :=
  fun (d : Nat) ↦ ec53842_1252_1_825 d ec53842_1252_1_503

@[reducible] noncomputable def ec53842_1252_1_11760 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_558 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11765 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_1252_1_1814 s ec53842_1252_1_537

@[reducible] noncomputable def ec53842_1252_1_11778 :
    Nat → Nat :=
  fun (d : Nat) ↦ ec53842_1252_1_825 d ec53842_1252_1_513

@[reducible] noncomputable def ec53842_1252_1_11782 :
    Nat → Nat → Nat :=
  fun (C d : Nat) ↦ ec53842_1252_1_825 d C

@[reducible] noncomputable def ec53842_1252_1_11790 :
    (ι : Type) → Fintype ι → Nat :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_199 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11817 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_1252_1_2398 (ec53842_1252_1_11765 s)

@[reducible] noncomputable def ec53842_1252_1_11823 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_1252_1_2398 (ec53842_1252_1_11741 s)

@[reducible] noncomputable def ec53842_1252_1_11825 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_379

@[reducible] noncomputable def ec53842_1252_1_11827 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_2738 (ec53842_1252_1_11765 s)

@[reducible] noncomputable def ec53842_1252_1_11832 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11741 s)

@[reducible] noncomputable def ec53842_1252_1_11835 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11765 s)

@[reducible] noncomputable def ec53842_1252_1_11838 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11723 s)

@[reducible] noncomputable def ec53842_1252_1_11840 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11713 s)

@[reducible] noncomputable def ec53842_1252_1_11845 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_496

@[reducible] noncomputable def ec53842_1252_1_11855 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_478

@[reducible] noncomputable def ec53842_1252_1_11859 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_2738 (ec53842_1252_1_11741 s)

@[reducible] noncomputable def ec53842_1252_1_11860 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11782 C d)

@[reducible] noncomputable def ec53842_1252_1_11868 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_536

@[reducible] noncomputable def ec53842_1252_1_11871 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_1252_1_2398 (ec53842_1252_1_11723 s)

@[reducible] noncomputable def ec53842_1252_1_11872 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_426

@[reducible] noncomputable def ec53842_1252_1_11873 :
    Nat → Real :=
  fun (d : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11778 d)

@[reducible] noncomputable def ec53842_1252_1_11881 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_456

@[reducible] noncomputable def ec53842_1252_1_11882 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_2368 ι ec_h0 C

@[reducible] noncomputable def ec53842_1252_1_11886 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_499

@[reducible] noncomputable def ec53842_1252_1_11887 :
    Nat → Real :=
  fun (d : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11754 d)

@[reducible] noncomputable def ec53842_1252_1_11892 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_1252_1_2398 (ec53842_1252_1_11744 s)

@[reducible] noncomputable def ec53842_1252_1_11894 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_384

@[reducible] noncomputable def ec53842_1252_1_11902 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_2738 (ec53842_1252_1_11723 s)

@[reducible] noncomputable def ec53842_1252_1_11907 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_537

@[reducible] noncomputable def ec53842_1252_1_11908 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11744 s)

@[reducible] noncomputable def ec53842_1252_1_11912 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_2738 (ec53842_1252_1_11744 s)

@[reducible] noncomputable def ec53842_1252_1_11914 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_457

@[reducible] noncomputable def ec53842_1252_1_11920 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_452

@[reducible] noncomputable def ec53842_1252_1_11921 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_354

@[reducible] noncomputable def ec53842_1252_1_11923 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_507

@[reducible] noncomputable def ec53842_1252_1_11924 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11727 s ec53842_1252_1_386

@[reducible] noncomputable def ec53842_1252_1_11948 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11871 s)

@[reducible] noncomputable def ec53842_1252_1_11953 :
    Nat → Nat → Prop :=
  fun (s : Nat) ↦ ec53842_1252_1_46 (ec53842_1252_1_11823 s)

@[reducible] noncomputable def ec53842_1252_1_11955 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_11838 s)

@[reducible] noncomputable def ec53842_1252_1_11960 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_11908 s)

@[reducible] noncomputable def ec53842_1252_1_11962 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_1252_1_11868 s)

@[reducible] noncomputable def ec53842_1252_1_11970 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_1252_1_11923 s)

@[reducible] noncomputable def ec53842_1252_1_11976 :
    Nat → Nat → Nat → Nat :=
  fun (C c d : Nat) ↦ ec53842_1252_1_825 (ec53842_1252_1_11782 C d) c

@[reducible] noncomputable def ec53842_1252_1_11987 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_137 (ec53842_1252_1_11845 s)

@[reducible] noncomputable def ec53842_1252_1_11994 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_11832 s)

@[reducible] noncomputable def ec53842_1252_1_11998 :
    Nat → Nat → Nat :=
  fun (k d : Nat) ↦ ec53842_1252_1_1814 (ec53842_1252_1_11778 d) k

@[reducible] noncomputable def ec53842_1252_1_11999 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_11746 ι ec_h0 (ec53842_1252_1_239 d)

@[reducible] noncomputable def ec53842_1252_1_12000 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_782 (ec53842_1252_1_239 s) (ec53842_1252_1_239 s)

@[reducible] noncomputable def ec53842_1252_1_12004 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_11835 s)

@[reducible] noncomputable def ec53842_1252_1_12007 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_11827 s)

@[reducible] noncomputable def ec53842_1252_1_12015 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_11840 s)

@[reducible] noncomputable def ec53842_1252_1_12021 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_1252_1_11886 s)

@[reducible] noncomputable def ec53842_1252_1_12025 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11817 s)

@[reducible] noncomputable def ec53842_1252_1_12029 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11823 s)

@[reducible] noncomputable def ec53842_1252_1_12032 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_1252_1_11881 s)

@[reducible] noncomputable def ec53842_1252_1_12039 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11892 s)

@[reducible] noncomputable def ec53842_1252_1_12045 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_1252_1_11921 s)

@[reducible] noncomputable def ec53842_1252_1_12074 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11960 s ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_12077 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11998 k d)

@[reducible] noncomputable def ec53842_1252_1_12085 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_11970 s)

@[reducible] noncomputable def ec53842_1252_1_12096 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_11912 s) ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_12097 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11955 s ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_12101 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_12045 s)

@[reducible] noncomputable def ec53842_1252_1_12106 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.log (ec53842_1252_1_12025 s)

@[reducible] noncomputable def ec53842_1252_1_12107 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_161 (ec53842_1252_1_12032 s)

@[reducible] noncomputable def ec53842_1252_1_12116 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_1801 (ec53842_1252_1_11873 d) k

@[reducible] noncomputable def ec53842_1252_1_12118 :
    Nat → Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_1801 (ec53842_1252_1_12039 s)

@[reducible] noncomputable def ec53842_1252_1_12123 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.exp (ec53842_1252_1_11987 s)

@[reducible] noncomputable def ec53842_1252_1_12139 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12004 s ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_12144 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_12025 s)

@[reducible] noncomputable def ec53842_1252_1_12145 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_12021 s)

@[reducible] noncomputable def ec53842_1252_1_12154 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_12029 s)

@[reducible] noncomputable def ec53842_1252_1_12160 :
    Nat → Nat :=
  fun (s : Nat) ↦ ec53842_1252_1_825 (ec53842_1252_1_11871 s) ec53842_1252_1_503

@[reducible] noncomputable def ec53842_1252_1_12164 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12015 s ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_12178 :
    Nat → Real :=
  fun (s : Nat) ↦ Real.log (ec53842_1252_1_12029 s)

@[reducible] noncomputable def ec53842_1252_1_12183 :
    Nat → Nat → Nat → Real :=
  fun (C c d : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_11976 C c d)

@[reducible] noncomputable def ec53842_1252_1_12185 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12007 s ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_12187 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_161 (ec53842_1252_1_12029 s)

@[reducible] noncomputable def ec53842_1252_1_12201 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_12039 s)

@[reducible] noncomputable def ec53842_1252_1_12204 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_161 (ec53842_1252_1_11962 s)

@[reducible] noncomputable def ec53842_1252_1_12205 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_11750 d (ec53842_1252_1_11731 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_12213 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_11994 s ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_12241 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12201 s ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_12248 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12145 s ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_12255 :
    (ι : Type) → Fintype ι → Nat → Nat :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1814 (ec53842_1252_1_11754 d) (ec53842_1252_1_11790 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_12275 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12118 s ec53842_1252_1_536

@[reducible] noncomputable def ec53842_1252_1_12279 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12118 s ec53842_1252_1_355

@[reducible] noncomputable def ec53842_1252_1_12295 :
    Nat → Real → Prop :=
  fun (s : Nat) ↦ ec53842_1252_1_261 (ec53842_1252_1_12187 s)

@[reducible] noncomputable def ec53842_1252_1_12298 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C d : Nat) ↦ ec53842_1252_1_11750 d (ec53842_1252_1_11882 ι ec_h0 C)

@[reducible] noncomputable def ec53842_1252_1_12322 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_12160 s)

@[reducible] noncomputable def ec53842_1252_1_12329 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12144 s ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_12353 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_11750 d (ec53842_1252_1_11999 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12355 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1801 (ec53842_1252_1_11887 d) (ec53842_1252_1_11790 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_12373 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_12275 s)

@[reducible] noncomputable def ec53842_1252_1_12389 :
    Nat → Nat → Real :=
  fun (c s : Nat) ↦ ec53842_1252_1_1456 c (ec53842_1252_1_12178 s)

@[reducible] noncomputable def ec53842_1252_1_12416 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_12279 s)

@[reducible] noncomputable def ec53842_1252_1_12418 :
    Nat → Nat → Real :=
  fun (c s : Nat) ↦ ec53842_1252_1_1456 c (ec53842_1252_1_12106 s)

@[reducible] noncomputable def ec53842_1252_1_12440 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_12255 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12445 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_12322 s)

@[reducible] noncomputable def ec53842_1252_1_12496 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12445 s ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_12508 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12007 s (ec53842_1252_1_11827 s)

@[reducible] noncomputable def ec53842_1252_1_12546 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_825 (ec53842_1252_1_11976 C c d) (ec53842_1252_1_11790 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_12613 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_239 (ec53842_1252_1_12546 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_12683 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_12508 s)

@[reducible] noncomputable def ec53842_1252_1_12750 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c s : Nat) ↦ ec53842_1252_1_11746 ι ec_h0 (ec53842_1252_1_12418 c s)

@[reducible] noncomputable def ec53842_1252_1_12756 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c s : Nat) ↦ ec53842_1252_1_11746 ι ec_h0 (ec53842_1252_1_12389 c s)

@[reducible] noncomputable def ec53842_1252_1_12771 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12007 s (ec53842_1252_1_12185 s)

@[reducible] noncomputable def ec53842_1252_1_12834 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12007 s (ec53842_1252_1_12322 s)

@[reducible] noncomputable def ec53842_1252_1_12935 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_800 (ec53842_1252_1_12834 s)

@[reducible] noncomputable def ec53842_1252_1_13029 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c d s : Nat) ↦ ec53842_1252_1_11750 d (ec53842_1252_1_12750 ι ec_h0 c s)

@[reducible] noncomputable def ec53842_1252_1_13054 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_1252_1_12007 s (ec53842_1252_1_12496 s)

@[reducible] noncomputable def ec53842_1252_1_13095 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c d s : Nat) ↦ ec53842_1252_1_11750 d (ec53842_1252_1_12756 ι ec_h0 c s)

@[reducible] noncomputable def ec53842_1252_1_13126 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c d s : Nat) ↦ ec53842_1252_1_261 (ec53842_1252_1_13095 ι ec_h0 c d s)

@[reducible] noncomputable def ec53842_1252_1_13158 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c d s : Nat) ↦ ec53842_1252_1_261 (ec53842_1252_1_13029 ι ec_h0 c d s)

@[reducible] noncomputable def ec53842_1252_1_18514 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12116 k d

@[reducible] noncomputable def ec53842_1252_1_18517 :
    Nat → Nat → Real :=
  fun (k d : Nat) ↦ ec53842_1252_1_12077 k d

@[reducible] noncomputable def ec53842_1252_1_18885 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12613 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_18978 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18885 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_19056 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18885 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_19203 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ ec53842_1252_1_11860 C d

@[reducible] noncomputable def ec53842_1252_1_19211 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11760 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_19219 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_11882 ι ec_h0 C

@[reducible] noncomputable def ec53842_1252_1_19232 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C d : Nat) ↦ ec53842_1252_1_12298 ι ec_h0 C d

@[reducible] noncomputable def ec53842_1252_1_19279 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ ec53842_1252_1_11860 C d

@[reducible] noncomputable def ec53842_1252_1_19326 :
    Nat → Nat → Real :=
  fun (C d : Nat) ↦ ec53842_1252_1_11860 C d

@[reducible] noncomputable def ec53842_1252_1_19327 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11760 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_19356 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_11999 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_19359 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12353 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_19418 :
    Nat → Nat → Real :=
  fun (c s : Nat) ↦ ec53842_1252_1_12389 c s

@[reducible] noncomputable def ec53842_1252_1_19420 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c s : Nat) ↦ ec53842_1252_1_12756 ι ec_h0 c s

@[reducible] noncomputable def ec53842_1252_1_19421 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c d s : Nat) ↦ ec53842_1252_1_13095 ι ec_h0 c d s

@[reducible] noncomputable def ec53842_1252_1_19461 :
    Nat → Nat → Real :=
  fun (c s : Nat) ↦ ec53842_1252_1_12418 c s

@[reducible] noncomputable def ec53842_1252_1_19464 :
    (ι : Type) → Fintype ι → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c s : Nat) ↦ ec53842_1252_1_12750 ι ec_h0 c s

@[reducible] noncomputable def ec53842_1252_1_19465 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c d s : Nat) ↦ ec53842_1252_1_13029 ι ec_h0 c d s

@[reducible] noncomputable def ec53842_1252_1_19520 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11731 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_19522 :
    (ι : Type) → Fintype ι → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11760 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_19576 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12205 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_19607 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12353 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_19610 :
    (ι : Type) → Fintype ι → Nat → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_11999 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_19682 :
    (ι : Type) → Fintype ι → Real → Real :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11746 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_19703 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12085 s B

@[reducible] noncomputable def ec53842_1252_1_19712 :
    Nat.Primes → Nat → Nat :=
  fun (p : Nat.Primes) ↦ ec53842_1252_1_1814 (ec53842_1252_1_533 p)

@[reducible] noncomputable def ec53842_1252_1_19734 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12145 s B

@[reducible] noncomputable def ec53842_1252_1_19737 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ ec53842_1252_1_239 (ec53842_1252_1_533 p)

@[reducible] noncomputable def ec53842_1252_1_19769 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1280 (ec53842_1252_1_19703 s B)

@[reducible] noncomputable def ec53842_1252_1_19775 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_2145 (ec53842_1252_1_19703 s B)

@[reducible] noncomputable def ec53842_1252_1_19783 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_800 (ec53842_1252_1_19703 s B)

@[reducible] noncomputable def ec53842_1252_1_19787 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ Real.exp (ec53842_1252_1_19734 s B)

@[reducible] noncomputable def ec53842_1252_1_19813 :
    Nat → Nat.Primes → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19712 p (ec53842_1252_1_11713 s)

@[reducible] noncomputable def ec53842_1252_1_19827 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12416 s (ec53842_1252_1_19734 s B)

@[reducible] noncomputable def ec53842_1252_1_19882 :
    Nat → Nat.Primes → Nat → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_689 (ec53842_1252_1_19813 s p)

@[reducible] noncomputable def ec53842_1252_1_19883 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_239 (ec53842_1252_1_19813 s p)

@[reducible] noncomputable def ec53842_1252_1_19899 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19783 s B (ec53842_1252_1_12107 s)

@[reducible] noncomputable def ec53842_1252_1_19903 :
    Nat → Real → Real → Prop :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_261 (ec53842_1252_1_19827 s B)

@[reducible] noncomputable def ec53842_1252_1_19905 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Real → Prop :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c d s : Nat) ↦ ec53842_1252_1_13126 ι ec_h0 c d s

@[reducible] noncomputable def ec53842_1252_1_19906 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19783 s B (ec53842_1252_1_12204 s)

@[reducible] noncomputable def ec53842_1252_1_19907 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19769 s B (ec53842_1252_1_12032 s)

@[reducible] noncomputable def ec53842_1252_1_19911 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1801 (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)

@[reducible] noncomputable def ec53842_1252_1_19914 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19769 s B (ec53842_1252_1_11962 s)

@[reducible] noncomputable def ec53842_1252_1_19915 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12373 s (ec53842_1252_1_19775 s B)

@[reducible] noncomputable def ec53842_1252_1_19921 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_800 (ec53842_1252_1_19883 s p)

@[reducible] noncomputable def ec53842_1252_1_19922 :
    Nat → Real → Nat :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1098 (ec53842_1252_1_19914 s B)

@[reducible] noncomputable def ec53842_1252_1_19938 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_800 (ec53842_1252_1_19911 s p)

@[reducible] noncomputable def ec53842_1252_1_19946 :
    Nat → Real → Real → Prop :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_261 (ec53842_1252_1_19915 s B)

@[reducible] noncomputable def ec53842_1252_1_19952 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19938 s p ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_19953 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_239 (ec53842_1252_1_19922 s B)

@[reducible] noncomputable def ec53842_1252_1_19968 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_33 (ec53842_1252_1_19914 s B) ec53842_1252_1_561

@[reducible] noncomputable def ec53842_1252_1_19978 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19921 s p ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_19986 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19938 s p ec53842_1252_1_927

@[reducible] noncomputable def ec53842_1252_1_19988 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12101 s (ec53842_1252_1_19907 s B)

@[reducible] noncomputable def ec53842_1252_1_19996 :
    Nat → Nat.Primes → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19882 s p (ec53842_1252_1_12160 s)

@[reducible] noncomputable def ec53842_1252_1_19999 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12445 s (ec53842_1252_1_19911 s p)

@[reducible] noncomputable def ec53842_1252_1_20002 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12935 s (ec53842_1252_1_19911 s p)

@[reducible] noncomputable def ec53842_1252_1_20022 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19938 s p (ec53842_1252_1_11902 s)

@[reducible] noncomputable def ec53842_1252_1_20025 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_239 (ec53842_1252_1_19996 s p)

@[reducible] noncomputable def ec53842_1252_1_20028 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19921 s p (ec53842_1252_1_12322 s)

@[reducible] noncomputable def ec53842_1252_1_20035 :
    Nat → Real → Real → Prop :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_261 (ec53842_1252_1_19988 s B)

@[reducible] noncomputable def ec53842_1252_1_20039 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19938 s p (ec53842_1252_1_11948 s)

@[reducible] noncomputable def ec53842_1252_1_20040 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19921 s p (ec53842_1252_1_12496 s)

@[reducible] noncomputable def ec53842_1252_1_20041 :
    Nat → Nat.Primes → Nat → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_689 (ec53842_1252_1_19996 s p)

@[reducible] noncomputable def ec53842_1252_1_20053 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12144 s (ec53842_1252_1_19953 s B)

@[reducible] noncomputable def ec53842_1252_1_20059 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12445 s (ec53842_1252_1_19952 s p)

@[reducible] noncomputable def ec53842_1252_1_20067 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_800 (ec53842_1252_1_20028 s p)

@[reducible] noncomputable def ec53842_1252_1_20075 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12154 s (ec53842_1252_1_19953 s B)

@[reducible] noncomputable def ec53842_1252_1_20076 :
    Nat → Nat → Real → Real :=
  fun (c s : Nat) (B : Real) ↦ ec53842_1252_1_1456 c (ec53842_1252_1_19953 s B)

@[reducible] noncomputable def ec53842_1252_1_20082 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_800 (ec53842_1252_1_20025 s p)

@[reducible] noncomputable def ec53842_1252_1_20088 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20082 s p ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_20090 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12007 s (ec53842_1252_1_20028 s p)

@[reducible] noncomputable def ec53842_1252_1_20102 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12683 s (ec53842_1252_1_20028 s p)

@[reducible] noncomputable def ec53842_1252_1_20107 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12144 s (ec53842_1252_1_20028 s p)

@[reducible] noncomputable def ec53842_1252_1_20111 :
    Nat → Nat.Primes → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20041 s p (ec53842_1252_1_11817 s)

@[reducible] noncomputable def ec53842_1252_1_20112 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12144 s (ec53842_1252_1_20040 s p)

@[reducible] noncomputable def ec53842_1252_1_20116 :
    Nat → Nat → Real → Real → Real :=
  fun (c s : Nat) (B : Real) ↦ ec53842_1252_1_800 (ec53842_1252_1_20076 c s B)

@[reducible] noncomputable def ec53842_1252_1_20117 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12007 s (ec53842_1252_1_20040 s p)

@[reducible] noncomputable def ec53842_1252_1_20126 :
    Nat → Nat.Primes → Nat → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_689 (ec53842_1252_1_20111 s p)

@[reducible] noncomputable def ec53842_1252_1_20129 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20082 s p (ec53842_1252_1_12025 s)

@[reducible] noncomputable def ec53842_1252_1_20130 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20067 s p (ec53842_1252_1_11827 s)

@[reducible] noncomputable def ec53842_1252_1_20143 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_239 (ec53842_1252_1_20111 s p)

@[reducible] noncomputable def ec53842_1252_1_20144 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20082 s p (ec53842_1252_1_12185 s)

@[reducible] noncomputable def ec53842_1252_1_20147 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20082 s p (ec53842_1252_1_12771 s)

@[reducible] noncomputable def ec53842_1252_1_20158 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20082 s p (ec53842_1252_1_12329 s)

@[reducible] noncomputable def ec53842_1252_1_20159 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20082 s p (ec53842_1252_1_11827 s)

@[reducible] noncomputable def ec53842_1252_1_20170 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_800 (ec53842_1252_1_20129 s p)

@[reducible] noncomputable def ec53842_1252_1_20173 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_800 (ec53842_1252_1_20143 s p)

@[reducible] noncomputable def ec53842_1252_1_20178 :
    Nat → Nat.Primes → Real → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_800 (ec53842_1252_1_20159 s p)

@[reducible] noncomputable def ec53842_1252_1_20180 :
    Nat → Nat.Primes → Nat → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1801 (ec53842_1252_1_20129 s p)

@[reducible] noncomputable def ec53842_1252_1_20184 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12007 s (ec53842_1252_1_20088 s p)

@[reducible] noncomputable def ec53842_1252_1_20189 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12144 s (ec53842_1252_1_20088 s p)

@[reducible] noncomputable def ec53842_1252_1_20197 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20180 s p c

@[reducible] noncomputable def ec53842_1252_1_20205 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12144 s (ec53842_1252_1_20144 s p)

@[reducible] noncomputable def ec53842_1252_1_20213 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20173 s p ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_20214 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12144 s (ec53842_1252_1_20129 s p)

@[reducible] noncomputable def ec53842_1252_1_20216 :
    Nat → Nat.Primes → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20126 s p (ec53842_1252_1_11817 s)

@[reducible] noncomputable def ec53842_1252_1_20218 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20170 s p (ec53842_1252_1_12025 s)

@[reducible] noncomputable def ec53842_1252_1_20219 :
    Nat → Nat.Primes → Nat → Nat :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1814 (ec53842_1252_1_20216 s p)

@[reducible] noncomputable def ec53842_1252_1_20225 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20173 s p (ec53842_1252_1_12025 s)

@[reducible] noncomputable def ec53842_1252_1_20227 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12144 s (ec53842_1252_1_20184 s p)

@[reducible] noncomputable def ec53842_1252_1_20229 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12007 s (ec53842_1252_1_20184 s p)

@[reducible] noncomputable def ec53842_1252_1_20237 :
    Nat → Nat → Nat.Primes → Real → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_800 (ec53842_1252_1_20197 c s p)

@[reducible] noncomputable def ec53842_1252_1_20240 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20170 s p (ec53842_1252_1_11827 s)

@[reducible] noncomputable def ec53842_1252_1_20241 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12144 s (ec53842_1252_1_20189 s p)

@[reducible] noncomputable def ec53842_1252_1_20244 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20178 s p (ec53842_1252_1_11827 s)

@[reducible] noncomputable def ec53842_1252_1_20246 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20173 s p (ec53842_1252_1_12329 s)

@[reducible] noncomputable def ec53842_1252_1_20249 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_239 (ec53842_1252_1_20216 s p)

@[reducible] noncomputable def ec53842_1252_1_20263 :
    Nat → Nat → Nat.Primes → Nat :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20219 s p c

@[reducible] noncomputable def ec53842_1252_1_20268 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ Real.log (ec53842_1252_1_20218 s p)

@[reducible] noncomputable def ec53842_1252_1_20282 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1801 (ec53842_1252_1_20249 s p) c

@[reducible] noncomputable def ec53842_1252_1_20290 :
    Nat → Nat → Nat.Primes → Nat → Prop :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_46 (ec53842_1252_1_20263 c s p)

@[reducible] noncomputable def ec53842_1252_1_20296 :
    Nat → Nat → Nat.Primes → Real :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_239 (ec53842_1252_1_20263 c s p)

@[reducible] noncomputable def ec53842_1252_1_20387 :
    Nat → Nat → Nat.Primes → Real → Real :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20237 c s p (ec53842_1252_1_19953 s B)

@[reducible] noncomputable def ec53842_1252_1_20398 :
    Nat → Nat → Nat.Primes → Real → Real → Prop :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_261 (ec53842_1252_1_20387 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20455 :
    Nat → Nat → Nat.Primes → Real → Real :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20116 c s B (ec53842_1252_1_20268 s p)

@[reducible] noncomputable def ec53842_1252_1_20468 :
    Nat → Nat → Nat.Primes → Real → Real → Prop :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_261 (ec53842_1252_1_20455 c s p B)

@[reducible] noncomputable def ec53842_1252_1_22925 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19986 s p

@[reducible] noncomputable def ec53842_1252_1_22927 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20059 s p

@[reducible] noncomputable def ec53842_1252_1_22928 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20028 s p

@[reducible] noncomputable def ec53842_1252_1_22929 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19952 s p

@[reducible] noncomputable def ec53842_1252_1_22940 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20022 s p

@[reducible] noncomputable def ec53842_1252_1_22948 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20025 s p

@[reducible] noncomputable def ec53842_1252_1_22972 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19911 s p

@[reducible] noncomputable def ec53842_1252_1_22974 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_19999 s p

@[reducible] noncomputable def ec53842_1252_1_22982 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20039 s p

@[reducible] noncomputable def ec53842_1252_1_23460 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19988 s B

@[reducible] noncomputable def ec53842_1252_1_23464 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20075 s B

@[reducible] noncomputable def ec53842_1252_1_23551 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19827 s B

@[reducible] noncomputable def ec53842_1252_1_23577 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20053 s B

@[reducible] noncomputable def ec53842_1252_1_23583 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19915 s B

@[reducible] noncomputable def ec53842_1252_1_23614 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19827 s B

@[reducible] noncomputable def ec53842_1252_1_23615 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19953 s B

@[reducible] noncomputable def ec53842_1252_1_23639 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20129 s p

@[reducible] noncomputable def ec53842_1252_1_23642 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20040 s p

@[reducible] noncomputable def ec53842_1252_1_23644 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20028 s p

@[reducible] noncomputable def ec53842_1252_1_23645 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20159 s p

@[reducible] noncomputable def ec53842_1252_1_23647 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20090 s p

@[reducible] noncomputable def ec53842_1252_1_23649 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20184 s p

@[reducible] noncomputable def ec53842_1252_1_23657 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20002 s p

@[reducible] noncomputable def ec53842_1252_1_23676 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20025 s p

@[reducible] noncomputable def ec53842_1252_1_23680 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20117 s p

@[reducible] noncomputable def ec53842_1252_1_23731 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19703 s B

@[reducible] noncomputable def ec53842_1252_1_23753 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19775 s B

@[reducible] noncomputable def ec53842_1252_1_23876 :
    Nat → Nat → Real → Real :=
  fun (c s : Nat) (B : Real) ↦ ec53842_1252_1_20076 c s B

@[reducible] noncomputable def ec53842_1252_1_23882 :
    Nat → Nat → Nat.Primes → Real → Real :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20455 c s p B

@[reducible] noncomputable def ec53842_1252_1_23915 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19953 s B

@[reducible] noncomputable def ec53842_1252_1_23946 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19968 s B

@[reducible] noncomputable def ec53842_1252_1_23963 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19734 s B

@[reducible] noncomputable def ec53842_1252_1_24032 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23963 s B

@[reducible] noncomputable def ec53842_1252_1_24035 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23946 s B

@[reducible] noncomputable def ec53842_1252_1_24038 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23915 s B

@[reducible] noncomputable def ec53842_1252_1_24085 :
    Nat → Real → Real :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23963 s B

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

open Matrix MvPolynomial Arith
open Real (exp log)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-! ## Trace vector -/

/-! ## Qualitative stability -/

variable {K : IntermediateField ℚ ℂ}

abbrev ent (g : GL ι ℂ) : ι × ι → ℂ := fun i => g.val i.1 i.2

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
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)

@[reducible] noncomputable def ec99905_771_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359))

@[reducible] noncomputable def ec99905_771_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_1511_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767999))

@[reducible] noncomputable def ec99905_1511_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_1511_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_1511_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_1801_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_1801_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec99905_1801_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_1801_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_1892_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 699))

@[reducible] noncomputable def ec99905_2041_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec99905_2041_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_2041_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1572863))

@[reducible] noncomputable def ec99905_2041_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 379))

@[reducible] noncomputable def ec99905_2041_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_2041_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_2041_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 786431))

@[reducible] noncomputable def ec99905_2041_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 230399))

@[reducible] noncomputable def ec99905_2041_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec99905_2041_1_36 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19))

@[reducible] noncomputable def ec99905_2545_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec99905_2639_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec99905_2639_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276774))

@[reducible] noncomputable def ec99905_2639_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_2639_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec99905_2639_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_2639_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_3645_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1803885215742))

@[reducible] noncomputable def ec99905_3645_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_3645_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5119))

@[reducible] noncomputable def ec99905_3645_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_3645_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_3645_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_3645_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec99905_3645_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127499))

@[reducible] noncomputable def ec99905_5177_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec99905_5177_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131070999))

@[reducible] noncomputable def ec99905_5177_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999))

@[reducible] noncomputable def ec99905_5177_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_5177_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49849))

@[reducible] noncomputable def ec99905_5177_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec99905_5177_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec99905_5981_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec99905_5981_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_6225_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_6225_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999))

@[reducible] noncomputable def ec99905_6225_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_6225_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655358999))

@[reducible] noncomputable def ec99905_6225_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359999))

@[reducible] noncomputable def ec99905_6225_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec99905_6761_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19))

@[reducible] noncomputable def ec99905_6761_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec99905_6761_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_7019_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec99905_7019_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599))

@[reducible] noncomputable def ec99905_7019_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

/-! ## Rank losses -/

@[reducible] noncomputable def ec99905_8209_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1174))

@[reducible] noncomputable def ec99905_8209_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_8209_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 471859199))

@[reducible] noncomputable def ec99905_8209_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_8209_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1843199))

@[reducible] noncomputable def ec99905_8209_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 39))

@[reducible] noncomputable def ec99905_8209_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1399))

@[reducible] noncomputable def ec99905_8209_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1199))

@[reducible] noncomputable def ec99905_8209_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4799))

@[reducible] noncomputable def ec99905_8209_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_8209_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec99905_8209_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec99905_8209_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_8209_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5))

@[reducible] noncomputable def ec99905_8209_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec99905_8209_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

/-! ## Precision costs at the sample scale -/

@[reducible] noncomputable def ec99905_8566_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 524287999))

@[reducible] noncomputable def ec99905_8566_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec99905_8828_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 393215999))

@[reducible] noncomputable def ec99905_8828_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767999))

@[reducible] noncomputable def ec99905_8828_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 56623103))

@[reducible] noncomputable def ec99905_8828_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_8828_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 11))

@[reducible] noncomputable def ec99905_8828_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_8828_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 294911999))

@[reducible] noncomputable def ec99905_8828_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec99905_8828_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec99905_8828_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3932159))

@[reducible] noncomputable def ec99905_8828_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1310719))

@[reducible] noncomputable def ec99905_8828_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec99905_9030_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 13421772799999))

@[reducible] noncomputable def ec99905_9030_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 204799))

@[reducible] noncomputable def ec99905_9030_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec99905_9176_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_9176_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 393215999))

@[reducible] noncomputable def ec99905_9176_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_9176_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec99905_9416_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 39))

@[reducible] noncomputable def ec99905_9416_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec99905_9416_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_9416_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec99905_9416_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_9416_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec99905_9416_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191))

@[reducible] noncomputable def ec99905_9416_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19))

@[reducible] noncomputable def ec99905_9416_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec99905_9416_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4789))

@[reducible] noncomputable def ec99905_9642_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607999))

@[reducible] noncomputable def ec99905_9642_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec99905_9724_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16777215974399))

@[reducible] noncomputable def ec99905_9724_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255999))

@[reducible] noncomputable def ec99905_9724_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec99905_9818_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 989))

@[reducible] noncomputable def ec99905_9818_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 64880639999))

/-! ## Terminal compilation -/

@[reducible] noncomputable def ec99905_10398_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec99905_10398_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_10398_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19999))

@[reducible] noncomputable def ec99905_10398_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_10398_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19899))

@[reducible] noncomputable def ec99905_10398_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1226))

@[reducible] noncomputable def ec99905_10398_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 601599))

@[reducible] noncomputable def ec99905_10398_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec99905_10398_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1990068))

@[reducible] noncomputable def ec99905_10398_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec99905_10398_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec99905_10398_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_10398_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 319))

@[reducible] noncomputable def ec99905_10398_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5))

@[reducible] noncomputable def ec99905_10398_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 614399))

@[reducible] noncomputable def ec99905_10398_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec99905_10578_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_10578_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2457599))

@[reducible] noncomputable def ec99905_11045_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The good execution

At a good specialization the gate implements (possibly after changes
of basis, rank and small errors, and using a subset of the samples) a
well-conditioned demonstration, so is not down.

In the amplified variant the sample grid need not be well-conditioned
enough relative to the *ideal execution* precision. Instead we go
through the *localized* machine at much higher precision to clean the
labels and change the grid. Only then do we use the ideal execution,
at the new samples.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)

section Demo

@[reducible] noncomputable def ec12990_1245_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 589823999))

@[reducible] noncomputable def ec12990_1245_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8))

@[reducible] noncomputable def ec12990_1337_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 102399))

@[reducible] noncomputable def ec12990_1337_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6710886387199))

@[reducible] noncomputable def ec12990_1337_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec12990_1786_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec12990_1786_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767999))

@[reducible] noncomputable def ec12990_1786_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_1786_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2799))

@[reducible] noncomputable def ec12990_1786_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 294911999))

@[reducible] noncomputable def ec12990_1786_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec12990_1786_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec12990_1786_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 294911998))

@[reducible] noncomputable def ec12990_1786_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127999))

@[reducible] noncomputable def ec12990_1786_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999))

@[reducible] noncomputable def ec12990_1786_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359999))

@[reducible] noncomputable def ec12990_1786_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359998))

@[reducible] noncomputable def ec12990_2713_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 98999))

@[reducible] noncomputable def ec12990_2713_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_2713_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec12990_2713_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599999))

@[reducible] noncomputable def ec12990_2713_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599))

@[reducible] noncomputable def ec12990_2713_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_2713_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 97999))

@[reducible] noncomputable def ec12990_2713_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec12990_2713_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec12990_2926_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec12990_2926_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec12990_2926_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_2926_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_2926_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 299))

@[reducible] noncomputable def ec12990_3722_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383999))

@[reducible] noncomputable def ec12990_3722_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383))

@[reducible] noncomputable def ec12990_3847_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3244031999899))

@[reducible] noncomputable def ec12990_3847_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec12990_3847_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49499))

end Demo

/-! ## Amplification -/

variable {F U : ℝ}

@[reducible] noncomputable def ec12990_5829_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_5829_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 23))

@[reducible] noncomputable def ec12990_5829_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 79))

@[reducible] noncomputable def ec12990_5829_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3735551))

@[reducible] noncomputable def ec12990_5829_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_5829_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 299))

@[reducible] noncomputable def ec12990_5829_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 11206655))

@[reducible] noncomputable def ec12990_6413_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_6413_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359999))

@[reducible] noncomputable def ec12990_6584_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 248))

@[reducible] noncomputable def ec12990_6844_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_6844_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1999))

@[reducible] noncomputable def ec12990_6844_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2621439999))

@[reducible] noncomputable def ec12990_6844_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767999))

@[reducible] noncomputable def ec12990_6844_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_7183_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec12990_7330_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_7330_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1999))

@[reducible] noncomputable def ec12990_7330_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_7543_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 115199))

@[reducible] noncomputable def ec12990_7543_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec12990_7543_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7549747187199))

@[reducible] noncomputable def ec12990_7844_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131071))

@[reducible] noncomputable def ec12990_7844_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767999))

@[reducible] noncomputable def ec12990_7844_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607999))

@[reducible] noncomputable def ec12990_7844_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec12990_7844_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_7844_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7864319))

@[reducible] noncomputable def ec12990_7844_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec12990_7844_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec12990_7844_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_7844_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec12990_7844_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2999))

@[reducible] noncomputable def ec12990_7844_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1769471999))

@[reducible] noncomputable def ec12990_7844_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5999))

@[reducible] noncomputable def ec12990_7844_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec12990_7844_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3932159))

@[reducible] noncomputable def ec12990_8035_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599999))

@[reducible] noncomputable def ec12990_8035_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_8766_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_8766_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359999))

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Steps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open Arith

variable {t r : ℝ}
  {K : Type}
  [NormedField K]
  [CharZero K]

@[reducible] noncomputable def ec48820_1754_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8388607999))

@[reducible] noncomputable def ec48820_1754_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec48820_2358_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec48820_2358_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec48820_2358_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18))

@[reducible] noncomputable def ec48820_2358_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec48820_2358_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec48820_2358_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height, transfer, and paying for all collapse steps

Charge the unit specializations by a single normalized weight: 1 at
archimedean places, plus the height charges of moves and samples
divided by their respective bounds. Places of very high weight
can be thrown out. This is useful because in estimating a trail's
total precision we charge only for the instruction sizes in the
*first* machine.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open Arith

variable {t r : ℝ}

@[reducible] noncomputable def ec23643_5585_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec23643_5585_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec23643_5585_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec23643_5955_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 996))

@[reducible] noncomputable def ec23643_6442_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131071999))

@[reducible] noncomputable def ec23643_6442_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec23643_6659_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec23643_6659_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec23643_6659_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec23643_6659_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec23643_6659_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 349))

@[reducible] noncomputable def ec23643_7481_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec23643_7481_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec23643_7481_1_9 :
    Real → Real :=
  @Neg.neg Real Real.instNeg

@[reducible] noncomputable def ec23643_7481_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec23643_7481_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 399))

@[reducible] noncomputable def ec23643_7481_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec23643_7481_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec23643_7481_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 349))

@[reducible] noncomputable def ec23643_7481_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec23643_7481_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec23643_7481_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec23643_7481_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec23643_7481_1_37 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec23643_7481_1_50 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_7481_1_55 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec23643_7481_1_94 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec23643_7481_1_121 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec23643_7481_1_171 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23643_7481_1_26 (@Nat.instNeZeroSucc ec23643_7481_1_36)))

@[reducible] noncomputable def ec23643_7481_1_176 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23643_7481_1_36 (@Nat.instNeZeroSucc ec23643_7481_1_37)))

@[reducible] noncomputable def ec23643_7481_1_179 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23643_7481_1_37 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec23643_7481_1_197 :
    Real :=
  ec23643_7481_1_0 ec23643_7481_1_171

@[reducible] noncomputable def ec23643_7481_1_198 :
    Real :=
  ec23643_7481_1_0 ec23643_7481_1_179

@[reducible] noncomputable def ec23643_8471_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec23643_8471_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279))

@[reducible] noncomputable def ec23643_8471_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec23643_8471_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec23643_8471_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec23643_8471_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec23643_8471_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec23643_8471_1_44 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec23643_8471_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_8471_1_57 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec23643_8471_1_275 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23643_8471_1_44 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec23643_8471_1_276 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23643_8471_1_26 (@Nat.instNeZeroSucc ec23643_8471_1_44)))

@[reducible] noncomputable def ec23643_8471_1_295 :
    Real :=
  @Inv.inv Real Real.instInv ec23643_8471_1_275

/-! ## The mobile obstruction -/

@[reducible] noncomputable def ec23643_11235_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec23643_11235_1_2 :
    [self : OfNat Real (nat_lit 2)] → Real :=
  @OfNat.ofNat Real (nat_lit 2)

@[reducible] noncomputable def ec23643_11235_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec23643_11235_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec23643_11235_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec23643_11235_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551615))

@[reducible] noncomputable def ec23643_11235_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec23643_11235_1_24 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec23643_11235_1_27 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat Real (nat_lit 2) :=
  @instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast

@[reducible] noncomputable def ec23643_11235_1_29 :
    Nat → Real :=
  fun (d : Nat) ↦ ec23643_11235_1_24 d

@[reducible] noncomputable def ec23643_11235_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec23643_11235_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec23643_11235_1_61 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec23643_11235_1_63 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_11235_1_76 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec23643_11235_1_83 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec23643_11235_1_291 :
    Nat → Real :=
  fun (d : Nat) ↦ ec23643_11235_1_83 (ec23643_11235_1_29 d) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_351 :
    Nat → Real → Real :=
  fun (d : Nat) ↦ ec23643_11235_1_76 (ec23643_11235_1_291 d)

@[reducible] noncomputable def ec23643_11235_1_411 :
    Nat → Real :=
  fun (d : Nat) ↦ ec23643_11235_1_351 d ec23643_11235_1_63

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_PadicLogarithms_Log_Approximation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approaching one by balanced powers

Any nonzero Cp element has a positive power that, rebalanced by a
power of p, lies as close as desired to one. By density and the
ultra inequality, it suffices to treat elements of finite extensions,
where the claim follows from compactness of the shell of norms from
one to p.
-/

namespace PadicComplex
namespace LogTheory

/-- Approximation by balanced powers. -/
@[expose] def Approximation (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (x : K), x ≠ 0 →
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : K) ^ z - 1‖ < r

end LogTheory

end PadicComplex
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Compound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

/- Begin excerpt. -/

section

open Set (powersetCard)

variable {m n p R S : Type*} {k l : ℕ}

namespace OAI.NumberTheory.Transcendence

/-- Fixed enumeration, as an equivalence with the subtype. -/
def enumSubEquiv (I : powersetCard m k) : Fin k ≃ (I.val : Finset m) :=
  Fintype.equivOfCardEq (by simp)

/-- Fixed enumeration. -/
def enumSub (I : powersetCard m k) : Fin k ↪ m :=
  (enumSubEquiv I).toEmbedding.trans (Function.Embedding.subtype _)

@[simp]
theorem coe_enumSubEquiv (I : powersetCard m k) (i : Fin k) :
    (enumSubEquiv I i : m) = enumSub I i :=
  rfl

@[to_additive]
theorem prod_enumSub {M : Type*} [CommMonoid M] (I : powersetCard m k) (f : m → M) :
    ∏ i, f (enumSub I i) = ∏ x ∈ I.val, f x := by
  exact ((enumSubEquiv I).prod_comp (fun x => f x.val)).trans (Finset.prod_coe_sort _ _)

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_TaylorShift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binomial translation of holomorphic Taylor coefficients
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence

open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℂ → E} {x y : ℂ} {r : ℝ}

/-- Normalized derivative. -/
def tcoeff (f : ℂ → E) (x : ℂ) (n : ℕ) :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n f x

open Filter Topology

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_Scale
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scale book for the modular tensor-network diagonal

One centralized parameter hierarchy. Towers and all budgets are natural
numbers. We are free to take `T` arbitrarily large. A compression will take
`T` rounds; `B i` denotes `2^(i*T)`; `L` is log number of processors;
`N` is number of processors; `n` is slots per cable. Typically a bound
polynomial in `n` is written as a `B` budget with an index somewhat larger
than `peak`, while a "low-degree" polynomial bound in `L` loses very
little on the `peak` scale. The parameters have extreme slack.

Even when using very large *concrete* budget indices in Lean we intend
*symbolic* manipulations (e.g. `B_add`). In particular avoid explicit
`x ^ d` for concrete huge `d`!
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Top index of interest (cable volume). -/
def peak : ℕ := 10^1000

/-- Exponent budget to gain by sparsification. -/
def gap : ℕ := 10^900

/-- A faraway constant; convenience for generic order-of-growth estimates. -/
def horizon : ℕ := 10^5000

structure Scale where
  T : ℕ
  B : ℕ → ℕ
  B_eq (i) : B i = 2^(i*T)
  far : ℕ
  far_large : horizon ≤ far
  T_large : far < T
  T_small : T ^ far < B 1

namespace Scale

variable (s : Scale)

abbrev n := s.B peak
abbrev L := s.B 1000000
def N := 2 ^ s.L
abbrev pid := Fin s.L → Bool
abbrev Input := s.pid → Bool
abbrev D := s.N ^ 2

theorem horizon_lt_T : horizon < s.T :=
  s.far_large.trans_lt s.T_large

theorem T_pos : 0 < s.T := Nat.zero_le _ |>.trans_lt s.T_large

theorem B_zero : s.B 0 = 1 := by rw [s.B_eq, Nat.zero_mul, Nat.pow_zero]

theorem B_one : s.B 1 = 2^s.T := by rw [s.B_eq, Nat.one_mul]

theorem B_pos (i : ℕ) : 0 < s.B i := s.B_eq i ▸ Nat.pow_pos (by decide)


theorem B_add (i j : ℕ) : s.B (i+j) = s.B i * s.B j := by
  rw [s.B_eq, s.B_eq i, s.B_eq j, Nat.add_mul, Nat.pow_add]

theorem B_mul (i j : ℕ) : s.B (i*j) = s.B i ^ j := by
  rw [s.B_eq, s.B_eq i, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm j s.T, ← Nat.mul_assoc]

theorem B_strictMono : StrictMono s.B := by
  intro i j h
  rw [s.B_eq i, s.B_eq j]
  exact Nat.pow_lt_pow_right (by decide) ((Nat.mul_lt_mul_right s.T_pos).mpr h)

theorem B_mono : Monotone s.B := s.B_strictMono.monotone

theorem n_pos : 0 < s.n := s.B_pos _

theorem N_pos : 0 < s.N := Nat.pow_pos (by decide)

theorem B_far_lt_N : s.B s.far < s.N := by
  rw [s.B_eq]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    s.far * s.T < s.B 1 * s.B 1 := by
      have ht : s.T < s.B 1 := s.B_one ▸ Nat.lt_two_pow_self
      exact (Nat.mul_le_mul_right s.T s.T_large.le).trans_lt (Nat.mul_self_lt_mul_self ht)
    _ ≤ s.L := by rw [← s.B_add]; exact s.B_mono (by decide)

end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_BoundCore
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Lemmas for the `diag_bound` tactic. Internal use only.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

structure G where
  n : ℕ
  b : ℕ
  t : ℕ
  c : ℕ
deriving BEq, Repr, Inhabited

@[expose]
def dom (a b : G) : Bool :=
  decide (a.c = 0 ∧ b.c > 0 ∨
    b.c > 0 ∧ (
      a.n < b.n ∧ a.b < horizon ∧ a.t < horizon ∧ a.c ≤ horizon ∨
      a.n = b.n ∧ (
        a.b < b.b ∧ a.t < horizon ∧ a.c ≤ horizon ∨
        a.b = b.b ∧ (
          a.t < b.t ∧ a.c ≤ horizon ∨
          a.t = b.t ∧ a.c < b.c))))

noncomputable section

variable (s : Scale)

/-- The monomial denoted by a grade. Irreducible, to prevent attempts
to evaluate enormous powers during definitional equality checks. -/
opaque evalBundle : {f : G → ℕ // ∀ g, f g = g.c * s.T^g.t * s.B g.b * s.N^g.n} :=
  ⟨_, fun _ => rfl⟩

def v (g : G) : ℕ := (evalBundle s).val g

theorem v_eq (g : G) : v s g = g.c * s.T^g.t * s.B g.b * s.N^g.n :=
  (evalBundle s).property g

theorem jump {x y z i j : ℕ} (h : x < z) (hy : 0 < y) (hij : i < j) :
    x * z^i < y * z^j := by
  have hz : 0 < z := Nat.zero_le _ |>.trans_lt h
  calc
    _ < z * z^i := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hz)
    _ = z^(i+1) := (pow_succ' ..).symm
    _ ≤ z^j := Nat.pow_le_pow_right hz hij
    _ ≤ _ := Nat.le_mul_of_pos_left _ hy

theorem jumpB {x y i j : ℕ} (h : x < s.B 1) (hy : 0 < y) (hij : i < j) :
    x * s.B i < y * s.B j := by
  convert jump h hy hij using 1 <;> first | (with_reducible_and_instances rfl) | (rw [← s.B_mul, Nat.one_mul])

theorem auxT {t c : ℕ} (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t < s.B 1 := by
  have h := jump (hc.trans_lt s.horizon_lt_T) (Nat.zero_lt_one) (ht.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.T_small

theorem auxN {t c b : ℕ} (hb : b < horizon) (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t * s.B b < s.N := by
  have h := jumpB s (auxT s ht hc) (Nat.zero_lt_one) (hb.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.B_far_lt_N

theorem lt_of_dom (a b : G) (h : dom a b = true) : v s a < v s b := by
  rw [v_eq, v_eq]
  have hbn : 0 < s.N ^ b.n := Nat.pow_pos s.N_pos
  have hbb : 0 < s.B b.b := s.B_pos _
  have hbt : 0 < s.T ^ b.t := Nat.pow_pos s.T_pos
  simp only [dom, decide_eq_true_eq] at h
  rcases h with ⟨hac,hbc⟩ | ⟨hbc,h⟩
  · rw [hac, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hbn
  rcases h with ⟨hn,hb,ht,hc⟩ | ⟨hn,h⟩
  · exact jump (auxN s hb ht hc) (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hn
  rw [hn]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbn
  rcases h with ⟨hb,ht,hc⟩ | ⟨hb,h⟩
  · exact jumpB s (auxT s ht hc) (Nat.mul_pos hbc hbt) hb
  rw [hb]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbb
  rcases h with ⟨ht,hc⟩ | ⟨ht,hc⟩
  · exact jump (hc.trans_lt s.horizon_lt_T) hbc ht
  rw [ht]
  exact Nat.mul_lt_mul_of_pos_right hc hbt

theorem v_lit (c : ℕ) : c = v s ⟨0,0,0,c⟩ := by simp [v_eq, s.B_zero]
theorem v_T : s.T = v s ⟨0,0,1,1⟩ := by simp [v_eq, s.B_zero]
theorem v_B (b : ℕ) : s.B b = v s ⟨0,b,0,1⟩ := by simp [v_eq]

@[expose] def G.mul (a b : G) : G :=
  ⟨a.n + b.n, a.b + b.b, a.t + b.t, a.c * b.c⟩

theorem v_mul (a b : G) : v s (a.mul b) = v s a * v s b := by
  simp only [v_eq, G.mul, s.B_add, Nat.pow_add]
  ac_rfl

@[expose] def G.pow (a : G) (k : ℕ) : G :=
  ⟨a.n * k, a.b * k, a.t * k, a.c ^ k⟩

theorem v_pow (a : G) (k : ℕ) : v s (a.pow k) = v s a ^ k := by
  simp only [v_eq, G.pow, s.B_mul, Nat.pow_mul, Nat.mul_pow]

@[expose] def G.coef (a : G) (c : ℕ) : G :=
  ⟨a.n,a.b,a.t,c⟩

theorem v_add (a : G) (p q : ℕ) :
    v s (a.coef (p+q)) = v s (a.coef p) + v s (a.coef q) := by
  simp only [v_eq, G.coef, Nat.add_mul]

@[expose] def R (up : Bool) (x y : ℕ) : Prop :=
  cond up (x ≤ y) (y ≤ x)

theorem R_of_eq (up : Bool) (x y : ℕ) (h : x = y) : R up x y := by
  cases up
  · exact Nat.le_of_eq h.symm
  · exact Nat.le_of_eq h

theorem R_trans (up : Bool) (x y z : ℕ) (h : R up x y) (h' : R up y z) : R up x z := by
  cases up
  · exact Nat.le_trans h' h
  · exact Nat.le_trans h h'

theorem R_mul (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (v s a)) (h' : R up y (v s b)) :
    R up (x*y) (v s (a.mul b)) := by
  rw [v_mul]
  cases up <;> exact Nat.mul_le_mul h h'

theorem R_pow (up : Bool) (x k : ℕ) (a : G)
    (h : R up x (v s a)) : R up (x^k) (v s (a.pow k)) := by
  rw [v_pow]
  cases up <;> exact Nat.pow_le_pow_left h _

theorem R_add (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (v s (a.coef p))) (h' : R up y (v s (a.coef q))) :
    R up (x+y) (v s (a.coef (p+q))) := by
  rw [v_add]
  cases up <;> exact Nat.add_le_add h h'

theorem R_two (up : Bool) (x y : ℕ) (h : R up x y) : R up (2^x) (2^y) := by
  cases up <;> exact Nat.pow_le_pow_right (by decide) h

theorem L_mul (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (2^(v s (a.coef p)))) (h' : R up y (2^(v s (a.coef q)))) :
    R up (x*y) (2^(v s (a.coef (p+q)))) := by
  rw [v_add, Nat.pow_add]
  cases up <;> exact Nat.mul_le_mul h h'

theorem L_pow (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (2^(v s a))) (h' : R up y (v s b)) :
    R up (x^y) (2^(v s (a.mul b))) := by
  rw [v_mul, Nat.pow_mul]
  have pos : 0 < 2^v s a := Nat.pow_pos (by decide)
  cases up
  · exact Nat.le_trans (Nat.pow_le_pow_right pos h') (Nat.pow_le_pow_left h _)
  · exact Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right pos h')

/-- Upper log estimate for a sum, with a common grade bound for both summands. -/
theorem L_add (x y p : ℕ) (h : x ≤ 2^p) (h' : y ≤ 2^p) : x+y ≤ 2^(p+1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add h h'

theorem L_N : s.N = 2^(v s ⟨0,1000000,0,1⟩) := by
  rw [← v_B]
  rfl

theorem L_B (b : ℕ) : s.B b = 2^(v s ⟨0,0,1,b⟩) := by
  simp [v_eq,s.B_zero]; exact s.B_eq b

theorem L_lit_lo (x z : ℕ)
    (h : decide (2^z ≤ x) = true) : 2^(v s ⟨0,0,0,z⟩) ≤ x := by
  rw [← v_lit]
  exact of_decide_eq_true h

theorem L_lit_hi (x z : ℕ)
    (h : decide (x ≤ 2^z) = true) : x ≤ 2^(v s ⟨0,0,0,z⟩) := by
  rw [← v_lit]
  exact of_decide_eq_true h

theorem two_lt {a b : ℕ} : a < b → 2^a < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide)

end
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_Near
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar approximation modulo even integers

For the two-phase numerical diagonal in the crossing obstruction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Closeness modulo 2 with given absolute error. -/
def Near (ε x y : ℝ) : Prop :=
  ∃ z : ℤ, |x - y - 2*z| ≤ ε

def err (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹

@[simp] theorem err_zero : err 0 = 1 := by simp [err]

namespace Near

variable {ε δ x y z : ℝ}

@[symm] theorem symm (h : Near ε x y) : Near ε y x := by
  obtain ⟨i,hi⟩ := h
  refine ⟨-i, ?_⟩
  rw [Int.cast_neg, show y-x-2* -(i:ℝ) = -(x-y-2*i) by linarith, abs_neg]
  exact hi

end Near

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_Clip
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clipping a product of numerical expansions

Each factor has an exact expansion in short integer terms times powers
of two; exponents near or outside two cutoffs will be exceptional.
We need the exceptional factors to be sparse.

* Preliminary clipping below an input exponent, paid using a bound
  on the **whole** input.
* Truncate away products with too many low terms, paying a small error.
  Here it's crucial that we bound high terms only in aggregate with
  the ordinary terms (by subtraction).
* Clip positive **combined** exponents for free modulo 2.
* Thus even high terms are sparse in each surviving product.

See `clip_prod` and `Clip.high_bound`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I : Type} [Fintype I]

open Finset

/-- Keep an expansion term if the input exponent wasn't too deep, not too many
factors are low, and the final exponent is nonpositive. -/
def Clip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Prop :=
  -(L : ℤ)*w*N ≤ d ∧ B * #{i | 2*e i ≤ -(L : ℤ)*w} ≤ N ∧ d + ∑ i, e i ≤ 0

instance instDecidableClip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L w N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DSL
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit constraints for witness graphs

This file sets up *bookkeeping* of bits needed to construct the little planar
graphs used in diagonalization. We track derived bits semantically (the Boolean
function on an arbitrary type of situations), with an inference rule allowing any
local combination below the width cutoff. Evidence describing one finite derivation
is all that will matter for turning the job into a graph.

This file defines `Makes` (many bits at once), `Bit` / `Test` / `Digits` (cost per
requested bit), and `Codec`, a record of what bits represent a structured value.
For an application, there is no obligation that a derived bit be correct outside
the domain of situations modeled. The separate hypothesis `Codec.Fast` asks for
testing wellformedness, on arbitrary bit strings. No dependence on table sizes
of local combinations, only on their width.

The specific semantic formalism lets the API handle partial functions and promised
inputs directly; existing network libraries about fixed fan-in or explicit addressed
programs would not give the same rules unchanged.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ α : Type}

theorem finBit_hi {m i : ℕ} (x : Fin m) (hi : Nat.clog 2 m ≤ i) :
    x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (x.isLt.trans_le ((Nat.clog_le_iff_le_pow (by decide)).mp hi))

abbrev Signed (n : ℕ) := {z : ℤ // z.natAbs ≤ 2^n}

theorem testBit_hi {x : ℤ} {n i : ℕ} (hx : x.natAbs ≤ 2^n) (hi : n < i) :
    x.testBit i = decide (x < 0) := by
  have h := hx.trans_lt (Nat.pow_lt_pow_right (by decide) hi)
  cases x with
  | ofNat x =>
    rw [decide_eq_false (not_lt_of_ge (show (0:ℤ) ≤ Int.ofNat x from Int.natCast_nonneg x))]
    exact Nat.testBit_lt_two_pow (show x < 2^i from h)
  | negSucc x =>
    have : x < 2^i := by omega
    simp [Int.testBit, Nat.testBit_lt_two_pow this]

/-! ### Monotonicity and composition -/

/-! ### Monotonicity for per-bit forms

For each of `Bit`, `Test`, `Digits`, `Codec.Easy`, the same names:
`mono` in cost, `widen` in gate arity, `more` inputs, `const`, `congr`, `after`
(postcompose a derivation). -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DSLArithmetic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: arithmetic

Derived rules for integer-valued and natural-valued signals. Intermediate
`Low` form tracks a shared derivation of a whole low segment. This allows
iterated sums without intermediate size assumptions: only the final result
needs a bound.

Uses `Int.testBit` (rooted in the natural binary API) throughout, with a
ripple step on `Int.bit`; raw finite words and signed values are linked too.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {w k l m : ℕ}
  {n : ℕ}

namespace Low

variable {x y : σ → ℤ}

def carry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)
def parity (a b c : Bool) : Bool := xor (xor a b) c

theorem ripple (u v : ℤ) (c : Bool) :
    Int.bit (parity u.bodd v.bodd c)
      (u.div2 + v.div2 + (carry u.bodd v.bodd c).toNat)
    = u + v + c.toNat := by
  have h := Int.bodd_add_div2 u
  have g := Int.bodd_add_div2 v
  cases hu : u.bodd <;> cases hv : v.bodd <;> cases c <;>
    simp [hu, hv, Int.bit_val, parity, carry] at * <;> omega

end Low

/-! ### Signed arithmetic -/

/-! ### Naturals -/

/-! ### Unsigned words -/

theorem testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) :
    (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DSLRealize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: exposing bounded local equations

To turn the witness bits into a graph, expose a derivation as a finite
family of (possibly wide) local constraints with unique solution at
each given input.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {w k l m : ℕ}

variable {J : Type}

namespace WirePlan

/-- A constant, an input, or an auxiliary bit. -/
abbrev Ref (I : Type) (k : ℕ) := Bool ⊕ I ⊕ Fin k

def read (u : I → Bool) (t : Fin k → Bool) : Ref I k → Bool :=
  Sum.elim id (Sum.elim u t)

end WirePlan

open WirePlan (Ref read)

/-- Explicit shape of bit constraints, with trace (values of all the
auxiliary bits). -/
structure WirePlan (I J : Type) (w k : ℕ) where
  arg : Fin k → Fin (max 4 w) → Ref I k
  op : Fin k → (Fin (max 4 w) → Bool) → Bool
  out : J → Ref I k
  trace : (I → Bool) → Fin k → Bool
  trace_iff (u : I → Bool) (t : Fin k → Bool) :
    t = trace u ↔ ∀ i, t i = op i (fun j => read u t (arg i j))

namespace WirePlan

def eval (P : WirePlan I J w k) (u : I → Bool) (j : J) : Bool :=
  read u (P.trace u) (P.out j)

def fromIn (k : ℕ) : Bool ⊕ I → Ref I k := Sum.map id Sum.inl

def extend (b : Bool) (u : I → Bool) : Option I → Bool :=
  (·.elim b u)

def shift : Ref (Option I) k → Ref I (k+1)
  | .inl b => .inl b
  | .inr (.inl none) => .inr (.inr 0)
  | .inr (.inl (some i)) => .inr (.inl i)
  | .inr (.inr g) => .inr (.inr g.succ)

end WirePlan

/-! ### Grid constraints

For the Slab construction we turn the finite system of constraints into
a horizontal/vertical word system, still with unique trace. Each row carries
one bit (like the horizontal lines of a crossover grid), and each column,
a word. Consistency tests can happen at every intersection.

Compare `OAI/LinearAlgebra/SpectralBooks/GridPin`, e.g. GridPinTables,
for crossings carrying bits and implementing bipartite constraints/relations
for independent sets. We use the same layout with wider alphabets, and split
off this description layer from geometry.
-/

variable {b n : ℕ}

/-- Horizontal line bits parametrize the witnesses injectively. Vertical
lines carry words so that the intersection conditions suffice to enforce
everything. The weight can be read on any vertical line and the jth label
bit on the jth vertical line. -/
structure RealizationLoom {α : Type} {b : ℕ} (lab : α → Fin b → Bool)
    (wt : α → ℤ) (n m : ℕ) where
  le : b ≤ m+1
  Word : Type
  [finite : Finite Word]
  ok : Fin (n+1) → Fin (m+1) → Bool → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n+1) → Bool
  col : α → Fin (m+1) → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j (row a i) (col a j)
  onto : ∀ u v, (∀ i j, ok i j (u i) (v j)) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a (Fin.castLE le j)) = lab a j

attribute [instance] RealizationLoom.finite

namespace WirePlan

abbrev Slot (w : ℕ) :=
  Option (Fin 2 ⊕ Unit ⊕ Unit ⊕ Fin (max 4 w))
abbrev Word (w : ℕ) := Slot w → Bool

variable (P : WirePlan I (Option (Fin 2 ⊕ Fin b)) w (m+1))

abbrev smallQ (i : Fin 2) : Slot w := some (.inl i)
abbrev bitQ : Slot w := some (.inr (.inl ()))
abbrev rowQ : Slot w := some (.inr (.inr (.inl ())))
abbrev argQ (i : Fin (max 4 w)) : Slot w := some (.inr (.inr (.inr i)))

def query (j : Fin (m+1)) : Slot w → Ref I (m+1)
  | none => P.out none
  | some (.inl i) => P.out (some (.inl i))
  | some (.inr (.inl _)) =>
      if h : j.val < b then P.out (some (.inr ⟨j,h⟩)) else .inl false
  | some (.inr (.inr (.inl _))) => .inr (.inr j)
  | some (.inr (.inr (.inr k))) => P.arg j k

def rows (u : I → Bool) : Ref I (m+1) → Bool := read u (P.trace u)
def cols (u : I → Bool) (j : Fin (m+1)) : Word w :=
  fun s => rows P u (query P j s)

def ok (i : Ref I (m+1)) (j : Fin (m+1)) (h : Bool) (v : Word w) : Prop :=
  (∀ d, i = .inl d → h = d) ∧
  (∀ s, i = query P j s → h = v s) ∧
  v none = true ∧ v rowQ = P.op j (v <| argQ ·)

def score (v : Word w) : ℤ :=
  if v (smallQ 1) then -1 else if v (smallQ 0) then 1 else 0

end WirePlan

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DiskBasic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary disk calculus and joining port maps
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Signed area -/

/-! ## Flow identities -/

/-! ## Change of names -/

/-! ## Join

Given a family of maps with marked stubs, and a wiring of those stubs (an
involution of the combined stub set, again with fixed points allowed), join
the maps to a single map by connecting as indicated. -/

section Join

variable {I : Type}
  {V B : I → Type}
  (φ : Sigma B → Sigma B)
  (hinv : Function.Involutive φ)

def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i,s⟩).1 = j

end Join

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_GrammarKnit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A language of local rules generating disk maps

We call it a "knit." It will let us work with sums of many graphs
at once, with all data and consistency checks stored locally. We do
not form a quotient by graph isomorphism: everything starts with
multisets.

See `Spec` for its use.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Public acceptance conditions with an exponent coordinate. -/
structure CostGate (D : Type) where
  slope : D → ℤ
  limit : D → ℤ
  τ : D

namespace CostGate

variable {D : Type}

def Accept (C : CostGate D) (j : ℤ) (cost : D → ℤ) : Prop :=
  ∀ d, cost d + C.slope d * j ≤ C.limit d

def exponent (C : CostGate D) (j : ℤ) (cost : D → ℤ) : ℤ :=
  j + cost C.τ

end CostGate

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchCrossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The crossing rule

Interface from tree-like spectral comparison to the diagonal argument.
`CrossingRule` would asymptotically resolve a pair of crossing wires to
non-crossing wires, preserving maximum port load, up to modular and absolute
error. `NoCrossing` asserts the failure of that rule.

This four-terminal replacement is the modular analogue of the one in
Section "The four-point condition and planar tree decompositions" of
OpenAI, *Exponential approximate stabilizer rank and Pauli tests for
product states*. For the modular wire comparison cf. the Wire Templates
lemma and its use in OpenAI, *Robust Euclidean Tensor Costs and Coefficient
Lower Bounds for Arithmetic Circuits*.
-/

section

noncomputable section

open Filter

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Crossing

/-- Colors of a wire of bit width `w`. -/
abbrev Label (w : ℕ) := Fin (2 ^ w)

/-- A local array at one terminal, meeting internal wires of widths `u` and `v`. -/
abbrev Table (w u v : ℕ) := Label w → Label u → Label v → ℤ

/-- One summand of a wire replacement. -/
structure Term (w : ℕ) where
  u : ℕ
  v : ℕ
  width : u + v ≤ w
  t₁ : Table w u v
  t₂ : Table w u v
  t₃ : Table w u v
  t₄ : Table w u v
  e : ℤ

/-- Contract around the square 1-2-3-4. -/
def Term.contract {w} (t : Term w) (x₁ x₂ x₃ x₄ : Label w) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    t.t₁ x₁ i b * t.t₂ x₂ i a * t.t₃ x₃ j a * t.t₄ x₄ j b

/-- Exponential bound with rate `C` on the heights used in this replacement. -/
def Term.Small {w} (t : Term w) (C : ℕ) : Prop :=
  |t.e| ≤ (C * w : ℕ) ∧
  (∀ x i a, |t.t₁ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₂ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₄ x i a| ≤ 2 ^ (C * w))

end Crossing

open Crossing

/-- Asymptotically at all widths, one can resolve a crossing at any
precision rate `A` and (positive) term count exponent `1/D`. The height
rate `C` is allowed to depend on both. -/
def CrossingRule : Prop :=
  ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, (t i).Small C) ∧
      ∀ x₁ x₂ x₃ x₄ : Label w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ (t i).e * ↑((t i).contract x₁ x₂ x₃ x₄))
         - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹

class NoCrossing : Prop where
  impossible : ¬ CrossingRule

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DSLGrid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

namespace LoomGrid

variable {n m b : ℕ}

abbrev V (n m : ℕ) := Fin (n+1) × Fin (m+1)

/-! ### Disk calculation by sweeping rows -/

/-! ### Installing a loom -/

variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)

def name {X : Type} [Finite X] (x : X) : ℕ := Finite.equivFin X x

end LoomGrid

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DSLLift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lifting predicates

Two facts for our local checking budgets:

* Image labels under efficiently encodable/decodable maps are efficiently
  testable. Can extend integer outputs by zero outside.
* Lift a test to pairwise projections with unique helper columns.
  With enough helper columns, validity **and** helper data are forced
  just from pairwise agreement with valid inputs. This is used to encode
  advice so that potential challenges are indexable by short strings.

As above, bit costs depend on arities, not the number of possible
functions at a given arity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {σ α β : Type} {w k : ℕ}

/-! ## Testing images -/

/-! ## Pairwise projections -/

/--
Take a table of columns, one row per accepted input, in some alphabet. Each column is a
function of input. Pairwise agreement for the offered row `x`: in each pair of columns
it agrees with some accepted row. We want to force it to actually be accepted.
-/
def JointPairs {I A : Type} (R : σ → Prop) (table : σ → I → A) (x : I → A) : Prop :=
  ∀ i j, ∃ t, R t ∧ table t i = x i ∧ table t j = x j

namespace JointPairs

/-! Argument: one helper column records the inputs of each gate. If each individual
input has a column forcing correctness, pairwise agreement forces the entire tuple
correct, and this column in turn forces correctness of this gate's output.

Convenient invariant for induction: a pairwise-intersecting family of nonempty sets
of inputs. (Think: inputs accepted and agreeing in one specified column, a set for
each column.) The value of each forced signal is known on one such set.
-/

variable {q : ℕ}

abbrev Script (k q : ℕ) := Fin k → Fin q → Bool

/-! ### Short-address challenges -/

end JointPairs
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_Soup
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- See file header. -/
structure Soup (s : Scale) where
  Row : Type
  Coord : Type
  Key : Type
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  /-- Sparse charges emitted by each row -/
  charge : Row → Coord → ℤ
  /-- Sparse charges emitted by the input -/
  extCharge : s.pid → Bool → Coord → ℤ
  /-- Threshold a total charge must not exceed (0 or 1) -/
  threshold : Coord → Bool
  exp : Row → ℤ
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  cap : ℕ
  /-- Grouping key (not needed to define soup value) -/
  key : Row → Key

namespace Soup

attribute [instance] row_fin coord_fin coord_ne key_fin

variable {s : Scale} (S : Soup s)

def charges (m : Multiset S.Row) : S.Coord → ℤ :=
  (m.map S.charge).sum
def exponent (m : Multiset S.Row) : ℤ := (m.map S.exp).sum
def weights (m : Multiset S.Row) : ℤ := (m.map S.weight).prod

structure Valid (x : s.Input) (m : Multiset S.Row) : Prop where
  size : m.card ≤ S.cap
  lo : -(s.D : ℤ) ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : ∀ c, S.charges m c + ∑ p, S.extCharge p (x p) c ≤ (S.threshold c).toNat

abbrev Config (x : s.Input) := {m // S.Valid x m}

def term (m : Multiset S.Row) : ℝ :=
  (2 : ℝ) ^ (S.exponent m) * S.weights m

def val (x : s.Input) : ℝ := ∑ᶠ m : S.Config x, S.term m.val

/-- `pinCounts x i` collects coefficients (net signed counts) at exponent `-i`. -/
def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -(i : ℤ) then S.weights m.val else 0

open Classical in
def group (m : Multiset S.Row) (k : S.Key) : Multiset S.Row :=
  m.filter (fun r => S.key r = k)

open Classical in
/--
Group sparsity counts the nonempty groups plus, in each group, the number
of coordinates with nonzero net charge (from the group's rows).
-/
def sparsity (m : Multiset S.Row) : ℕ :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) +
    Nat.card {c // S.charges (S.group m k) c ≠ 0})

structure SmallA : Prop where
  cap : S.cap ≤ s.N * s.B (peak + 10^20)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  group : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B (10^950)

/-- Final size budget is below host bandwidth even allowing large overheads. -/
def SmallB : Prop := S.cap ≤ s.N * s.B (peak - gap/10)

end Soup

namespace Scale

variable (s : Scale)

abbrev Pin := Fin (s.D+1)

abbrev Cables := Fin s.L → Fin s.n → Bool

/-- Flip pid in one hypercube dimension. -/
def neighbor (p : s.pid) (i : Fin s.L) : s.pid :=
  fun j => if j = i then !(p j) else p j

theorem neighbor_neighbor (p : s.pid) (i : Fin s.L) :
    s.neighbor (s.neighbor p i) i = p := by
  funext j
  by_cases h : j = i <;> simp [neighbor, h]

/-- Each cable is shared by its two processors in reverse order. -/
def Paired (c : s.pid → s.Cables) : Prop :=
  ∀ p i j, c p i j = c (s.neighbor p i) i j.rev

abbrev Wiring := {c : s.pid → s.Cables // s.Paired c}

end Scale

/-- See file header. -/
abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ

namespace Host

variable {s : Scale} (F : Host s)

def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)

def val (x : s.Input) : ℝ :=
  ∑ i : s.Pin, (2 : ℝ) ^ (-(i.val : ℤ)) * F.pinCounts x i

end Host
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DiskCable
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cable assemblies

Genus control when gluing panels along the cables of the host architecture
(processors at vertices of the hypercube).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
open Map

variable (s : Scale)


def cableTerm (a : ℕ) (i : Fin s.L) (j : Fin s.n) : Fin (a + s.L*s.n) :=
  Fin.natAdd a (finProdFinEquiv (i,j))

theorem cableTerm_injective (a : ℕ) :
    Function.Injective (Function.uncurry (s.cableTerm a)) :=
  (Fin.natAdd_injective ..).comp finProdFinEquiv.injective

def cableFlip (x : Σ _p : s.pid, Fin s.L × Fin s.n) : Σ _p : s.pid, Fin s.L × Fin s.n :=
  ⟨s.neighbor x.1 x.2.1, x.2.1, x.2.2.rev⟩

theorem cableFlip_involutive : Function.Involutive s.cableFlip := by
  intro x
  simp [cableFlip,neighbor_neighbor]


/-! A block of vectors summed over the entire width of a cable contributes
one linear test (on the horizontal component of the flow). With those
tests zero, the area decouples into contributions from the individual
cables, which cancel between the two ends. -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

section Prefix

variable {n : ℕ}

theorem cycle_induction [NeZero n] {P : Fin n → Prop} (base : P 0)
    (step : ∀ i, P i → P (i+1)) (i : Fin n) : P i := by
  obtain _|n := n
  · exact Fin.elim0 i
  exact Fin.induction base (fun j => by simpa [Fin.coeSucc_eq_succ] using step j.castSucc) i

theorem potential_exists [NeZero n] (x : Fin n → ℚ) (h : ∑ i, x i = 0) :
    ∃ c : Fin n → ℚ, ∀ i, c (i+1) - c i = x i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  let c : Fin (n+1) → ℚ := Fin.induction 0 fun i r => r + x i.castSucc
  have aux (i : Fin n) : c (i.castSucc + 1) - c i.castSucc = x i.castSucc := by
    simp [c, Fin.coeSucc_eq_succ]
  refine ⟨c, Fin.lastCases ?_ aux⟩
  have : ∑ i, (c (i+1) - c i) = ∑ i, x i := by
    rw [Finset.sum_sub_distrib, h]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) c)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc x] at this
  simp only [aux] at this
  exact add_left_cancel this

end Prefix

variable {V : Type}

namespace Net

variable {b : ℕ}

def single {α : Type} (a : α) (i : α) : ℚ :=
  if i = a then 1 else 0

theorem dot_single {α : Type} [Fintype α] (a : α) (w : α → ℚ) :
    ∑ i, w i * single a i = w a := by simp [single]

theorem surj_iff {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module ℚ U] [Module ℚ W] [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (f : U →ₗ[ℚ] W × ℚ) (hi : Injective f) :
    Surjective f ↔ finrank ℚ U = finrank ℚ W + 1 := by
  rw [← finrank_self ℚ, ← finrank_prod]
  exact ⟨fun h => (LinearEquiv.ofBijective f ⟨hi,h⟩).finrank_eq,
   fun h => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩

end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

structure Runs (D : Type) (M b : ℕ) where
  perm : Equiv.Perm D
  mark : D → Option (Fin b)
  key : D → Fin M
  inj : Injective key
  priority : ∀ d e, mark d ≠ none → mark e = none → key d ≤ key e

namespace Runs

abbrev Label (M b : ℕ) := Fin M × Fin M × Option (Fin b)

variable {D : Type} {M b : ℕ} (r : Runs D M b)

/-- Current label must have matching distance (or be the root);
root-key and end-mark are constant along the run. -/
structure Check (key : Fin M) (mark : Option (Fin b)) (l l' : Label M b) : Prop where
  le : l.1 ≤ key
  here : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  there : l.1 ≠ key → mark = none ∧ l.2.1.val = l'.2.1.val + 1
  carry : mark = none → l'.1 = l.1 ∧ l'.2.2 = l.2.2

include r in theorem finite : _root_.Finite D := Finite.of_injective _ r.inj

def step (d : D) := if r.mark d = none then r.perm d else d

def orbit (d : D) : Set D := Set.range fun n => r.step^[n] d
theorem orbit_self (d : D) : d ∈ r.orbit d := ⟨0,rfl⟩

theorem best (d : D) :
    ∃ e ∈ r.orbit d, ∀ f ∈ r.orbit d, r.key e ≤ r.key f := by
  have := r.finite
  let := Fintype.ofFinite D
  simpa using Finset.exists_min_image (r.orbit d).toFinset r.key
    ⟨d,Set.mem_toFinset.mpr (r.orbit_self d)⟩

def root (d : D) := (r.best d).choose

theorem mem (d : D) : r.root d ∈ r.orbit d := (r.best d).choose_spec.1

theorem optimal (d e : D) (h : e ∈ r.orbit d) : r.key (r.root d) ≤ r.key e :=
  (r.best d).choose_spec.2 e h

theorem next_le (d : D) : r.key (r.root (r.step d)) ≤ r.key d := by
  have := r.finite
  by_cases hd : r.mark d = none
  swap
  · rw [show r.step d = d by simp [step,hd]]
    exact r.optimal _ _ (r.orbit_self d)
  let S := r.orbit (r.step d)
  by_cases h : ∃ e ∈ S, r.mark e ≠ none
  · obtain ⟨e,hem,he⟩ := h
    exact (r.optimal _ e hem).trans (r.priority e d he hd)
  have closed : Set.MapsTo r.perm S S := by
    intro e he
    have m : r.mark e = none := by_contra fun ne => h ⟨e,he,ne⟩
    rw [show r.perm e = r.step e by simp [step,m]]
    obtain ⟨i,rfl⟩ := he
    exact ⟨i+1, iterate_succ_apply' ..⟩
  let p (e : S) : S := ⟨r.perm e, closed e.property⟩
  have sur : Surjective p := Finite.surjective_of_injective
    fun _ _ eq => Subtype.ext (r.perm.injective (congrArg Subtype.val eq))
  obtain ⟨e,he⟩ := sur ⟨_,r.orbit_self (r.step d)⟩
  have eq : r.perm e = r.step d := congrArg Subtype.val he
  have ed : e.val = d := r.perm.injective (by simpa [step,hd] using eq)
  apply r.optimal
  exact (show d ∈ S from ed ▸ e.property)

theorem root_step (d : D) : r.root (r.step d) = r.root d := by
  apply r.inj
  apply le_antisymm
  · obtain ⟨i,hi⟩ := r.mem d
    cases i with
    | zero =>
      have : d = r.root d := hi
      exact (r.next_le d).trans_eq (congrArg _ this)
    | succ i => exact r.optimal _ _ ⟨i,hi⟩
  · obtain ⟨i,hi⟩ := r.mem (r.step d)
    exact r.optimal _ _ ⟨i+1, hi⟩
theorem root_next (d : D) (hd : r.mark d = none) : r.root (r.perm d) = r.root d := by
  simpa [step,hd] using r.root_step d

theorem root_stop (d : D) (hd : r.mark d ≠ none) : r.root d = d := by
  obtain ⟨i,hi⟩ := r.mem d
  exact hi.symm.trans (iterate_fixed (show r.step d = d by simp [step,hd]) i)

theorem invariant {α : Type} (f : D → α)
    (hf : ∀ d, r.mark d = none → f (r.perm d) = f d) (d : D) :
    f (r.root d) = f d := by
  suffices h : ∀ i, f (r.step^[i] d) = f d by
    obtain ⟨i,hi⟩ := r.mem d
    rw [← hi]; exact h i
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact Eq.trans (show f (r.step _) = f _ by unfold step; split; exact hf _ ‹_›; rfl) ih

theorem root_root (d : D) : r.root (r.root d) = r.root d :=
  r.invariant r.root r.root_next d

theorem reaches (d : D) : ∃ i, r.step^[i] d = r.root d := r.mem d

def distance (d : D) := Nat.find (r.reaches d)

theorem distance_spec (d : D) : r.step^[r.distance d] d = r.root d :=
  Nat.find_spec (r.reaches d)

theorem distance_zero (d : D) (hd : r.root d = d) : r.distance d = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.find_min' (r.reaches d) (by rw [hd]; rfl)

theorem distance_step (d : D) (hd : r.root d ≠ d) :
    r.distance d = r.distance (r.step d) + 1 := by
  apply le_antisymm
  · exact Nat.find_min' (r.reaches d) ((r.distance_spec (r.step d)).trans (r.root_step d))
  · have h := r.distance_spec d
    cases e : r.distance d with
    | zero =>
      rw [e, iterate_zero_apply] at h; exact (hd h.symm).elim
    | succ i =>
      apply Nat.succ_le_succ
      exact Nat.find_min' (r.reaches (r.step d)) (by rw [r.root_step, ← h, e]; rfl)

theorem bounded (d : D) : r.distance d < M := by
  have aux (i : ℕ) : i ≤ r.distance d →
      r.distance (r.step^[i] d) + i = r.distance d := by
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      rw [iterate_succ_apply']
      have := ih (by omega)
      have hn : r.root (r.step^[i] d) ≠ r.step^[i] d :=
        fun he => by have := r.distance_zero _ he; omega
      have := r.distance_step _ hn
      omega
  let f (i : Fin (r.distance d+1)) := r.step^[i.val] d
  have hinj : Injective f := by
    intro i j e
    unfold f at e
    have hi := aux i (by omega)
    have hj := aux j (by omega)
    rw [e] at hi
    exact Fin.ext (by omega)
  rw [Nat.lt_iff_add_one_le]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ (r.inj.comp hinj)

def label (d : D) : Label M b :=
  (r.key (r.root d), ⟨r.distance d,r.bounded d⟩, r.mark (r.root d))
theorem valid (d : D) : Check (r.key d) (r.mark d) (r.label d) (r.label (r.perm d)) := by
  unfold label
  constructor
  · exact r.optimal _ _ (r.orbit_self d)
  · intro e
    have he := r.inj (show r.key (r.root d) = r.key d from e)
    exact ⟨r.distance_zero d he, congrArg _ he⟩
  · intro e
    have he : r.root d ≠ d := fun h => e (congrArg _ h)
    have hm : r.mark d = none := by_contra fun h => he (r.root_stop d h)
    exact ⟨hm, by simpa [step,hm] using r.distance_step d he⟩
  · intro hm; simp [r.root_next d hm]

theorem unique (l : D → Label M b)
    (h : ∀ d, Check (r.key d) (r.mark d) (l d) (l (r.perm d))) :
    l = r.label := by
  let s := r.label
  have hs := r.valid
  have mono (a c : D → Label M b)
      (ha : ∀ d, Check (r.key d) (r.mark d) (a d) (a (r.perm d)))
      (hc : ∀ d, Check (r.key d) (r.mark d) (c d) (c (r.perm d)))
      (d : D) : (c d).1 ≤ (a d).1 := by
    induction d using (measure (fun d => (a d).2.1.val)).wf.induction with
    | h d ih =>
      by_cases e : (a d).1 = r.key d
      · rw [e]; exact (hc d).le
      obtain ⟨m,k⟩ := (ha d).there e
      rw [← ((ha d).carry m).1, ← ((hc d).carry m).1]
      exact ih _ (show (a (r.perm d)).2.1.val < (a d).2.1.val by omega)
  have he (d : D) : (l d).1 = (r.label d).1 :=
    le_antisymm (mono s l hs h d) (mono l s h hs d)
  funext d
  induction d using (measure (fun d => (l d).2.1.val)).wf.induction with
  | h d ih =>
    refine Prod.ext (he d) ?_
    by_cases e : (l d).1 = r.key d
    · obtain ⟨k,f⟩ := (h d).here e
      obtain ⟨k',f'⟩ := (hs d).here (by rwa [← he])
      exact Prod.ext (Fin.ext (k.trans k'.symm)) (f.trans f'.symm)
    · obtain ⟨m,k⟩ := (h d).there e
      have k' := ((hs d).there (by rwa [← he])).2
      have eq := ih (r.perm d) (show (l (r.perm d)).2.1.val < (l d).2.1.val by omega)
      refine Prod.ext (Fin.ext (by rw [k,k',eq])) ?_
      rw [← ((h d).carry m).2, ← ((hs d).carry m).2, eq]

theorem at_root (d : D) : (r.label d).1 = r.key d ↔ r.root d = d :=
  r.inj.eq_iff

variable [NeZero b]

def Ordered : Prop :=
  ∀ d i, r.mark d = some i → (r.label (r.perm d)).2.2 = some (i+1)

theorem Ordered.each {r : Runs D M b} (h : r.Ordered) (h₀ : ∃! d, r.mark d = some 0)
    (i : Fin b) : ∃! d, r.mark d = some i := by
  have := r.finite
  let := Fintype.ofFinite D
  let w (i : Fin b) (d : D) : ℕ := if r.mark d = some i then 1 else 0
  have hs (j : Fin b) : (∃! d, r.mark d = some j) ↔ ∑ d, w j d = 1 := by
    simp [w, Finset.card_eq_one, Finset.ext_iff]
    apply exists_congr
    intro d
    change (r.mark d = some j ∧ ∀ d', r.mark d' = some j → d' = d) ↔ _
    exact ⟨fun ⟨hd,hu⟩ d' => ⟨hu d', by rintro rfl; exact hd⟩,
      fun e => ⟨(e d).mpr rfl, fun d' => (e d').mp⟩⟩
  refine cycle_induction (P := fun i => ∃! d, r.mark d = some i) h₀ ?_ i
  intro j hj
  let g d := w (j+1) (r.root d)
  have he (d : D) : w (j+1) d + g (r.perm d) = w j d + g d := by
    cases e : r.mark d with
    | none => simp [g,w,e,r.root_next d e]
    | some k =>
      have next : r.mark (r.root (r.perm d)) = some (k+1) := h d k e
      simp [g,w,e,r.root_stop d (by simp [e]),next,add_comm]
  rw [hs] at hj ⊢
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => he d)
  simpa [Finset.sum_add_distrib, Equiv.sum_comp r.perm, hj] using sum
end Runs

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
two sums for the Euler relation. All the checks are radius-one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map Map.Euler Function

namespace PanelChecker

open scoped Classical
variable {M b : ℕ} {V : Type}

variable [NeZero b]

def root (t : Option (Fin b)) := decide (t = some 0)

section Proof

variable [Fintype V]
  (t : V → Option (Fin b))
  (hr : ∃! v, t v = some 0)

include hr

omit [Fintype V] in
theorem root_unique : ∃! v, (root ∘ t) v = true := by simpa [root] using hr

end Proof

end PanelChecker

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero.
-/

section
noncomputable section

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {V I : Type}

def Skew (x : I → I → ℚ) : Prop := ∀ i j, x j i = -(x i j)
def Balanced (l : I → List I) (x : I → I → ℚ) : Prop :=
  ∀ i, ((l i).map (x i)).sum = 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {I : Type}

def slots (c : I → Fin 3) (i : I) : List I → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    slots c i l + if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0

def checks (s : Finset I) (l : I → List I) :
    (I → I → ℚ) →ₗ[ℚ] (↥s → ℚ) where
  toFun x i := ((l i).map (x i)).sum
  map_add' _ _ := funext fun _ => List.sum_map_add
  map_smul' _ _ := funext fun _ => List.sum_map_mul_left ..

open Finset

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_GrammarProject
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projections of soup languages

A projection is a map forgetting some of the information on a record. It
maps balanced configurations upstairs to balanced configurations downstairs.
Fibers can therefore be studied over one fixed panel. An equivalence criterion
is unique liftability, which simplifies annotation by deterministic certificates.
We apply this in particular to "decks": knits with an extra layer of
numerical states.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {b : ℕ} {D : Type}

/-! ## Economical coding of sockets -/

/-! ## Numerical layers -/

/-! ## Disintegration over projected configurations -/

open Classical

variable {I : Type} [Fintype I]

variable {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

def CostGate.coeff (C : CostGate D) (j : ℤ) (q : D → ℤ) : ℝ :=
  if C.Accept j q then 2 ^ (C.exponent j q) else 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_GrammarZipper
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Programming assemblies of windows

We have a collection of connected windows with sockets on their boundaries.
We want to assemble windows (allowing repeated copies) subject to boundary
balance. This can itself be done in a soup language. Turn each window into
many records (one per vertex); we program the sockets so that every window
necessarily appears as a unit.

We prove:

* Pack the records of given window types, with multiplicity; if boundary balance
  holds, choose a wiring on boundaries, glue, and match all sockets.
* Conversely every balanced multiset is of this form.
* If moreover one doesn't repeat a window type, and boundary sockets are
  injective, then so are all sockets.

We also factor a configuration's numerical weight over a glued family.

These are abstract formulations of the "zipper" for diagonal compression.
See `Replace` for application to windows substituting for others in a disk.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

variable {K X V W I : Type} {b : ℕ}

namespace Window

variable {k : I → ℕ}

/-- Type of stubs, given family of window arities. -/
abbrev Stubs (k : I → ℕ) := (i : I) × Fin (k i)

end Window

/-! ### Factorization of numerical values -/

/-! ### Terminal and cost statistics on assemblies -/

variable {Y D : Type}

/-- Multiset of observations at terminals. -/
def observations (terminal : X → Option (Fin b)) (bit : X → Bool) (m : Multiset X) :
    Multiset (Fin b × Bool) :=
  m.bind fun r => (terminal r).elim 0 fun i => {(i,bit r)}

section
variable (t : X → Option (Fin b)) (β : X → Bool)

theorem mem_observations (m : Multiset X) (i : Fin b) (y : Bool) :
    (i,y) ∈ observations t β m ↔ ∃ r ∈ m, t r = some i ∧ β r = y := by
  rw [observations, Multiset.mem_bind]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  cases (t r) <;> simp [@eq_comm _ i, @eq_comm _ y]

theorem observations_eq_zero (m : Multiset X) :
    observations t β m = 0 ↔ ∀ r ∈ m, t r = none := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h r hr
    cases he : t r with
    | none => rfl
    | some i => exact (h _ ((mem_observations ..).mpr ⟨r,hr,he,rfl⟩)).elim
  · rintro h ⟨i,y⟩ hi
    obtain ⟨r,hr,he,_⟩ := (mem_observations ..).mp hi
    rw [h r hr] at he
    cases he

theorem count_observations (m : Multiset X) (i : Fin b) :
    ((observations t β m).map Prod.fst).count i = (m.map t).count (some i) := by
  induction m using Multiset.induction_on with
  | empty => simp [observations]
  | cons r m ih =>
    unfold observations at ih ⊢
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.count_add, ih]
    cases he : t r <;> simp [he, Multiset.count_cons, Multiset.count_singleton, add_comm]

theorem observations_map (m : Multiset Y) (f : Y → X) :
    observations t β (m.map f) = observations (t ∘ f) (β ∘ f) m := by
  rw [observations, Multiset.bind_map]
  rfl

theorem observations_bind (m : Multiset Y) (f : Y → Multiset X) :
    observations t β (m.bind f) = m.bind (fun y => observations t β (f y)) :=
  Multiset.bind_assoc ..

end

/-! ### Counting soups and tuples of soups -/

namespace Grammar

theorem finite_card_list [Finite X] {f : Y → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).length ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  let read (y : Y) (i : Fin n) := (f y)[i.val]?
  have hi : Injective read := by
    intro y z h
    apply hf
    refine List.ext_getElem? fun i => ?_
    by_cases he : i < n
    · exact congrFun h ⟨i,he⟩
    · simp [List.getElem?_eq_none ((hn y).trans (not_lt.mp he)),
        List.getElem?_eq_none ((hn z).trans (not_lt.mp he))]
  exact ⟨Finite.of_injective _ hi, by simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ hi⟩

theorem finite_card_soup [Finite X] {f : Y → Multiset X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).card ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  have inj : Injective (Multiset.toList (α := X)) :=
    LeftInverse.injective (g := (↑·)) (fun _ => by simp)
  exact finite_card_list (inj.comp hf) fun y => by simpa using hn y

end Grammar

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_GrammarReset
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resetting a grammar

Introduce the quantitative invariants for a single grammar and the operation at
the start of each round. Most information is **demoted** to numerical state. We
retain only the "metadata" (structural parameters like temperature and additive
statistics like exponent) on the structural layer and add the local certificates
there. This keeps the structural layer extremely small: the *whole-part descriptions*
for surgery are then affordable.

The precise statement uses a `Kit.Refines` map from the new kit to the old one,
so this operation is exact. On the structural level we may have introduced
configurations with no numerical states, and for later surgery it's crucial to
certify *even those* as good panels with small cuts.

We also give initialization from a slab here.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open Function

variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

/-- Label cost ceiling for planning the reset. Here `n` controls both panel size
and number of terminals; `e` is a separator label exponent and `d` is the
number of charge dimensions. -/
def overhead (K e n Z d : ℕ) : ℕ :=
  let prof := (n+1) * (2 * ((K+1) * (2*Z+1)^d))
  let label := prof * ((n+n+2)^1000 * (n+2)^e)
  (label * (label * 4)^4 + 2)^K

section

variable [NeZero b]

namespace Reset

/-- Structural data retained from the record. -/
abbrev Profile (b : ℕ) (D : Type) (K Z : ℕ) :=
  Option (Fin b) × Bool × Fin (K+1) × (D → (Finset.Icc (-(Z:ℤ)) (Z:ℤ)))

end Reset
end

/-! ## Initialization -/

/-! ## Accounting across bundles -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_GrammarExpand
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The catalog for a compression round

Let the width parameter be `w`, and write `W = 2*w` for the patch width.

* Parts touching a terminal or having any positive temperature are left
  geometrically alone. They cool by one degree, with zero exponent increment.
* All others use the patch expansion. Deposit heat on the alternatives
  near either extreme of the exponent window. The logarithmic state
  count at temperature `h` stays within a bound linear in `(h+1)*w`.
* Introduce four new charges: volume before replacement, negative previous
  exponent coordinate, scaled low count, and new exponent. On accepted inputs
  of bounded volume the new gate then implements exactly the `Clip` filter.
* The volume accounting ensures shrinkage, to be applied when the high and
  low tails are sparse.

Here we set this up and check all the local bounds. Global (bundle) estimates
are handled separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

/-- Fixed parameters across all rounds. `K` is both part cap
and maximal temperature. `a` is the targeted volume shrink factor.
`M` comes from the patch rule. -/
structure Params where
  a : ℕ
  K : ℕ
  M : ℕ
  apos : 0 < a
  kpos : 0 < K

/-- Patch width. -/
def patchBits (w : ℕ) := 2*w

namespace Params

variable (p : Params)

/-- Cut parameter. -/
def rate := 12*p.a

/-- Volume contribution of a record will be `q` to the power of its temperature. -/
def q := 4*p.a*(p.K+1)

/-- Damage allowance for a high or low alternative. -/
def damage := 48*p.a*p.K * p.q^p.K

/-- Density denominator for each exceptional tail. -/
def B := 2*p.damage

/-- Wide state-count and message budget multiplier. -/
def F := 1000*(p.K+1)

/-- Factor cost multiplier including slack for unions over configurations
and boundary data. -/
def C := p.F*(12*p.K) + 2*p.F + 4

/-- Low patch window. -/
def L := max (8*p.B*(p.C+2)) (2*p.M+1)

/-- High patch window. -/
def H := 2*p.B*p.L

/-- Common wide bit bound. -/
def bits (w : ℕ) := p.F * patchBits w

def low (w : ℕ) (e : ℤ) : ℕ :=
  if 2*e ≤ -(p.L:ℤ) * patchBits w then 1 else 0

def high (w : ℕ) (e : ℤ) : ℕ :=
  if 2*(p.B:ℤ)*p.L*patchBits w ≤ e then 1 else 0

end Params

/-! ## Gate extension -/

variable {D : Type}

inductive Field4
  | vol | neg | low | exponent
  deriving DecidableEq

instance instFintypeField4 : Fintype Field4 :=
  ⟨{.vol, .neg, .low, .exponent}, fun x => by cases x <;> simp⟩

abbrev Extended (D : Type) := D ⊕ Field4

def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ
  | .inl d => old d
  | .inr .vol => v
  | .inr .neg => n
  | .inr .low => l
  | .inr .exponent => e

namespace Params

variable (p : Params)

/-- Budget paid for exponent depth in this round. -/
def depth (w N : ℕ) := 2*p.L * patchBits w * N

/-! ## Single-window bounds -/

variable {b : ℕ}
  {w Z n : ℕ}

/-! ## Catalog assembly -/

/-! ## Updating local invariants -/

/-- Enough charge headroom on the old side to cleanly state the update. -/
def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w

/-! ## Joint use of local bounds -/

end Params

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_GrammarStep
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A round on a bundle

All slabs use the same public gate and parameters. We analyze the catalog
outputs jointly; the volume filter in the new gate ensures we come from
old accepted structural configurations within the volume bound. In going
forward we can restrict to those inputs because any nonzero contribution
comes from a lift, on which the old volume bound is assumed. Even at
zero input weight (e.g. empty numerical lift), the clipped evaluation
holds for the whole fiber.

This file is also where we pay for unions over all data and configurations.
Finally we give the schedule for iterating, verify all asymptotic
inequalities, and assemble the compressor.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

/-! ## The round schedule -/

namespace Params

variable (p : Params)

def dim (r : ℕ) := 1 + 4*r

/-! ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library.
-/

/-! ## Comparing costs at large scales -/

open Filter

end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SoupFast
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit-complexity requirements on a Soup and Phase B specification

These are *local* formats. For example the number of charge coordinates
can be extremely large: we only require that all the *nonzero* charges at
an individual row can be specified together, through a sparse array with
correct sum. We also specify recognizers for the row, key, and coordinate
alphabets. This means the same object can be used:

* by a hypercube Host, where rows are densely packed across processors and
  checking the constraints involves sorting by coordinate;
* to synthesize a planar tensor evaluating a bounded-volume subsum, where
  brute force checks (e.g., visiting a coordinate once for each appearance)
  are also allowed;
* internally, transferring constraints to a new Soup through the recut.

We include the elementary calculus so across these uses the sparsity
and bit costs have the same definitions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

/-- A point mass in a charge vector. -/
def postAt {C : Type*} (c : C) (z : ℤ) : C → ℤ :=
  fun x => if x = c then z else 0

theorem postAt_apply {C : Type*} (a b : C) (z : ℤ) :
    postAt a z b = if b = a then z else 0 := rfl

@[simp] theorem postAt_zero {C : Type*} (a : C) : postAt a 0 = 0 := by
  ext; simp [postAt]

/-- Size of support (for sparse charge vectors). -/
def load {C : Type*} (q : C → ℤ) := Nat.card {a // q a ≠ 0}

/-! ## Emission calculus -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_Host
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The diagonal host (specification)

Ultimately any simple host would be compressible by a soup (given the
contradiction hypothesis of the tensor lower bound). Here we specify the
converse half of the diagonal: a single host universal enough to simulate
any such soup, and add one. More precisely given a soup there are input
bits (encoding local challenge tables for this soup) such that the host
has the same value plus one — where the soup is run on **the very same input**.

Construction outline:

* The host checks assignments of packed slots to processors.
* Additive charges check not only the simulated soup conditions but also
  permission for slot data according to the input bits. All these conditions
  are checked by distributed sorting.
* Permission tables will suffice: we can translate each simulated soup
  into a suitable table, using the local bit budget to keep the table index short.

This is a variant of the linked-processor universal simulation in the
stabilizer-rank reference. We go directly by local checking of trace
data (no general machine model).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale
variable (s : Scale)

/-- Information supplied to a local tensor in addition to incident cables. -/
abbrev Header := s.pid × Bool × s.Pin

abbrev Invoc := s.Header × s.Cables

end Scale

namespace Host

variable {s : Scale}

/-- Uncurried. -/
def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c

end Host

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_HostNetwork
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distributed verification of traces

We are constructing the diagonalizing host. The state guessed at each
processor will include blocks of records; the global specifications
include sorting and scanning copies of the distributed records. We need
the host tensors to check these specs from data in their immediate
neighborhoods, at bounded costs, and with unique trace witnesses.

Here we formalize this for **networks**. Each layer is given by
an update rule on each entry which can peek at the partner (index
toggling one bit). Records are distributed in blocks at processors
of the hypercube, so layer correctness is checkable locally.

Our networks:

* distributed Batcher sorting from the VP vs VNP release;
* cyclic shift to access predecessor (so we can verify a recurrence
  in a scan of the array).

Thus the traces and their verification can be very simple: logarithmic
or squared-logarithmic layers and direct checks of each update.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

variable {s : Scale} {α : Type} {b h : ℕ}

/-! ## Layout -/

abbrev Pos (b : ℕ) := Fin (2 ^ b)

abbrev Block (h : ℕ) (α : Type) := Pos h → α

theorem testBit_hi (i : Pos b) {j : ℕ} (hj : b ≤ j) : i.val.testBit j = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj)

theorem pos_ext {i i' : Pos b} (e : ∀ j, j < b → i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext (Nat.eq_of_testBit_eq (fun j => (lt_or_ge j b).elim (e j)
    fun hj => by rw [testBit_hi i hj, testBit_hi i' hj]))

def bitEquiv (b : ℕ) : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pos_ext (fun j hj => congrFun e ⟨j, hj⟩), by simp [Pos]⟩)

def site (s : Scale) : s.pid ≃ Pos s.L := (bitEquiv _).symm

def slot (s : Scale) (h : ℕ) : (s.pid × Pos h) ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)

def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))

variable {σ : Type}
  {w k : ℕ}

abbrev Dir (s : Scale) := Option (Fin s.L)

/-- Direction `none` looks at own processor. -/
def look (p : s.pid) : Dir s → s.pid := fun d => Option.elim d p (s.neighbor p)

abbrev star (x : s.pid → α) (p : s.pid) : Dir s → α := x ∘ look p

/-! ## Networks -/

/-! ## Sorting -/

/-! ## Cyclic shift -/

/-- Predecessor with wraparound. -/
def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩

namespace Shift

open Classical

/-- A borrow enters bit `j` when all lower bits are zero. -/
def Owe (x j : ℕ) : Prop := ∀ t < j, x.testBit t = false

def source (t : ℕ) (i : Pos b) : Pos b :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)

theorem source_test (t : ℕ) (i : Pos b) {j : ℕ} (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩

theorem source_zero (i : Pos b) : source 0 i = i := by
  apply pos_ext; intro j hj
  simp [source_test _ _ hj]

end Shift

open Shift

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_HostCargo
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition ("fit") asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

variable (s : Scale)

/-- Bit length for amounts and labels. -/
def span := s.B (10^610)

/-- Log letters per site. -/
def ch := (peak-gap/20) * s.T

theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm

abbrev Label := Fin (span s) → Bool

/-- Address used to model a soup coordinate; includes threshold. -/
abbrev Box := Bool × Label s

/-- Address space; besides boxes, three specials (cardinality
and two directions of exponent) and a space for permission requests. -/
abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)

variable {s}

def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false

def limit (d : Addr s) : ℤ := (threshold d).toNat

namespace Cargo

abbrev b (s : Scale) := s.L + ch s
def accBits (s : Scale) := b s + span s

open Classical

/-! ## Certificate -/

end Cargo

/-! ## Complexity -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_HostPacket
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packets and plans

We define a universal signed count for the diagonalizing host.

* A packet will, in a simulation, stand for a row of the simulated soup,
  or blank, or an exterior contribution (the use of an input bit in the soup).
  Accordingly it can carry a label, a weight, three special amounts and an
  array of contributions to the charges.
* A plan is one site's block of ordinary packets, with one additional exterior
  packet. In the count we sum over assignments of plans to sites. We ask
  that the distributed array of ordinary packets be sorted (thus summing
  effectively over multisets) and that the special and charge totals satisfy
  the constraints at their addresses.
* Additionally we require that each packet be **permitted**, according
  to the input bits (which will describe the soup). By the pair lifting
  identity this looks like:
   - The packet consists of the data listed above (the payload), and a script.
   - There is a list of requests depending on this packet and (if exterior)
     the actual site's input data. The requests ask that specific input bits
     be true. The packet is permitted if all its requests are honored.
   - For a given soup we will choose input bits such that the permitted
     packets are in bijection with the options in the simulation.
* Here we also show that all these checks on plans except the sorting amount
  to **one cargo check** on blocks of letters computed cheaply by the sites.
  To incorporate requests, use additive scores on input bits.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

variable (s : Scale)

/-- Fixed arity of charge contributions per packet. -/
abbrev arity := s.B (10^600)

/-- Test cost (also length of script). -/
abbrev testBudget := s.B (10^700)

/-- Width for the permission test. -/
abbrev arityGate := s.B 30000

/-- Log ordinary packets per site. -/
def qh := (peak-gap/10) * s.T

theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm

/-- One exterior (+ many ordinary) slots per site. -/
abbrev Seat := Option (Pos (qh s))

theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]

variable {s}

def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)

def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none

/-! ## Casting admissibility (except sorting) as cargo -/

/-! ## Complexity -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_HostVerify
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

variable {s}

/-! ## Complexity of the local check -/

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

def hot (s : Scale) : s.Cables := fun _ _ => true

/-! ## Global cable compatibility -/

def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_Jobs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grouping multisets into jobs

A job executed in a local state produces rows. The encoding is
injective per job execution; rows are tagged by a key. Thus the
executions of a finite set of jobs at distinct keys can be recovered
from the unordered multiset of rows in the aggregate. We give
decoding and summation lemmas for this situation.

This is used in changing the scale of the cut in the tensor diagonal:
to decompose a Soup (sum over admissible multisets of rows) by a
profile (finite set of jobs) and a product of local state spaces,
while ensuring correctness of multiplicities.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical
open scoped BigOperators

namespace Jobs

variable {Key Row Job : Type*}

section grouping

/-- Multiset fiber at a tag. -/
def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s k := s.filter (tag · = k)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- Map to additive total of row contributions. -/
def total {A : Type*} [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp

end grouping

/-!
In applications `Key` may group jobs individually (unique key per job).
Allowing multiple jobs of the same key is useful for indexing external
parameters. `Distinct` enforces key uniqueness on a finite set of jobs.
-/

def Distinct (key : Job → Key) (p : Finset Job) : Prop :=
  Function.Injective (fun i : p => key i.val)

abbrev Choices (State : Job → Type*) (p : Finset Job) :=
  (j : p) → State j.val

def aggregate {State : Job → Type*} (emit : (j : Job) → State j → Multiset Row)
    (p : Finset Job) (c : Choices State p) : Multiset Row :=
  ∑ j : p, emit j.val (c j)

variable {State : Job → Type*}

structure Faithful (key : Job → Key) (tag : Row → Key)
    (emit : (j : Job) → State j → Multiset Row) : Prop where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : ∀ j s, emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : ∀ j, Function.Injective (emit j)

end Jobs

/-! ## Profiles of capsules -/

namespace Recut

/--
A key and its nonempty bounded-length sequence of packets.
In Phase B the profile will be given by capsules, at most one per key.
-/
@[ext] structure Capsule (Key Packet : Type*) (bound : ℕ) where
  key : Key
  index : Fin bound
  packets : Fin (index.val+1) → Packet

namespace Capsule

variable {Key Packet : Type*} {b : ℕ}

abbrev Slots (C : Capsule Key Packet b) := Fin (C.index.val+1)

abbrev length (C : Capsule Key Packet b) := C.index.val+1

abbrev volume (p : Finset (Capsule Key Packet b)) := ∑ j : p, j.val.length

instance instFinite [Finite Key] [Finite Packet] : Finite (Capsule Key Packet b) :=
  Finite.of_injective
    (β := Key × Σ i : Fin b, Fin (i.val+1) → Packet)
    (fun C => (C.key,⟨C.index,C.packets⟩))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)

/--
Encoding into a sparse multiset of rows, as an auxiliary for the
profile cardinality.
-/
def serialize (C : Capsule Key Packet b) : Multiset (Key × Fin b × Packet) :=
  ∑ i : C.Slots, {(C.key,i.castLE C.index.isLt,C.packets i)}

end Capsule

/-! ## Canonical presentation of bounded multisets

A vector of options lets us work with a fixed number of slots; it has
an ordering check. We parameterize by any linear order on symbols
including padding so, e.g., client code can compare encoded symbols.
-/

variable {I α : Type*} [Fintype I]

/-- Multiset of the non-padding symbols. -/
def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})

end Recut
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_HostSimulate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

variable {s : Scale}

namespace Sim
variable {A : Soup s}

/-! ## Soup charges in notes -/

/-! ## Legal payloads -/

def base (s : Scale) : s.pid := fun _ => false

/-! ## Complexity -/

/-! ## Input and packet correspondence -/

namespace Session

variable {S}

abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)

open Recut

/-! ## Checking the count -/

/-! ## Matching counts -/

end Session
end Sim

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_MesoSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certification of a mesoscopic partition

After the first compression in the diagonal argument the graph summed over
is large, with low but nonzero genus (coming from hypercube wiring by
cables). Here we want a certificate as in the bounded-scale separator, now
with the test and key functions themselves of low bit complexity.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-! ### Environment codec -/

/-! ### Specification -/

namespace Scale

/-- Name space. -/
abbrev mesoNames (s : Scale) := 2 ^ s.B (10^20)
/-- Shrink goal. -/
abbrev mesoShrink (s : Scale) := s.B (2*gap)
/-- Block size cap. -/
abbrev mesoSize (s : Scale) := s.B (10^950)
/-- Bit budget for the scheme. -/
abbrev mesoBudget (s : Scale) := s.B (10^100)
/-- Bit-combination width for Phase A certificates. -/
abbrev mesoWidth (s : Scale) := s.B 1000

end Scale

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchNetwork
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

abbrev Signal := ℕ × ℕ

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-- Bounded signal. -/
abbrev Msg (w : ℕ) := Label w × Label w

/-- Inputs on a list of boundary legs. -/
abbrev Bdy (w s : ℕ) := Fin s → Msg w

variable {w s : ℕ}

def send (a : Msg w) : Signal := (a.1, a.2)
def encode (x : Bdy w s) : Fin s → Signal := send ∘ x
def diag (i : Label w) : Signal := (i,i)

@[simp] theorem diag_swap (i : Label w) : (diag i).swap = diag i := rfl

def Fits (w : ℕ) (x : Signal) : Prop := x.1 < 2^w ∧ x.2 < 2^w

variable {d : ℕ}

/-! ## Cut compression -/

def splice (l : List (Fin s)) (x y : Bdy w s) : Bdy w s :=
  fun i => if i ∈ l then x i else y i

/-- At the given cut, a list of representative inputs generates every
slice with coefficients in {-1,0,1}. -/
def Spanned (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ rep : Label d → Bdy w s, ∀ x, ∃ c : Label d → ℤ,
    (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * c i

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchCut
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed generation on a cut

We use a dissociation argument to produce a small set of
representative inputs generating slices with signed coefficients.
This avoids basis arguments or explicit transition formulas for
interval contractions.

Specifically, consider a cut where the integer target is a sum of
separable pieces of bounded bit length. Slice relations can be tested
componentwise by testing *one* coordinate per piece, giving a
bounded-size summary vector. We take a maximal dissociated subset of
these vectors, working modulo a power of two chosen large enough;
its size is bounded in terms of the number of pieces and the bit
bound.
-/

section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

variable {w s : ℕ}

/-! ## Interval trees of cheap cuts

This is the elementary polygon triangulation idea (see also the
November release's `PlanarPatchTriangulation`); no explicit
triangulation is needed.
-/

def Noncrossing (chord : ℕ → ℕ → Prop) : Prop :=
  ∀ a i b j, a < i → i < b → b < j → chord a b → chord i j → False

/-- The chord (a,b) can coexist with all selected chords. -/
def Allowed (chord : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ i j, chord i j → (¬ (a < i ∧ i < b ∧ b < j)) ∧ (¬ (i < a ∧ a < j ∧ j < b))

variable {chord : ℕ → ℕ → Prop} {a b : ℕ}

/-- Boundary list over [a,b). -/
def interval (s a b : ℕ) : List (Fin s) := ((List.ofFn id).take b).drop a

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchPolygon
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polygon webs

A polygon is a partition function model with local state and strands
between sites (chords carry labels). This is where we will uncross
chords to straighten a patch.

We don't explicitly index local state at every site. Instead our
finite state spaces have a mix operation along every cut, analogous
to how at a cut we splice boundary inputs. Locality of endpoint
readouts, and multiplicativity of the kernel weight, are expressed
entirely via mixing.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

abbrev Slice := ℕ → Bool

structure Space where
  el : Type
  [finite : Fintype el]
  mix : Slice → el → el → el
  mix_mix S x y : mix S (mix S x y) (mix S y x) = x

attribute [instance] Space.finite

def Space.prod (X Y : Space) : Space where
  el := X.el × Y.el
  mix S x y := (X.mix S x.1 y.1, Y.mix S x.2 y.2)
  mix_mix _ _ _ := by simp [Space.mix_mix]

def Space.atom (α : Type) [Fintype α] (i : ℕ) : Space where
  el := α
  mix S x y := if S i then x else y
  mix_mix _ _ _ := by split <;> rfl

def Space.family {V : Type} (pos : V → ℕ) (α : V → Type) [Fintype (∀ v, α v)] : Space where
  el := ∀ v, α v
  mix S x y v := if S (pos v) then x v else y v
  mix_mix _ _ _ := by funext; beta_reduce; split <;> rfl

variable {X Y : Space} {α β : Type}

def Preserves (p : X.el → Y.el) : Prop :=
  ∀ S x y, p (X.mix S x y) = Y.mix S (p x) (p y)

def Local (i : ℕ) (f : X.el → α) : Prop :=
  ∀ S x y, f (X.mix S x y) = if S i then f x else f y

def SeparableAt (S : Slice) (g : X.el → ℤ) : Prop :=
  ∀ x y, g (X.mix S x y) * g (X.mix S y x) = g x * g y

def Separable (g : X.el → ℤ) : Prop := ∀ S, SeparableAt S g

lemma Local.pull {i : ℕ} {f : Y.el → α} (hf : Local i f)
    {p : X.el → Y.el} (hp : Preserves p) :
    Local i (fun x => f (p x)) := fun S x y => by beta_reduce; rw [hp, hf]

/-- Sorted edge. -/
@[ext] structure Edge (N : ℕ) where
  src : ℕ
  tgt : ℕ
  le : src ≤ tgt
  lt : tgt < N

variable {N : ℕ}

def Edge.code (e : Edge N) : Fin N × Fin N :=
  (⟨_, e.le.trans_lt e.lt⟩, ⟨_,e.lt⟩)

theorem Edge.inj : Function.Injective (@Edge.code N) := by
  intro e f h
  simpa [Edge.code, Edge.ext_iff] using h

instance instFintypeEdge : Fintype (Edge N) := Fintype.ofInjective _ Edge.inj

def Edge.cuts (S : Slice) (e : Edge N) : Bool := S e.src != S e.tgt

structure Strand (X : Space) (e : Edge N) where
  d : ℕ
  a : X.el → Label d
  b : X.el → Label d
  la : Local e.src a
  lb : Local e.tgt b

variable {e : Edge N}

def Strand.Ok (s : Strand X e) (x : X.el) : Prop := s.a x = s.b x

def pack (a b : ℕ) : Label a × Label b ≃ Label (a+b) :=
  Fintype.equivOfCardEq (by simp [Label,pow_add])

/-- Web puts a strand (possibly width zero) on every edge. -/
structure Web (N : ℕ) (X : Space) where
  strand : (e : Edge N) → Strand X e

namespace Web
variable (W : Web N X)

def d (e : Edge N) := (W.strand e).d

def Ok (x : X.el) : Prop := ∀ e, (W.strand e).Ok x

def cost (f : Edge N → ℕ) : ℕ := ∑ e, W.d e * f e

def pull {p : Y.el → X.el} (hp : Preserves p) : Web N Y :=
  ⟨fun e => ⟨_, _, _, (W.strand e).la.pull hp, (W.strand e).lb.pull hp⟩⟩

/-- Read off the labels on all strands crossing the cut. -/
abbrev Tag (S : Slice) :=
  (p : {e : Edge N // e.cuts S}) → Label (W.d p)

variable (S : Slice)

def tag (x : X.el) : W.Tag S :=
  fun p => (W.strand p).a x

variable {S}

/-- Fat strand at width k. -/
def Fat (k a b : ℕ) : Prop :=
  ∃ e, e.src = a ∧ e.tgt = b ∧ k ≤ W.d e

end Web

/-- Incidence weight for load (loops count twice). -/
def inc (i : ℕ) (e : Edge N) : ℕ :=
  (if i = e.src then 1 else 0) + (if i = e.tgt then 1 else 0)

def band (a b : ℕ) : Slice := fun i => decide (a ≤ i ∧ i < b)

/-- Energy per bit on a strand. -/
def potential (e : Edge N) : ℕ :=
  (e.tgt - e.src) * (N - (e.tgt - e.src))

def terminal (w s : ℕ) : Space := Space.family (@Fin.val s) (fun _ => Msg w)

abbrev Joint (w s : ℕ) (X : Space) := (terminal w s).prod X

/-- Polygon with N sites and s terminals. -/
structure Polygon (N w s : ℕ) where
  Ω : Space
  web : Web N (Joint w s Ω)
  g : (Joint w s Ω).el → ℤ
  sep : Separable g

namespace Polygon

variable {w s : ℕ} (P : Polygon N w s)

open Classical in
def eval (x : Bdy w s) : ℤ :=
  ∑ y : P.Ω.el, if P.web.Ok (x,y) then P.g (x,y) else 0

structure Small (C : ℕ) : Prop where
  card : Fintype.card P.Ω.el ≤ 2^(C*w)
  weight : ∀ z, |P.g z| ≤ 2^(C*w)
  load : ∀ i, P.web.cost (inc i) ≤ 32*w

def energy := P.web.cost potential

end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchInitial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initial polygon

A patch gives a polygon, with strands imposing edge matches and
leg signals. Vertex sites may overlap terminal sites; this only helps
locality. We use s ≤ 4K and a polygon of 4K sites.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {N w : ℕ} {X : Space}

def hit (i : ℕ) (p : ℕ) : ℕ := if i = p then 1 else 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchUncross
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uncrossing polygons

Given a polygon that fails fat-noncrossing, we extract the two
fat strands. They are on the diagonals of a square of sites.
Then, for each term of a crossing replacement, we can install
the new strands along sides of the square and update the states
and weight kernel. This gives a new polygon of strictly lower
energy. Load does not increase at any site, though weight and
state bounds might deteriorate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

/-- Four sites in increasing order. -/
structure Quad (N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < N

variable {N w s k : ℕ}

namespace Quad
variable (q : Quad N)

def e13 : Edge N :=
  ⟨q.a, q.c, (q.ab.trans q.bc).le, q.cd.trans q.bound⟩
def e24 : Edge N :=
  ⟨q.b, q.d, (q.bc.trans q.cd).le, q.bound⟩

def e12 : Edge N :=
  ⟨q.a, q.b, q.ab.le, q.bc.trans (q.cd.trans q.bound)⟩
def e34 : Edge N :=
  ⟨q.c, q.d, q.cd.le, q.bound⟩
def e23 : Edge N :=
  ⟨q.b, q.c, q.bc.le, q.cd.trans q.bound⟩
def e14 : Edge N :=
  ⟨q.a, q.d, (q.ab.trans (q.bc.trans q.cd)).le, q.bound⟩

def cross (f : Edge N → ℕ) := f q.e13 + f q.e24
def horiz (f : Edge N → ℕ) := f q.e12 + f q.e34
def vert (f : Edge N → ℕ) := f q.e23 + f q.e14

end Quad

namespace Polygon

variable {P : Polygon N w s}

abbrev All (P : Polygon N w s) := Joint w s P.Ω

structure Spot (P : Polygon N w s) (k : ℕ) where
  q : Quad N
  a : P.All.el → Label k
  b : P.All.el → Label k
  c : P.All.el → Label k
  d : P.All.el → Label k
  la : Local q.a a
  lb : Local q.b b
  lc : Local q.c c
  ld : Local q.d d
  core : Web N P.All
  ok (z) : P.web.Ok z ↔ core.Ok z ∧ a z = c z ∧ b z = d z
  cost (f) : P.web.cost f = core.cost f + k * q.cross f

namespace Spot
variable (spt : P.Spot k)

open Classical in
def kernel (z : P.All.el) : ℤ := if spt.core.Ok z then P.g z else 0

def test (z : P.All.el) : ℤ :=
  if spt.a z = spt.c z ∧ spt.b z = spt.d z then 1 else 0

def resolved (t : Term k) (z : P.All.el) : ℤ :=
  t.contract (spt.a z) (spt.b z) (spt.c z) (spt.d z)

/-! Auxiliary endpoint states, in square order. -/

variable (t : Term k)

abbrev Color := Label t.u × Label t.v
abbrev Tuple := Color t × Color t × Color t × Color t

def aux : Space :=
  (Space.atom (Color t) spt.q.a).prod
    ((Space.atom (Color t) spt.q.b).prod
      ((Space.atom (Color t) spt.q.c).prod (Space.atom (Color t) spt.q.d)))

/-- Constraints on new strands. -/
def linked (r : Tuple t) : Prop :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

def weight (z : P.All.el) (r : Tuple t) : ℤ :=
  t.t₁ (spt.a z) r.1.1 r.1.2 *
  t.t₂ (spt.b z) r.2.1.1 r.2.1.2 *
  t.t₃ (spt.c z) r.2.2.1.1 r.2.2.1.2 *
  t.t₄ (spt.d z) r.2.2.2.1 r.2.2.2.2

/-! ## The new polygon -/

abbrev AuxΩ := P.Ω.prod (spt.aux t)
abbrev New := Joint w s (spt.AuxΩ t)

def fst (z : (spt.New t).el) : P.All.el := (z.1,z.2.1)
def snd (z : (spt.New t).el) : Tuple t := z.2.2

def newKernel (z : (spt.New t).el) : ℤ :=
  P.g (spt.fst t z) * spt.weight t (spt.fst t z) (spt.snd t z)

end Spot
end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchStraighten
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straightening

Induct on energy / strand chunk size. Each uncrossing step
calls the crossing rule at a prescribed precision, then applies the
induction at higher precision chosen to absorb both term count and
height. This yields the pre-clipping approximation by narrow pieces,
without exponent bounds.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

/-! ## Precision calculus -/

def Below (k : ℤ) (x : ℝ) := |x| ≤ (2:ℝ)^k
def Above (k : ℤ) (x : ℝ) := ∃ z : ℤ, x = (2:ℝ)^k * z

def Almost (m : ℕ) (x y : ℝ) : Prop :=
  ∃ z, Above m z ∧ Below (-(m:ℤ)) (x-y-z)

open Filter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchFinish
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
variable {V : Type}
  (w : ℕ)

def Legal (x : Fin s → ℕ × ℕ) : Prop := ∀ i, Fits w (x i)

end mask

end Patch

open Patch Filter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SocketCharge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {w : ℕ}
  {k : ℕ}

/-! ## Sparsity across groups -/

theorem sum_filter_post {Y M : Type*} [AddCommMonoid M] (m : Multiset Y)
    (p : Y → Prop) [DecidablePred p] (f : Y → M) :
    ((m.filter p).map f).sum = (m.map (fun y => if p y then f y else 0)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    by_cases h : p y <;> simp [h, ih]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseALoom
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From map sums to a multiset format

We use an intermediate between the host evaluated by compressed slabs
and the phase-A sparse soup to which we'll reduce it. It keeps the
structure of the maps but is still evaluated entirely on multisets. It
will let us handle all of the mechanics around mesoscopic separators
and certifying them independently of the host.

* A loom specifies a sum over multisets of vertex labels which *can be*
  woven into a map passing radius-one checks. There are some additional
  additive constraints: in particular some of the vertices are marked
  to represent inputs and all inputs must be represented once.
* Regularity condition: each valid multiset can in fact be woven uniquely,
  all vertex labels distinct and a minor sparsity bound holds on the map.
* Then we can add partition certificates (labeling each vertex also with
  peer environment), and re-express in soup format. This file handles
  semantics, using essential uniqueness to preserve the sum exactly.
  We also deduce sparsity; complexity is handled separately.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

abbrev Scale.loomCap (s : Scale) := s.N * s.B (peak + 10^20)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseA
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PhaseA

open Classical

variable {s : Scale}

set_option exponentiation.threshold 6000

abbrev z := peak + 10^10

end PhaseA

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, "Diagonal assembly" (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ## Canonical serialization of sparse vectors -/

/-! ## Public summary coordinates -/

variable (s : Scale)

/-- Fan-in budget for local recognition before the recut. -/
abbrev width := s.B 1000
/-- Cost budget for local recognition before the recut. -/
abbrev fuel := s.B (10^200)

/-- Group row-count bound. -/
abbrev block := s.B (10^950)
/-- Upper bound on packets per group. -/
abbrev packetLimit := s.B (10^960)
/-- Bit length budget for packet amounts. -/
abbrev amountFuel := s.B (10^220)
/-- Total volume (number of packets) budget. -/
def quota := 3 * (s.N * s.B (peak-gap))

abbrev Index := Fin (packetLimit s)
abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)

/-- Extra public coordinates: cardinality, exponent, negative exponent. -/
abbrev Extra := Option Bool

def extra (c e ne : ℤ) : Extra → ℤ
  | none => c
  | some true => e
  | some false => ne

/-- Supply a fixed charge from one pid. -/
def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0

/-! ## Encoding budget and profile entropy -/

/-- Bits per packet slot. -/
abbrev tape := s.B (10^230)
/-- Compression budget exponent. -/
def recutIndex := peak - gap / 2
/-- Total bits budget. -/
def volume := s.N * s.B recutIndex

variable {s}

/-- Terminals for a job of this length. -/
def terminals (n : Index s) := (n.val+1) * tape s

abbrev Terminals (n : Index s) := Fin (terminals n)

def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SoupCalculus
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More emission calculus

Derived costs for:
* case splits,
* addressing,
* testing a whole sparse image is zero.

See `SoupFast`. As in `DSL`, correctness is required only for signals
on the state type. These lemmas are especially for use in the
second cut in the tensor diagonal; near-linear costs are not needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

variable {σ τ C : Type}
variable {w k l m : ℕ}

namespace Codec.Emits

variable {q : σ → C → ℤ}

def evalCost (n k l : ℕ) := k * ((k+k+2) * (n*(l+k+2) + k + 3))

def zeroCost (n k : ℕ) := k * ((k+k+2) * (evalCost n k k + 2) + 1)

end Codec.Emits

/-! ### Case splits on tagged codecs -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding a compressed job execution by a multiset of rows

At a worker (given by the key and capsule length), we have a kit.
Rows are kit records, with one extra packet field. On a successful
kit execution, packets decorate designated terminal records, one
per slot (all other packet fields are blank). Each of these terminals
also acts as an **anchor**, enforcing consistency of *all* exposed
bits in its slot with the encoding of its key and packet.

Here we give additive charges for verifying an individual worker,
and prove faithful encoding and decoding (`Stage.emit`,
`Stage.faithful`, `Stage.decode`).

We keep the row structure flat so that the eventual variable-length
libraries, with a huge number of workers, will still have fast
*per-row* descriptions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

namespace Stage

/-! ## Reading fields off terminal records -/

variable {n : Index s}

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

def vote (z a : Bool) : ℤ := if z = a then 1 else 0

/-! ## Checking the knitting, on padded colors -/

/-! ## Combining local checks -/

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorProgress
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Merging parts by heavy arcs

Given a connected partition p (i.e., each part is connected), merge according
to a star forest on the quotient, via an idempotent f on part names. Each
merger must use an arc whose weight (number of parallel edges) is "heavy" for
the source: at least a constant fraction of its load, where

    load = boundary degree + size / Q.

This ensures the loads are controlled (hence sizes are, too). Choose the stars
greedily, in descending load order, each part becoming a center just if no
earlier center has enough parallel edges to it. Then all arcs between distinct
centers are light for *both* endpoints. A layer-cake argument exploits sparsity
of simple minors to bound the total weight of these arcs by a small fraction of
all crossing darts plus error. The incident weight at non-centers is controlled
by progress: charging it to the heavy merging arcs. Thus the cross-edge count
decreases geometrically to a floor.

Here we prove the requisite estimates for one round. To keep everything
integral the `load` definition is scaled by Q throughout.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator

open Finset

variable {V I : Type}

variable [DecidableEq I] [Fintype V]

def vol (p : V → I) (i : I) : ℕ := ∑ v, if p v = i then 1 else 0

variable {n p : V → I}

theorem vol_card (p : V → I) (i) : vol p i = Nat.card {v // p v = i} := by
  simp [vol, Nat.card_eq_fintype_card, Fintype.card_subtype]

variable [Fintype I]

variable {f : I → I} {Q : ℕ}

omit [DecidableEq I] in
theorem layer (m : ℕ) (a : I → ℕ) (ha : ∀ i, a i ≤ m) :
    ∑ i, a i = ∑ t ∈ range m, (univ.filter fun i => t < a i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←card_filter]
  have : (range m).filter (· < a i) = range (a i) := by
    ext
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun e => lt_of_lt_of_le e (ha i))
  rw [this, card_range]

/-! ## Iterating -/

theorem decay (x : ℕ → ℕ) (F b : ℕ)
    (h : ∀ i < 4096 * b, x i + 4096 * x (i+1) ≤ 4096 * x i + F) :
    2^b * (x (4096 * b) - F) ≤ x 0 := by
  let y := fun i => x i - F
  have hy (i) (hi : i < 4096 * b) :
      y i + 4096 * y (i+1) ≤ 4096 * y i := by
    have := h i hi
    dsimp [y]
    omega
  have iter (j i) (hij : j + i ≤ 4096 * b) :
      i * y (j+i) + 4096 * y (j+i) ≤ 4096 * y j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := hy (j+i) (by omega)
      have mono := Nat.mul_le_mul_left i
        (show y (j+i+1) ≤ y (j+i) by omega)
      specialize ih (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      omega
  suffices ∀ b' ≤ b, 2^b' * y (4096*b') ≤ x 0 from this b le_rfl
  intro b' hb'
  induction b' with
  | zero => simp [y]
  | succ b' ih =>
    rw [pow_succ, mul_assoc, Nat.mul_succ]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (ih (by omega))
    have := iter (4096*b') 4096 (by omega)
    omega

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

abbrev Trial := Fin 1024

variable {M : ℕ}

def Hit (fallback : Fin M) (k : Trial) (d : ℕ) (x : Fin M) (below mass : ℕ) : Prop :=
  (d = 0 → x = fallback) ∧
  (d ≠ 0 → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * (below + mass))

section histogram
variable (w : Fin M → ℕ)

def below (x : Fin M) : ℕ := ∑ j, if j < x then w j else 0

theorem below_plus (x : Fin M) :
    below w x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [below, show w x = ∑ j, if j = x then w j else 0 by simp, ←sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> omega

theorem below_lt {x y : Fin M} (h : x < y) : below w x + w x ≤ below w y := by
  rw [below_plus]
  exact sum_le_sum fun j _ => by split_ifs <;> omega

end histogram

def Pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) (x : Fin M) : Prop :=
  ((∀ k, ¬P k) ∧ x = i) ∨
  ∃ k, P k ∧ x = q k ∧ ∀ l, P l → k ≤ l

theorem pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) :
    ∃! x, Pick i q P x := by
  by_cases h : ∃ k, P k
  · obtain ⟨k, hk, min⟩ := wellFounded_lt.has_min {k | P k} h
    refine ⟨q k, .inr ⟨k, hk, rfl, fun l hl => not_lt.mp (min l hl)⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
    · exact (no k hk).elim
    · rw [le_antisymm (min' k hk) (not_lt.mp (min l hl))]
  · have := not_exists.mp h
    simp [Pick, this]

/-- Greater load, then lower name first. -/
abbrev Before (i j : Fin M) (h h' : ℕ) := h' < h ∨ (h = h' ∧ i < j)

theorem before_wf (h : Fin M → ℕ) :
    WellFounded (fun i j => Before i j (h i) (h j)) := by
  let r i j := Before i j (h i) (h j)
  have : IsTrans _ r := ⟨by intros; unfold r Before at *; omega⟩
  have : Std.Irrefl r := ⟨by intros; unfold r Before at *; omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl r

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorGraded
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# DSL bookkeeping with coarse grades

Take a sequence of fuel budgets, growing by (at least) a fixed power per
grade. We can infer the cost grade of a DSL expression as we build it up,
and typically only have to insert explicit budget proofs at the leaves,
or when changing grades. Thread width bounds along (for codec lengths, and
bit widths of quantities).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Graded

structure Budget where
  w : ℕ
  fuel : ℕ → ℕ
  big (n : ℕ) : 4096 ≤ fuel n
  pow (n : ℕ) : fuel n ^ 32 ≤ fuel (n+1)

end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Round
open Function Finset

variable {M : ℕ}

/-- Next key, volume, degree and quantiles. -/
abbrev Header (M : ℕ) := Fin M × Fin (M+1) × Fin (4*M+1) × (Trial → Fin M)

def volOf (a : Header M) : ℕ := a.2.1.val
def degOf (a : Header M) : ℕ := a.2.2.1.val
def targetsOf (a : Header M) := a.2.2.2
def loadOf (Q : ℕ) (a : Header M) := Q * degOf a + volOf a

/-- None: degree. Others respectively: strictly below the quantile; equal;
equal and eligible. -/
abbrev DartStat := Option (Trial ⊕ Trial ⊕ Trial)

/-- None: volume. -/
abbrev Stat := Option DartStat

abbrev less (k : Trial) : DartStat := some (.inl k)
abbrev mass (k : Trial) : DartStat := some (.inr (.inl k))
abbrev eligible (k : Trial) : DartStat := some (.inr (.inr k))

def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) :
    DartStat → Prop
  | none => True
  | some (.inl k) => j < targetsOf a k
  | some (.inr (.inl k)) => j = targetsOf a k
  | some (.inr (.inr k)) => j = targetsOf a k ∧
      Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j

def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) : Prop :=
  volOf a = z none ∧ degOf a = z (some none) ∧
  (∀ k, Hit i k (degOf a) (targetsOf a k)
    (z (some (less k))) (z (some (mass k)))) ∧
  Pick i (targetsOf a) (fun k => loadOf Q a < 1024 * Q * z (some (eligible k))) a.1

variable {V : Type}
  [Fintype V]
  (p : V → Fin M)
  (Q : ℕ)
  (h : Fin M → Header M)

/-! ## Local certificate -/

variable {G p}

variable {n : V → Fin M}

def expn := 1028 + 30 * 3074

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorMeso
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Graded

set_option exponentiation.threshold 6000

namespace Separator.Fast

variable (s : Scale)

abbrev base := (10:ℕ)^24

set_option maxRecDepth 4000000 in
def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (show 4096 ≤ s.B base by exact (by exact (@Nat.le_trans (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 4096))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000))))))).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]

abbrev Q := s.B (10^902)
abbrev depth := (10^905) * s.T

end Separator.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_SplitPower
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Split powers

Coordinates for the degree-`j` term of `(a+t*b)^{⊗ n}`. These are used for vanishing
to high multiplicity against an integral linear functional.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Polynomial Finset

section SplitPower
variable {I R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Coefficient of degree `j` in `(a+t*b)^{⊗ n}`. -/
def splitPower (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j

end SplitPower

section SplitDot
variable {I R S : Type*} [Finite I] [CommRing R] [CommRing S] {n : ℕ}

/-- Pair a split power with an integral functional `f`. -/
def splitDot (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  letI := Fintype.ofFinite (Fin n → I)
  ∑ i, (f i : R) * splitPower n j a b i

/-- Vanishing to order strictly greater than `θ*n` at `a` in direction `b`. -/
def PairVanishes (f : (Fin n → I) → ℤ) (θ : ℝ) (a b : I → R) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ θ * n → splitDot f j a b = 0

end SplitDot

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Layout
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-! ## Tensor products -/

/-! ## Shared labels -/

open Classical

def triple (X K : Type) [Zero K] [One K] : X × X × X → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0

/-- Diagonal across the indices `I`. For empty `I` we set this to 1
(even when the label set is empty). -/
def shared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Price
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-- Half the perimeter. -/
def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-- A lift from a raw format to a tensor format. Allows auxiliary
resources (such as catalysts); the lift reads a single entry at a time. -/
structure EntryLift (I X : Type) where
  row : X → I
  sign : X → ℤ
  bound (x : X) : |sign x| ≤ 1

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_LaurentSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

structure LaurentLift (I X : Type) extends EntryLift I X where
  degree : X → ℤ

namespace LaurentLift

variable {I X : Type} (E : LaurentLift I X)

def eval (t : ℂ) (T : I → ℂ) : X → ℂ :=
  fun x => t ^ E.degree x * E.sign x * T (E.row x)

def leading (T : I → ℂ) : X → ℂ :=
  fun x => if E.degree x = 0 then E.sign x * T (E.row x) else 0

end LaurentLift

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_Separation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The mesh separator

Start in an integral coordinate format with a target `Y` and complex
subspace `S`. If `Y` cannot be approximated by integer points of `S`
divided by `D`, modulo a large `Q`, then a short integral separator
`f` exists. This is inhomogeneous lattice transference. In addition, `f`
vanishes on algebraic-integer points of small house whose conjugates
lie in `S`. Indeed `f` evaluates there to an algebraic integer divisible
by `DQ`, and we control the absolute value in all conjugates.

In the restricted variant, targetting a real point, the Q-obstruction is
only needed *inside* a second subspace T containing S. The short real probe
agrees with an integral probe on T's integral points. To see this one
extends a functional on a saturated sublattice. Vanishing still works:
on each conjugate of the atom, the real probe agrees with the integral one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I : Type} [Fintype I]

omit [Fintype I] in
lemma points_zero (T : Submodule ℂ (I → ℂ)) :
    (fun i => ((0 : I → ℤ) i : ℂ)) ∈ T := by
  simp only [Pi.zero_apply, Int.cast_zero]
  exact T.zero_mem

/-- The mesh lattice. -/
def mesh (S T : Submodule ℂ (I → ℂ)) (D Q : ℤ) : AddSubgroup (I → ℝ) where
  carrier := {x | ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
    ∀ i, x i = (z i : ℝ) / D + Q * d i}
  zero_mem' := ⟨0, 0, points_zero _, points_zero _, by simp⟩
  add_mem' := by
    rintro x y ⟨z, d, hz, hd, hx⟩ ⟨w, c, hw, hc, hy⟩
    refine ⟨z+w, d+c, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Int.cast_add]
      exact S.add_mem hz hw
    · simp only [Pi.add_apply, Int.cast_add]
      exact T.add_mem hd hc
    · intro i
      simp only [Pi.add_apply, Int.cast_add, hx, hy, add_div]
      ring
  neg_mem' := by
    rintro x ⟨z, d, hz, hd, hx⟩
    refine ⟨-z, -d, ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact S.neg_mem hz
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact T.neg_mem hd
    · intro i
      simp only [Pi.neg_apply, Int.cast_neg, hx]
      ring

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Price_Sums
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩

theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩

open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_Symmetric
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Span compression for symmetric tensors; Zariski price lemma

Tensors here are just arrays of coefficients indexed by words. We need
the usual facts on symmetric tensors (invariants, not coinvariants):
dimension grows polynomially with degree, and they are spanned by pure
powers over an infinite field.

This gives span compression, and the Zariski price lemma via the block
criterion. We use the Zariski power-span argument from the November
release of OpenAI, and the same histogram idea as in
`OAI/LinearAlgebra/SpectralBooks/PowerSpanDimension.lean`, here for general
symmetric tensors (not necessarily presented as combinations of pure powers).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor

variable {I K : Type} {n : ℕ}

/-- Symmetry of a tensor, i.e., invariance under permutations of the copies. -/
def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w

section Linear
variable [Field K]

def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) where
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl
  add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)

open MvPolynomial

end Linear

open Filter

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_Multiplicity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {I X : Type}
variable {E : LaurentLift I X} {n : ℕ}

/-! ## Extracting a Laurent coefficient by span -/

namespace LaurentLift
variable (E) (n)

def grade (x : Fin n → X) : ℤ := ∑ k, E.degree (x k)

end LaurentLift

/-! ## Mesh obstruction -/

/-! ## Low-order split powers -/

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_SplitPowerLocal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates for split powers

The main estimate: if `f` vanishes to high order at a pair, and a small perturbation is
added to its base point, then `f` remains small through somewhat fewer terms. We gain
the smallness of the perturbation raised to the number of terms lost.

All bounds are in natural log scale. The parameter `c` below is 1 in archimedean estimates,
and may be 0 in nonarchimedean estimates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Finset

/-- A switch: 1 to use general triangle inequalities, or 0 in the ultrametric case. -/
@[expose] def ArchCost (K : Type*) [NormedField K] (c : ℝ) : Prop :=
  c = 1 ∨ (c = 0 ∧ IsUltrametricDist K)

open Polynomial

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Dual_TorusInterpolation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual.TorusInterpolation

/-! # Interpolating from roots of unity -/

variable {K I : Type}

abbrev Poly (K : Type) := MvPolynomial K ℤ

open MvPolynomial

/-- The complex specializations we test. -/
def Torus (φ : Poly K →+* ℂ) : Prop :=
  ∀ k, ‖φ (X k)‖ = 1

/-- Recover entries over K. -/
def specialize (K : Type) [CommRing K] : Poly K →+* K :=
  eval₂Hom (Int.castRingHom K) id

variable {Price : (I → ℂ) → ℝ → Prop} {B p q : ℝ}

def ProbeOK (Price : (I → ℂ) → ℝ → Prop) (B p : ℝ)
    (a : I → Poly K) : Prop :=
  ∀ φ : Poly K →+* ℂ, Torus φ →
    (∀ i, ‖φ (a i)‖ ≤ (2:ℝ)^B) ∧ Price (φ ∘ a) p

end OAI.NumberTheory.Transcendence.Tensor.Dual.TorusInterpolation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Price_Width
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharing at half the perimeter

A common variable on the vertices of a polygon can be supplied at cost
(half the perimeter) times its size in bits. Our proof goes through
a simple wire *degeneration*.

Amplify and break the variable into (intercept, slope). Choose one closing
edge and send slope across that edge. On the remaining path, on edge j send
"intercept + j * slope". This by itself would admit inconsistent choices of
the variable; to repair it, penalize the square of the deviation of the slope
read at each vertex from the closing-edge slope. The *total* penalty can be
priced into local factors by telescoping (thus no need to communicate the
closing-edge slope to everyone). In the limit only the diagonal survives.

We expose here the resulting `Width` API, including the important case of
a triangle. We also provide the `Band` API for simple network upper
bounds via delivering information to a site.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical

/-! ### Sharing restrictions -/

/-! ### Specializing a Laurent weighting -/

/-! ### Intercept-slope construction -/

namespace SharingCycle

variable {n q : ℕ}

abbrev Label (q : ℕ) := Fin q × Fin q

/-- A position on a line determined by a label. -/
def atTime (x : Label q) (i : ℕ) : ℕ := x.1.val + i*x.2.val

abbrev Track (n q : ℕ) := Fin ((n+2)*q)

def packet (i : Fin n) (x : Label q) : Track n q :=
  ⟨atTime x (i.val+1), by
    unfold atTime
    calc
      _ < q + (n+1)*q := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _ := by ring⟩

abbrev Scene (n q : ℕ) := Fin (n+1) → Label q

/-- Nonzero entry of the wire restriction. -/
def valid (x : Scene n q) : Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i : Fin n, packet i (x i.castSucc) = packet i (x i.succ)

/-- Penalty via local terms. Last two terms are boundary terms. -/
def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))

variable (f : Fin (n+1) → S)

def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)

end SharingCycle

/-! ### Amplification -/

variable {n : ℕ}

/-- Semiperimeter of a polygon. -/
def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2

/-! ### Short polygons -/

/-! ### Band: delivering data to a site

For network upper bounds where a site requires several inputs at once and
indices are moved among sites.
-/

/-! ### Finiteness and closedness -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_AmplifierSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-- A zero-one scalar. -/
def ind (P : Prop) : ℂ := if P then 1 else 0

@[simp] theorem ind_true : ind True = 1 := by simp [ind]

@[simp] theorem ind_false : ind False = 0 := by simp [ind]

/-- The weakest confusability relation we'll use: equal or both on the ideal support. On arrays
we'll typically use this *pointwise*. -/
def Confusable (P : X → Prop) (x x' : X) : Prop :=
  x = x' ∨ (P x ∧ P x')

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_Labels
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
  {T : X → ℂ}
  {U : Y → ℂ}
  {V : Z → ℂ}

/-! ## Packing grids

We will have a single-label amplifier using an R-by-R grid of inputs,
and producing R copies of fixed wires. Input placements have offsets
running through a grid adapted to the label triangle. We arrange a
product grid over all labels: along each slice we can run the amplifier
for that label, by taking the offsets from the other grids into account
as a translation.
-/

abbrev Cell (R : ℕ) := Fin R × Fin R

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_Grid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grid routing: combinatorics

We give an explicit triangular-grid protocol, as our variant
of the lattice packing and unique routing idea for shared labels
(OpenAI, *Robust Euclidean Tensor Costs and Coefficient Lower Bounds
for Arithmetic Circuits*, in particular section “Correlation with
products of shared labels” and subsection “Shared labels with a
divisible error”). Instead of the parity box and boundary flux,
we can extract straight wires directly by pairing with reflected
triangles.
Here it's convenient to use a full parallelogram, with extra
halo triangles on two sides.

In the ideal configuration there is one variable per face (up
triangle or down triangle). The paths are straight lines along
edges. The signal on a path is constrained to be the difference
“up minus down” at each step. This lets the signal travel the
whole path by purely local rules applied separately at vertices,
given access to triangle sharings.

All path signals can be chosen independently, and determine the
face variables uniquely with a pinning. We give a discrete integration
formula. The variables lie in any abelian group.

In the protocol itself the up triangles are *inputs*, so the
three legs can in fact be independent. Thus we keep a separate
variable for the path signal at each vertex. The constraints are
additive, so uniqueness on ideal configurations also gives uniqueness
when the *difference* of two inputs is ideal.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

/-! ## Triangles and sides -/

variable {R : ℕ}

inductive Leg
  | a | b | c

inductive Side
  | h | v | d

/-- Four families of paths. -/
inductive Tag
  | h | v | upper | lower
  deriving DecidableEq

instance instFintypeTag : Fintype Tag where
  elems := {.h, .v, .upper, .lower}
  complete x := by cases x <;> decide

abbrev Point := ℕ × ℕ

/-- We draw the grid with vertex coordinates shifted up by one. -/
def shift (p : Point) : Point := (p.1, p.2 + 1)

/-- Corners of an up triangle: SW, SE, NE. -/
def up (c : Cell R) : Leg → Point
  | .a => (c.1.val, c.2.val + 1)
  | .b => (c.1.val + 1, c.2.val + 1)
  | .c => (c.1.val + 1, c.2.val + 2)

/-- Index of the down triangle meeting a side of an up triangle. -/
def neighbor (c : Cell R) : Side → Cell (R+1)
  | .h => (c.1.castSucc, c.2.castSucc)
  | .v => (c.1.succ, c.2.succ)
  | .d => (c.1.castSucc, c.2.succ)

/-- Only include down triangles incident to an up triangle. -/
abbrev Down (R : ℕ) := { d : Cell (R+1) // ∃ c s, neighbor c s = d }

def opp (c : Cell R) (s : Side) : Down R := ⟨_, c, s, rfl⟩

/-- Corners of a down triangle: SW, NW, NE. -/
def down (d : Down R) : Leg → Point
  | .a => (d.val.1.val, d.val.2.val)
  | .b => (d.val.1.val, d.val.2.val + 1)
  | .c => (d.val.1.val + 1, d.val.2.val + 1)

/-- First and second endpoint (false and true) of a step on the
up triangle and on the down triangle. -/
def Side.pos : Side → Bool → Leg
  | .h => fun b => if b then .b else .a
  | .v => fun b => if b then .c else .b
  | .d => fun b => if b then .c else .a

def Side.neg : Side → Bool → Leg
  | .h => fun b => if b then .c else .b
  | .v => fun b => if b then .b else .a
  | .d => fun b => if b then .c else .a

/-! ## Paths -/

def Tag.side : Tag → Side
  | .h => .h
  | .v => .v
  | .upper | .lower => .d

abbrev Line (R : ℕ) := Fin R × Tag

namespace Line

def side (p : Line R) := p.2.side

/-- The length-zero lower diagonal is included. -/
def len : Line R → ℕ
  | (_, .h) | (_, .v) => R
  | (k, .upper) => R - k.val
  | (k, .lower) => k.val

/-- Coordinate before the shift. -/
def coord : Line R → ℕ → Point
  | (k, .h), n => (n, k.val)
  | (k, .v), n => (k.val + 1, n)
  | (k, .upper), n => (n, k.val + n)
  | (k, .lower), n => (R - k.val + n, n)

def cell : (p : Line R) → Fin p.len → Cell R
  | (k, .h), i => (i, k)
  | (k, .v), i => (k, i)
  | (k, .upper), i =>
      have : i.val < R - k.val := i.isLt
      (⟨i.val, by omega⟩, ⟨k.val + i.val, by omega⟩)
  | (k, .lower), i =>
      have : i.val < k.val := i.isLt
      (⟨R - k.val + i.val, by omega⟩, ⟨i.val, by omega⟩)

def endpoint {n : ℕ} (i : Fin n) : Bool → Fin (n + 1)
  | false => i.castSucc
  | true => i.succ

/-- Index within a direction. -/
def idx : Line R → ℕ
  | (k, .h) | (k, .v) | (k, .lower) => k.val
  | (k, .upper) => R + k.val

end Line

def intercept (c : Cell R) : Side → ℕ
  | .h => c.2.val
  | .v => c.1.val
  | .d => R + c.2.val - c.1.val

/-! ## Face potentials -/

variable {A : Type}

def origin [NeZero R] : Cell R := (0, 0)

/-! ## Protocol variables -/

abbrev Tri (A : Type) := A × A × A

def Leg.read : Leg → Tri A → A
  | .a => Prod.fst
  | .b => fun t => t.2.1
  | .c => fun t => t.2.2

def diag (x : A) : Tri A := (x, x, x)

def Diagonal (t : Tri A) : Prop := t.1 = t.2.1 ∧ t.1 = t.2.2

abbrev Input (R : ℕ) (A : Type) := Cell R → Tri A

abbrev Output (R : ℕ) (A : Type) := Fin R → Tag → A × A

abbrev Aux (R : ℕ) (A : Type) :=
  (Down R → Tri A) × (∀ p : Line R, Fin (p.len + 1) → A)

def Ideal (x : Input R A) : Prop := ∀ c, Diagonal (x c)

def Paired (z : Output R A) : Prop := ∀ k t, (z k t).1 = (z k t).2

variable [AddCommGroup A] [NeZero R]

/-- Matching at a step endpoint. -/
def Match (x : Input R A) (a : Aux R A) (p : Line R) (i : Fin p.len) (b : Bool) :
    Prop :=
  a.2 p (Line.endpoint i b) =
    (p.side.pos b).read (x (p.cell i)) -
      (p.side.neg b).read (a.1 (opp (p.cell i) p.side))

/-- Protocol constraints. -/
def Valid (x : Input R A) (z : Output R A) (a : Aux R A) : Prop :=
  -- local: pinning and matching
  ((x origin).1 = 0 ∧ ∀ p i b, Match x a p i b) ∧
  -- down triangles
  (∀ d, Diagonal (a.1 d)) ∧
  -- connections
  ∀ p : Line R, (z p.1 p.2).1 = a.2 p 0 ∧ (z p.1 p.2).2 = a.2 p (Fin.last _)

end OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_Table
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-- An element of `2 ^ d * ℤ`. -/
def DivBy (z : ℂ) (d : ℤ) : Prop :=
  ∃ c : ℤ, z = (2 : ℂ) ^ d * c

/-! ## Table powers -/

/-- A table of tensors with row exponents (archimedean estimates
for row sums) and column exponents (divisibility in the column). -/
structure Table (I J X : Type) where
  z : I → J → X → ℂ
  a : I → ℝ
  d : J → ℤ

namespace Table

variable {I J X K : Type}

def row (T : Table I J X) [Fintype J] (i : I) (x : X) : ℂ :=
  ∑ j, T.z i j x

def total (T : Table I J X) [Fintype I] [Fintype J] (x : X) : ℂ :=
  ∑ i, T.row i x

def Arch (T : Table I J X) [Fintype J] : Prop :=
  ∀ i x, ‖T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i)

def Divisible (T : Table I J X) : Prop :=
  ∀ i j x, DivBy (T.z i j x) (T.d j)

def power (T : Table I J X) (K : Type) [Fintype K] :
    Table (K → I) (K → J) (K → X) where
  z i j x := ∏ k, T.z (i k) (j k) (x k)
  a i := ∑ k, T.a (i k)
  d j := ∑ k, T.d (j k)

end Table

namespace Table

variable {I J X : Type}

/-- An affine price on a table: base price plus two charges
proportional to exponents. -/
def price (T : Table I J X) (c α β : ℝ) (i : I) (j : J) : ℝ :=
  c + α * T.a i + β * T.d j

end Table
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_TablePush
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushing tables through routing kernels

The delicate point is control of the archimedean error.
Before routing, we ask that each row sum satisfy a stronger,
ℓ¹-like bound. The index can be grouped in fibers of confusable
inputs, with a norm majorant for each fiber; then the ℓ¹ cost is
only charged over fibers. This hypothesis is preserved in powers,
and suffices for a pointwise bound after routing.

We also construct the small input table for the robust price proof
and verify these estimates (except for price, treated separately).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Table

variable {I J X Z : Type}

/-- Stronger archimedean estimate using confusability. -/
def Controlled [Fintype J] (T : Table I J X) (r : X → X → Prop) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (code : X → C) (w : I → C → ℝ),
    (∀ x y, code x = code y → r x y) ∧
    (∀ i c, 0 ≤ w i c) ∧
    (∀ i x, ‖T.row i x‖ ≤ w i (code x)) ∧
    ∀ i, ∑ c, w i c ≤ (2 : ℝ) ^ (-T.a i)

section

variable [Fintype X]

/-- Push each tensor through a kernel. -/
def push (T : Table I J X) (ok : X × Z → Prop) : Table I J Z where
  z i j y := ∑ x, T.z i j x * ind (ok (x, y))
  a := T.a
  d := T.d

end

/-! ## The input table

Suppose the zero-one tensor `Y` differs from `Z + D` by ℓ¹ norm
at most `2 ^ (-n)`. We split `Y` using the displayed table:

| row | 0 | 1 | 2 |
|---|---|---|---|
| unmarked | 0 | Z | D |
| marked | Y | -Z | -D |

The marked row sum is very small. For the unmarked row we exploit
that it is very close to the ideal support.
-/

def splitTable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ) :
    Table Bool (Option Bool) X where
  z
    | false, none => 0
    | false, some false => Z
    | false, some true => D
    | true, none => Y
    | true, some false => -Z
    | true, some true => -D
  a
    | false => -2
    | true => n - 2
  d
    | none => 0
    | some false => b
    | some true => d

end OAI.NumberTheory.Transcendence.Tensor.Robust.Table
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_GateAPI
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {α β K : Type}

def Sparse [Zero K] (d : ℕ) (A : Matrix α β K) : Prop :=
  ∃ s : Finset (α × β), s.card ≤ d ∧ ∀ i j, (i, j) ∉ s → A i j = 0

end Restr

/-! ## Restricting gates -/

/-! ## Cell realizations as data -/

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

open _root_.OAI.NumberTheory.Transcendence.Tensor.Dual

namespace Impl
variable {K L : Type}
  {n : ℕ}
  {θ θ' r r' : ℝ}

/-! ## Estimates at one place -/

open Real (exp)
open Matrix

/-! ## Transfer -/

open Arith

/-! ## Constants -/

def fuel (R t : ℝ) := (1+t) / R^6

/-! ## Separation -/

end Impl

open Impl
open Real (exp)

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Tropical_Separation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

class SupDistrib (A : Type*) [CommMonoid A] [SemilatticeSup A] : Prop where
  sup_mul (a b c : A) : (a ⊔ b) * c = a * c ⊔ b * c

lemma SupDistrib.mul_sup [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm, SupDistrib.sup_mul, mul_comm b, mul_comm c]

/-- A compatible preorder extending the order from the join operation, with bottom 1. -/
structure Compatible (R : A → A → Prop) : Prop where
  of_le {x y} : x ≤ y → R x y
  trans {x y z} : R x y → R y z → R x z
  mul_right {x y} (z) : R x y → R (x * z) (y * z)
  sup_le {x y z} : R x z → R y z → R (x ⊔ y) z
  one_le (x) : R 1 x

/-- A tropical price. -/
structure IsPrice (R : A → A → Prop) (v : A → ℝ) : Prop where
  mono {x y} : R x y → v x ≤ v y
  mul (x y) : v (x * y) = v x + v y
  sup (x y) : v (x ⊔ y) = max (v x) (v y)

def IsPowerUnit (R : A → A → Prop) (u : A) : Prop :=
  ∀ x, ∃ n : ℕ, R x (u ^ n)

/-- Catalytic preorder. -/
def catalytic (R : A → A → Prop) (x y : A) : Prop :=
  ∃ c, R (x * c) (y * c)

variable {R : A → A → Prop} {u x y z a b : A}

namespace Compatible
variable (hR : Compatible R)
include hR

lemma refl (x) : R x x := hR.of_le le_rfl

lemma mul_left (z) (h : R x y) : R (z * x) (z * y) := by
  rw [mul_comm z, mul_comm z]
  exact hR.mul_right _ h

lemma mul (h : R x a) (g : R y b) : R (x * y) (a * b) :=
  hR.trans (hR.mul_right _ h) (hR.mul_left _ g)

lemma le_mul_right (x y) : R x (x * y) := by
  simpa only [mul_one] using hR.mul_left x (hR.one_le y)

lemma pow (n : ℕ) (h : R x y) : R (x ^ n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul ih h

lemma pow_mono (x) {m n : ℕ} (h : m ≤ n) : R (x ^ m) (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hR.le_mul_right _ _

lemma reuse {c} (h : R (x * c) (y * c)) (n : ℕ) : R (x ^ n * c) (y ^ n * c) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    refine hR.trans (hR.mul_left _ ih) ?_
    rw [mul_left_comm]
    exact hR.mul_left _ h

lemma powers_of_catalytic (hu : IsPowerUnit R u) (h : catalytic R x y) :
    ∃ k : ℕ, ∀ n : ℕ, R (x ^ n) (y ^ n * u ^ k) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := hu c
  exact ⟨k, fun n => hR.trans (hR.le_mul_right _ _) (hR.trans (hR.reuse hc n) (hR.mul_left _ hk))⟩

end Compatible

namespace IsPrice
variable {v : A → ℝ} (hv : IsPrice R v)
include hv

lemma one : v 1 = 0 := by
  simpa using (hv.mul 1 1).symm

lemma nonneg (hR : Compatible R) (x) : 0 ≤ v x :=
  hv.one ▸ hv.mono (hR.one_le x)

lemma pow (x) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul, ih, Nat.cast_succ, add_mul, one_mul]

lemma prod {ι : Type*} (s : Finset ι) (f : ι → A) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv.one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, hv.mul, ih]

lemma weaken {S : A → A → Prop} (h : S ≤ R) : IsPrice S v :=
  ⟨fun g => hv.mono (h _ _ g), hv.mul, hv.sup⟩

lemma scale {c : ℝ} (hc : 0 ≤ c) : IsPrice R (fun x => c * v x) where
  mono h := mul_le_mul_of_nonneg_left (hv.mono h) hc
  mul x y := by rw [hv.mul, mul_add]
  sup x y := by rw [hv.sup, mul_max_of_nonneg _ _ hc]

end IsPrice

lemma isPrice_zero : IsPrice R (fun _ => 0) where
  mono _ := le_rfl
  mul _ _ := (add_zero _).symm
  sup _ _ := (max_self _).symm

lemma isClosed_price (R : A → A → Prop) : IsClosed {v | IsPrice R v} := by
  refine isClosed_of_closure_subset fun v hv => ?_
  have c (x : A) : Continuous (fun v : A → ℝ => v x) := continuous_apply x
  constructor
  · intro x y h
    exact closure_minimal (fun _ hw => IsPrice.mono hw h) (isClosed_le (c x) (c y)) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.mul hw x y)
      (isClosed_eq (c (x * y)) ((c x).add (c y))) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.sup hw x y)
      (isClosed_eq (c (x ⊔ y)) ((c x).max (c y))) hv

lemma Compatible.isCompact_price (hR : Compatible R) (hu : IsPowerUnit R u) (B : ℝ) :
    IsCompact {v | IsPrice R v ∧ v u ≤ B} := by
  choose n hn using hu
  have h : IsCompact {v : A → ℝ | ∀ x, v x ∈ Set.Icc 0 (n x * B)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine h.of_isClosed_subset ?_ ?_
  · exact (isClosed_price R).inter (isClosed_le (continuous_apply _) continuous_const)
  rintro v ⟨hv, hB⟩ x
  refine ⟨hv.nonneg hR x, (hv.mono (hn x)).trans ?_⟩
  rw [hv.pow]
  exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

structure CancelOrder (R : A → A → Prop) : Prop extends Compatible R where
  cancel {x y c : A} : R (x * c) (y * c) → R x y

structure TotalOrder (R : A → A → Prop) : Prop extends CancelOrder R where
  total (x y : A) : R x y ∨ R y x

omit [SemilatticeSup A] in
lemma le_catalytic : R ≤ catalytic R :=
  fun _ _ h => ⟨1, by simpa⟩

lemma Compatible.catalytic_cancelOrder [SupDistrib A] (hR : Compatible R) :
    CancelOrder (catalytic R) where
  of_le h := le_catalytic _ _ (hR.of_le h)
  one_le x := le_catalytic _ _ (hR.one_le x)
  mul_right z := by
    rintro ⟨c, hc⟩
    exact ⟨c, by rw [mul_right_comm, mul_right_comm _ z c]; exact hR.mul_right z hc⟩
  cancel := by
    rintro x y c ⟨d, hd⟩
    exact ⟨c * d, by simpa only [mul_assoc] using hd⟩
  trans := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [← mul_assoc]
    refine hR.trans (hR.mul_right d hc) ?_
    rw [mul_right_comm, mul_comm c d, ← mul_assoc z]
    exact hR.mul_right c hd
  sup_le := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [SupDistrib.sup_mul]
    apply hR.sup_le
    · rw [← mul_assoc, ← mul_assoc]; exact hR.mul_right d hc
    · rw [mul_comm c d, ← mul_assoc, ← mul_assoc]; exact hR.mul_right c hd

/-- Impose comparison `a ≤ b`. -/
def impose (R : A → A → Prop) (a b x y : A) : Prop :=
  ∃ n : ℕ, R (x * b ^ n) (y * (a ⊔ b) ^ n)

lemma le_impose : R ≤ impose R a b :=
  fun _ _ h => ⟨0, by simpa⟩

lemma Compatible.impose_self (hR : Compatible R) (a b) : impose R a b a b := by
  refine ⟨1, ?_⟩
  rw [pow_one, pow_one, mul_comm]
  exact hR.mul_left _ (hR.of_le le_sup_left)

lemma Compatible.expand_impose (hR : Compatible R) {n : ℕ}
    (h : R (x * b ^ n) (y * (a ⊔ b) ^ n)) (m : ℕ) :
    R (x * b ^ (n + m)) (y * (a ⊔ b) ^ (n + m)) := by
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact hR.mul h (hR.pow _ (hR.of_le le_sup_right))

section Impose
variable [SupDistrib A]

lemma CancelOrder.imposed (hR : CancelOrder R) (a b) : CancelOrder (impose R a b) where
  of_le h := le_impose _ _ (hR.of_le h)
  one_le x := le_impose _ _ (hR.one_le x)
  cancel := by
    rintro x y c ⟨n, hn⟩
    rw [mul_right_comm, mul_right_comm _ c] at hn
    exact ⟨n, hR.cancel hn⟩
  mul_right z := by
    rintro ⟨n, hn⟩
    exact ⟨n, by rw [mul_right_comm, mul_right_comm _ z]; exact hR.mul_right z hn⟩
  trans := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, ← mul_assoc]
    refine hR.trans (hR.mul_right _ hn) ?_
    rw [mul_right_comm, add_comm, pow_add, ← mul_assoc z]
    exact hR.mul_right _ hm
  sup_le := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [SupDistrib.sup_mul]
    refine hR.sup_le (hR.expand_impose hn _) ?_
    rw [add_comm]
    exact hR.expand_impose hm _

lemma Compatible.sup_pow_le (hR : Compatible R) {k : ℕ}
    (h : ∀ i j : ℕ, i + j = k → R (x * a ^ i * b ^ j) z) :
    R (x * (a ⊔ b) ^ k) z := by
  induction k generalizing x with
  | zero => simpa using h 0 0 rfl
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, SupDistrib.mul_sup, SupDistrib.sup_mul]
    apply hR.sup_le
    · refine ih fun i j hij => ?_
      rw [mul_assoc x, ← pow_succ']
      exact h _ _ (by omega)
    · refine ih fun i j hij => ?_
      rw [mul_right_comm x, mul_assoc _ b, ← pow_succ']
      exact h _ _ (by omega)

/-- If a comparison follows from imposing in either direction, then it already holds,
assuming cancellation. -/
lemma CancelOrder.of_both (hR : CancelOrder R)
    (h : impose R a b x y) (g : impose R b a x y) : R x y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  refine hR.cancel (c := (a ⊔ b) ^ (n + m)) ?_
  -- Expand the join power on the left; each piece uses one or the other comparison.
  refine hR.sup_pow_le fun i j hij => ?_
  by_cases hj : n ≤ j
  · rw [mul_right_comm, ← hij, add_comm, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hR.mul (hR.expand_impose hn k) (hR.pow _ (hR.of_le le_sup_left))
  · rw [sup_comm, ← hij, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    exact hR.mul (hR.expand_impose hm k) (hR.pow _ (hR.of_le le_sup_left))

end Impose

/-- Forbidden comparisons are directed in the following sense: for any two there
is a third one implied by either, in any compatible preorder. -/
def BadDirected (bad : A → A → Prop) : Prop :=
  ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
    ∀ S, Compatible S → (S x y ∨ S a b) → S p q

lemma CancelOrder.directedUnion {c : Set (A → A → Prop)}
    (hs : ∀ s ∈ c, CancelOrder s) (hne : c.Nonempty) (hd : DirectedOn (· ≤ ·) c) :
    CancelOrder (fun x y => ∃ s ∈ c, s x y) where
  of_le h :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).of_le h⟩
  one_le x :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).one_le x⟩
  cancel := by
    rintro x y z ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).cancel h⟩
  mul_right z := by
    rintro ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).mul_right z h⟩
  trans := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).trans (hsr _ _ h) (htr _ _ g)⟩
  sup_le := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).sup_le (hsr _ _ h) (htr _ _ g)⟩

lemma Compatible.exists_total [SupDistrib A] (hR : Compatible R)
    {bad : A → A → Prop} (hd : BadDirected bad)
    (ha : ∀ x y, bad x y → ¬ catalytic R x y) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ ∀ x y, bad x y → ¬ S x y := by
  let good := {S | CancelOrder S ∧ ∀ x y, bad x y → ¬ S x y}
  obtain ⟨S, hRS, ⟨hS, hs⟩, hmax⟩ := zorn_le_nonempty₀ good (by
    intro c hc hchain t ht
    refine ⟨_, ⟨CancelOrder.directedUnion (fun s h => (hc h).1) ⟨t, ht⟩ hchain.directedOn,
      ?_⟩, fun s h _ _ p => ⟨s, h, p⟩⟩
    rintro x y h ⟨s, hsc, g⟩
    exact (hc hsc).2 _ _ h g) (catalytic R) ⟨hR.catalytic_cancelOrder, ha⟩
  have violation (a b) (hn : ¬ S a b) : ∃ x y, bad x y ∧ impose S a b x y := by
    by_contra! h
    exact hn (hmax ⟨hS.imposed a b, h⟩ le_impose _ _ (hS.impose_self a b))
  refine ⟨S, ⟨hS, fun a b => ?_⟩, le_catalytic.trans hRS, hs⟩
  by_contra! h
  obtain ⟨_, _, p, f⟩ := violation _ _ h.1
  obtain ⟨_, _, q, g⟩ := violation _ _ h.2
  obtain ⟨x, y, r, hu⟩ := hd p q
  refine hs _ _ r (hS.of_both (a := a) (b := b) ?_ ?_)
  · exact hu _ (hS.imposed a b).toCompatible (.inl f)
  · exact hu _ (hS.imposed b a).toCompatible (.inr g)

/-! ### Normalization in a total preorder -/

/-- Pass Archimedean estimates to a bare inequality. -/
lemma le_of_amortized {x y : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (x - y)))
  have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hlt : c < n * (x - y) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp ((le_max_right _ _).trans_lt hn)
  rw [mul_sub] at hlt
  exact (not_le.mpr (lt_sub_iff_add_lt'.mp hlt)) (h n hpos)

namespace TotalOrder
variable (hR : TotalOrder R) (hu : IsPowerUnit R u) (hn : ¬ R u 1)
include hR

lemma bracket (hu : IsPowerUnit R u) (x) :
    ∃ m : ℕ, R (u ^ m) x ∧ R x (u ^ (m + 1)) := by
  obtain ⟨k, hk⟩ := hu x
  induction k with
  | zero =>
    exact ⟨0, by rw [pow_zero]; exact hR.one_le _, hR.trans hk (hR.pow_mono _ (Nat.zero_le _))⟩
  | succ k ih =>
    rcases hR.total x (u ^ k) with h | h
    · exact ih h
    · exact ⟨k, h, hk⟩

include hn

lemma pow_reflect {m n : ℕ} (h : R (u ^ m) (u ^ n)) : m ≤ n := by
  by_contra! hnm
  have g := hR.trans (hR.pow_mono _ (show n + 1 ≤ m from hnm)) h
  refine hn (hR.cancel (c := u ^ n) ?_)
  rw [one_mul, ← pow_succ']
  exact g

include hu

lemma slope (x) : ∃ p : ℝ, ∀ n : ℕ, 0 < n → ∀ m : ℕ,
    (R (u ^ m) (x ^ n) → m ≤ n * p) ∧ (R (x ^ n) (u ^ m) → n * p ≤ m) := by
  let s := {a : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, R (u ^ m) (x ^ n) ∧ a = m / (n:ℝ)}
  have upper {n m : ℕ} (hn' : 0 < n) (h : R (x ^ n) (u ^ m)) : (m / (n:ℝ)) ∈ upperBounds s := by
    rintro _ ⟨k, hk, i, g, rfl⟩
    refine (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn')).mpr ?_
    norm_cast
    apply hR.pow_reflect hn
    rw [pow_mul, pow_mul]
    refine hR.trans (hR.pow n g) ?_
    rw [← pow_mul, mul_comm k, pow_mul]
    exact hR.pow k h
  obtain ⟨i, hlo, hhi⟩ := hR.bracket hu (x ^ 1)
  have hs : s.Nonempty := ⟨_, 1, Nat.one_pos, i, hlo, rfl⟩
  have hb : BddAbove s := ⟨_, upper Nat.one_pos hhi⟩
  refine ⟨sSup s, fun n hpos m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (div_le_iff₀' (Nat.cast_pos.mpr hpos)).mp (le_csSup hb ⟨n, hpos, m, h, rfl⟩)
  · exact (le_div_iff₀' (Nat.cast_pos.mpr hpos)).mp (csSup_le hs (upper hpos h))

lemma normalize : ∃ v, IsPrice R v ∧ v u = 1 := by
  choose v hv using hR.slope hu hn
  have mono {x y} (h : R x y) : v x ≤ v y := by
    refine le_of_amortized 1 fun n hpos => ?_
    obtain ⟨m, hl, hr⟩ := hR.bracket hu (x ^ n)
    refine ((hv x n hpos _).2 hr).trans ?_
    rw [Nat.cast_succ]
    exact add_le_add_left ((hv y n hpos m).1 (hR.trans hl (hR.pow n h))) _
  refine ⟨v, ⟨mono, ?_, ?_⟩, ?_⟩
  · intro x y
    apply le_antisymm
    all_goals
      refine le_of_amortized (1 + 1) fun n hp => ?_
      obtain ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
      obtain ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
      rw [mul_add]
    · refine ((hv (x * y) n hp ((i + 1) + (j + 1))).2 ?_).trans ?_
      · rw [mul_pow, pow_add]; exact hR.mul hir hjr
      · rw [add_add_add_comm i, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (add_le_add ((hv x n hp i).1 hil) ((hv y n hp j).1 hjl)) _
    · refine (add_le_add ((hv x n hp _).2 hir) ((hv y n hp _).2 hjr)).trans ?_
      rw [Nat.cast_succ, Nat.cast_succ, add_add_add_comm, ← Nat.cast_add]
      refine add_le_add_left ((hv (x * y) n hp _).1 ?_) _
      rw [pow_add, mul_pow]
      exact hR.mul hil hjl
  · intro x y
    refine le_antisymm ?_
      (max_le (mono (hR.of_le le_sup_left)) (mono (hR.of_le le_sup_right)))
    rcases hR.total x y with h|h
    · exact le_max_of_le_right (mono (hR.sup_le h (hR.refl _)))
    · exact le_max_of_le_left (mono (hR.sup_le (hR.refl _) h))
  · obtain ⟨l, r⟩ := hv u 1 Nat.one_pos 1
    simpa using le_antisymm (r (hR.refl _)) (l (hR.refl _))

end TotalOrder

/-! ### Comparison -/

/-! ### Price extension -/

/-- Multiplicative closure conditions on assignments `L` and upper bounds `U`. -/
structure Constraints (L U : A → ℝ → Prop) : Prop where
  one : L 1 0
  upper {x : A} {p} : L x p → U x p
  mul {x y : A} {p q} : L x p → L y q → L (x * y) (p + q)
  mul_upper {x y : A} {p q} : U x p → U y q → U (x * y) (p + q)
  sup {x y : A} {p q} : U x p → U y q → U (x ⊔ y) (max p q)

def Consistent (R : A → A → Prop) (L U : A → ℝ → Prop) : Prop :=
  ∀ ⦃x y p q⦄, L x p → U y q → R x y → p ≤ q

variable {L U : A → ℝ → Prop} {c p : ℝ}

lemma Constraints.pow (hC : Constraints L U) (h : L x p) (n : ℕ) : L (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul ih h

lemma Constraints.pow_upper (hC : Constraints L U) (h : U x p) (n : ℕ) : U (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using (hC.upper hC.one)
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul_upper ih h

lemma Compatible.total_consistent [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ Consistent S L U := by
  let bad x y := ∃ p q, L x p ∧ U y q ∧ q < p
  have hd : BadDirected bad := by
    rintro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ha, hb, hsr⟩
    refine ⟨x * a, y * a ⊔ x * b, ⟨_, _, hC.mul hx ha, hC.sup (hC.mul_upper hy (hC.upper ha))
      (hC.mul_upper (hC.upper hx) hb), max_lt (by gcongr) (by gcongr)⟩, ?_⟩
    rintro S hs (g|g)
    · exact hs.trans (hs.mul_right _ g) (hs.of_le le_sup_left)
    · exact hs.trans (hs.mul_left _ g) (hs.of_le le_sup_right)
  have hn : ∀ x y, bad x y → ¬ catalytic R x y := by
    rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
    obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
    refine not_le_of_gt hqp (le_of_amortized (k * c) fun n _ => ?_)
    exact h (hC.pow hx n) (hC.mul_upper (hC.pow_upper hy n) (hC.pow_upper hc k)) (hk n)
  obtain ⟨S, hs, hRS, hall⟩ := hR.exists_total hd hn
  exact ⟨S, hs, hRS, fun _ _ _ _ hx hy hxy => le_of_not_gt fun g =>
    hall _ _ ⟨_, _, hx, hy, g⟩ hxy⟩

/-- Tropical price extension principle. -/
theorem Compatible.extend [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ v, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  · have hn {x p} (hx : U x p) : 0 ≤ p := h hC.one hx (hR.one_le _)
    exact ⟨_, isPrice_zero, fun _ _ hx => le_antisymm (hn (hC.upper hx))
      (le_of_not_gt fun hp => hex ⟨_, _, hx, hp⟩), fun _ _ => hn⟩
  obtain ⟨w, d, hw, hd⟩ := hex
  obtain ⟨S, hs, hRS, g⟩ := hR.total_consistent hu hc hC h
  -- w can serve as an order unit; normalize there.
  have hwu : IsPowerUnit S w := by
    obtain ⟨k, hk⟩ := exists_nat_gt (c / d)
    have huv := (hs.total u (w ^ k)).resolve_right fun huv =>
      not_lt_of_ge (g (hC.pow hw k) hc huv) ((div_lt_iff₀ hd).mp hk)
    intro x
    obtain ⟨n, hn⟩ := hu x
    exact ⟨k * n, by rw [pow_mul]; exact hs.trans (hRS _ _ hn) (hs.pow n huv)⟩
  have hpos : ¬ S w 1 := fun hw1 => not_lt_of_ge (g hw (hC.upper hC.one) hw1) hd
  obtain ⟨v, hv, hvw⟩ : ∃ v, IsPrice S v ∧ v w = d := by
    obtain ⟨v, hv, hvw⟩ := hs.normalize hwu hpos
    exact ⟨_, hv.scale hd.le, by rw [hvw, mul_one]⟩
  -- The bounds follow by consistency on powers.
  have upper (x p) (hx : U x p) : v x ≤ p := by
    refine le_of_amortized d fun n _ => ?_
    obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
    rw [← hv.pow]
    refine (hv.mono hr).trans ?_
    rw [hv.pow, hvw, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (g (hC.pow hw m) (hC.pow_upper hx n) hl) _
  refine ⟨v, hv.weaken hRS, ?_, upper⟩
  intro x p hx
  refine le_antisymm (upper _ _ (hC.upper hx)) (le_of_amortized d fun n _ => ?_)
  obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
  refine (g (hC.pow hx n) (hC.upper (hC.pow hw _)) hr).trans ?_
  rw [Nat.cast_succ, add_mul, one_mul, ← hvw, ← hv.pow, ← hv.pow]
  exact add_le_add_left (hv.mono hl) _

/-! ### Special cases of extension -/

variable {B : Type*} [CommMonoid B] [SemilatticeSup B]
  {S : B → B → Prop} {v : B → ℝ}

/-- If f preserves product, 1 and join, and reflects preorder, prices extend along f,
provided the image contains an order unit. -/
theorem Compatible.extend_image [SupDistrib A] (hR : Compatible R)
    (hv : IsPrice S v) (f : B →* A)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (href : ∀ x y, R (f x) (f y) → S x y)
    {u : B} (hu : IsPowerUnit R (f u)) :
    ∃ w, IsPrice R w ∧ ∀ x, w (f x) = v x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hm {x y p q} : L x p → L y q → L (x * y) (p + q) := by
    rintro ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
    exact ⟨b * c, map_mul .., hv.mul ..⟩
  have hc : Constraints L L :=
    ⟨⟨1, map_one _, hv.one⟩, fun h => h, hm, hm, by
      rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b ⊔ c, hf .., hv.sup ..⟩⟩
  have h : Consistent R L L := by
    rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩ g
    exact hv.mono (href b c g)
  obtain ⟨w, hw, he, _⟩ := hR.extend hu ⟨u, rfl, rfl⟩ hc h
  exact ⟨w, hw, fun x => he _ _ ⟨x, rfl, rfl⟩⟩

/-- Close upper bounds under joins. -/
inductive UpperJoin (r : A → ℝ) : A → ℝ → Prop
  | single (x : A) : UpperJoin r x (r x)
  | join {x y : A} {p q : ℝ} : UpperJoin r x p → UpperJoin r y q →
      UpperJoin r (x ⊔ y) (max p q)

lemma UpperJoin.mul [SupDistrib A] {r : A → ℝ} (hr : ∀ x y, r (x * y) = r x + r y)
    {q} (h : UpperJoin r x p) (g : UpperJoin r y q) : UpperJoin r (x * y) (p + q) := by
  induction h with
  | single x =>
    induction g with
    | single y => rw [← hr]; exact .single _
    | join _ _ ih ig => rw [SupDistrib.mul_sup, add_max]; exact .join ih ig
  | join _ _ ih ig => rw [SupDistrib.sup_mul, ← max_add_add_right]; exact .join ih ig

/-- Suppose `r` is multiplicative (but needn't respect joins) and agrees with an old price
on old resources. We want to extend this price and stay bounded above by `r`. The key
assumption is "relocation": a way `M` of moving new resources to old ones, closed under
joins, with

* transfer: if an old resource is dominated by a new one, and the latter is moved to an old
  resource, it still dominates (for the old preorder);
* each new resource can be moved cheaply: at old price at most the `r`-value.

We use this for `r` a convex combination of two prices (taking the cheaper of two movements). -/
theorem Compatible.extend_move [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (hv : IsPrice S v) (f : B →* A)
    (r : A → ℝ) (hr : ∀ x y, r (x * y) = r x + r y) (he : ∀ b, r (f b) = v b)
    (M : A → B → Prop)
    (join : ∀ x y b c, M x b → M y c → M (x ⊔ y) (b ⊔ c))
    (transfer : ∀ b x c, R (f b) x → M x c → S b c)
    (cheap : ∀ x, ∃ b, M x b ∧ v b ≤ r x) :
    ∃ w, IsPrice R w ∧ (∀ b, w (f b) = v b) ∧ ∀ x, w x ≤ r x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hc : Constraints L (UpperJoin r) := by
    refine ⟨⟨1, map_one _, hv.one⟩, ?_, ?_, UpperJoin.mul hr, .join⟩
    · rintro _ _ ⟨b, rfl, rfl⟩
      rw [← he]
      exact .single _
    · rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b * c, map_mul .., hv.mul ..⟩
  have move {x p} (h : UpperJoin r x p) : ∃ b, M x b ∧ v b ≤ p := by
    induction h with
    | single x => exact cheap x
    | join _ _ ih ig =>
      obtain ⟨b, hb, hvb⟩ := ih
      obtain ⟨c, hc, hvc⟩ := ig
      exact ⟨_, join _ _ _ _ hb hc, by rw [hv.sup]; exact max_le_max hvb hvc⟩
  have h : Consistent R L (UpperJoin r) := by
    rintro _ y _ _ ⟨b, rfl, rfl⟩ g h
    obtain ⟨c, hc, hvc⟩ := move g
    exact (hv.mono (transfer b y c h hc)).trans hvc
  obtain ⟨w, hw, hl, hr⟩ := hR.extend hu (.single _) hc h
  exact ⟨w, hw, fun b => hl _ _ ⟨b, rfl, rfl⟩, fun x => hr _ _ (.single _)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Tropical_Object
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

/-! ### Commutative monoid -/

/-! ### Bounds -/

/-- Exponential bound notation. -/
def B (k : ℕ) : ℝ := 2 ^ k

variable {k l : ℕ}

/-! ### Allowed objects -/

/-- In modular mode, we only use objects with 0/1 entries. This lets us multiply errors
in a modular approximation by entries of spectator objects. -/
inductive Mode
  | strict
  | mod

/-! ### Wires -/

open Classical

/-! ### One bounded restriction -/

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Tropical_Simulation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

def Dyadic (k : ℕ) (z : ℂ) : Prop :=
  ∃ a : GaussianInt, 2 ^ k * z = gi a

/-! ### Rounding pure tensors -/

section Round
variable [Fintype S]
  [Nonempty S]
  {T : X → ℂ}

/-- Bit budget multiplier to round a restriction kernel. -/
def roundCost (S : Type) := 3 + 3 * Nat.card S

end Round

/-! ### Simulations -/

variable {T U : X → ℂ}
  {h e : ℕ}

namespace Sim

/-- Precision multiplier to request from an inner simulation. -/
def inner (S : Type) := 2 + roundCost S * Nat.card S

end Sim

/-! ### Comparisons of menus -/

open scoped Pointwise

open Filter

lemma tendsto_divide (hk : 0 < k) : Tendsto (fun n => n / k) atTop atTop :=
  (map_div_atTop_eq_nat k hk).le

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_WireGeometry_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry interface for finite wire metrics

Following the spectral geometry argument (shifted crossing and its
consequences) in *Euclidean geometry in the asymptotic spectrum of
tensors*. We use classes of finite distance matrices instead of spaces and
ultralimits. Two outputs:
* Kirszbraun for wire metrics. This also extends auxiliary constraints.
* A non-tree wire metric yields the Euclidean plane.

See §2 of *Robust Euclidean tensor costs...* for context about the
ordinary and modular spectra.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

/-- We work with closed sets of distance matrices and therefore state
conditions as predicates on arbitrary matrices of reals. -/
abbrev Distance (I : Type) := I → I → ℝ

variable {I J : Type}

/-- Pull a distance matrix back to an arbitrary list of sites. -/
def Distance.pull (d : Distance J) (f : I → J) : Distance I := fun x y => d (f x) (f y)

/-- The pseudometric condition, as a predicate on distance matrices. -/
structure IsPseudo (d : Distance I) : Prop where
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

abbrev IsPseudo.space {d : Distance I} (h : IsPseudo d) : PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle

/-- Strict violation of the four-point condition. -/
def NonTree (d : Distance I) : Prop :=
  ∃ a b c e, max (d a c + d b e) (d a e + d b c) < d a b + d c e

/-- A point a fraction of the way from a to b. -/
def Between (d : Distance I) (a b z : I) (t : ℝ) : Prop :=
  d a z = t * d a b ∧ d z b = (1-t) * d a b

/-- Metric conditions obtained from wire prices. -/
structure WireLaws (d : Distance I) : Prop extends IsPseudo d where
  /-- Joint convexity of distance (Busemann convexity). -/
  convex : ∀ a b z a' b' z', ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Between d a b z t → Between d a' b' z' t →
    d z z' ≤ (1-t) * d a a' + t * d b b'
  /-- The numerical inequality from the shifted crossing. A replacement
must pay the cost of two wires in at least one of its two layouts. -/
  crossing : ∀ x y z w, ∀ t u δ : ℝ,
    0 < t → 0 < u → -(t^2+u^2) < δ → δ < t^2+u^2 → ∀ p p' m m',
    t * d x y + u * d z w ≤
    max
      (t * (d x p + d y p') + u * (d z p + d w p') + Real.sqrt (t^2+u^2+δ) * d p p')
      (t * (d x m + d y m') + u * (d w m + d z m') + Real.sqrt (t^2+u^2-δ) * d m m')

/-- Abstract family of finite pseudometrics, with insertion of intermediate
points and the laws from wire prices. -/
structure Family where
  good : ∀ {I : Type} [Fintype I] [Nonempty I], Distance I → Prop
  closed : ∀ (I : Type) [Fintype I] [Nonempty I], IsClosed {d : Distance I | good d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J}, good d → ∀ f : I → J, good (d.pull f)
  smul : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ s : ℝ, 0 < s → good (s • d)
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), good d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t
  laws : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d → WireLaws d

/-- An extra condition to be preserved while inserting new points.
The condition can depend on an arbitrary marking of sites parametrized by A. -/
structure Constraint (F : Family) (A : Type) where
  holds : ∀ {I : Type} [Fintype I] [Nonempty I], (A → I) → Distance I → Prop
  closed : ∀ {I : Type} [Fintype I] [Nonempty I] (i : A → I), IsClosed {d | holds i d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J} (f : I → J) (i : A → I), holds (f ∘ i) d → holds i (d.pull f)
  good : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → F.good d
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), holds (some ∘ i) d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t

/-- Results in the purely metric part of the argument. -/
class MetricResults : Prop where
  /-- Kirszbraun-type theorem with extra constraints. If the allowed
  distances are majorized by planar distances (with a fixed factor),
  more points can be added preserving the majorization. -/
  extend (F : Family) {A : Type} (C : Constraint F A)
    {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance I} {i : A → I} (h : C.holds i d)
    (f : I → J) (hf : Function.Injective f)
    (p : J → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ a b, d a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ d' : Distance J, C.holds (f ∘ i) d' ∧ d'.pull f = d ∧
      ∀ a b, d' a b ≤ s * dist (p a) (p b)
  /-- A non-tree metric gives rise to planar metrics. -/
  plane (F : Family) {I : Type} [Fintype I] [Nonempty I] {d : Distance I}
    (hd : F.good d) (hnt : NonTree d) {J : Type} [Fintype J] [Nonempty J]
    (p : J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y))

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable [Fintype S] [Nonempty S]

/-! ### Ordinary sums -/

lemma card_small_of_rate (d n : ℕ) (hd : 0 < d) (hn : 2 * d ≤ n) (X : Type) [Fintype X]
    (h : (Fintype.card X : ℝ) ≤ (2:ℝ) ^ ((2 * d : ℝ)⁻¹ * n)) : Nat.card X ≤ 2 ^ (n / d) := by
  rw [Nat.card_eq_fintype_card, ← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast]
  refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [inv_mul_le_iff₀ (by positivity)]
  norm_cast
  rw [mul_assoc]
  have := Nat.div_add_mod n d
  have := Nat.mod_lt n hd
  omega

/-! ### The family for metric geometry -/

/-! ### Upper bounds from the synthetic predicate -/

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Tropical_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

abbrev S := Fin 4

/-! ### Real tables from a complex dyadic contraction -/

def entry (z : GaussianInt) : Bool → Bool → ℤ
  | false, false => z.re
  | false, true => -z.im
  | true, false => z.im
  | true, true => z.re

abbrev Path := Bool × Bool × Bool

def entryProd (a b c d : GaussianInt) (p : Path) : ℤ :=
  entry a false p.1 * entry b p.1 p.2.1 * entry c p.2.1 p.2.2 * entry d p.2.2 false

end Square

open WireGeometry Diagonal

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_WireGeometry_Realize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realization in geodesic metric spaces

A compactness argument. Every finite seed metric in the family embeds into
a Busemann convex geodesic metric space with all finite configurations in
the family. This lets us access the sector geometry of the release.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set

variable {I J : Type}

/-- All finite samples belong to F. -/
@[expose] def Local (F : Family) (d : Distance I) : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (p : J → I), F.good (d.pull p)

variable {F : Family}

/-! ## Compactness -/

inductive Term (I : Type) where
| leaf (i : I)
| mix (a b : Term I) (t : Icc (0 : ℝ) 1)

open Term

def height : Term I → ℕ
| .leaf _ => 0
| .mix a b _ => max (height a) (height b) + 1

structure Request (I : Type) where
  a : Term I
  b : Term I
  t : Icc (0 : ℝ) 1

def Request.z (v : Request I) := mix v.a v.b v.t

def req (v : Request I) : Set (Distance (Term I)) :=
  {d | Between d v.a v.b v.z v.t}

/-! ## Passing to a metric space -/

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_WireGeometry_Comparison
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison geometry

We derive squared-distance comparison and obtain a plane from non-treeness.
We streamline the blow-up argument. Rather than classifying tangent cones,
we tighten a finite configuration (preserving specified lengths, shortening
the others). Minimality then forces radial scaling to be exact. The release's
sector geometry and norm rigidity identify sectors as Euclidean; a length
comparison glues the sectors at the comparison point.

The sector-to-linear-space argument follows in part the release's
`SectorQuadratic`; here we also track admissibility and dimension.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set Filter Topology

variable {F : Family}

def HasPlane (F : Family) : Prop :=
  Local F (dist : Distance (EuclideanSpace ℝ (Fin 2)))

/-! ## Sector geometry -/

/-- Two consequences of realizing the lengths in a Euclidean sector. -/
structure SectorLaws (F : Family) (a c d : ℝ) (D : ℝ → ℝ) : Prop where
  quadratic : ∀ t ∈ Icc (0 : ℝ) 1, D t ^2 = (1-t)*a^2 + t*d^2 - t*(1-t)*c^2
  acute : ¬HasPlane F → d < a+c → d^2 < a^2+c^2

variable {X : Type} [MetricSpace X]

/-! ## Tightening a finite configuration -/

variable {I : Type} [Fintype I] [Nonempty I] {d : Distance I}

/-- Cannot shrink the metric preserving distances from o and the edge xy. -/
def Tight (F : Family) (o x y : I) (d : Distance I) : Prop :=
  ∀ e : Distance I, F.good e → e ≤ d → e o = d o → e x y = d x y → e = d

/-! ## Gluing two sectors -/

/-! ## Results -/

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_WireGeometry_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Filter Topology

abbrev Quad (X Y : Type) := (X × X) × (Y × Y)
def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)

variable {X Y R R' : Type}

structure Cut (X Y R : Type) where
  left : X → Y → R → ℂ
  right : X → Y → R → ℂ

def Cut.eval [Fintype R] (f : Cut X Y R) (q : Quad X Y) : ℂ :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

/-! ## The shifted decomposition -/

def Cut.sub {X' : Type} (f : Cut X Y R) (i : X' → X) : Cut X' Y R :=
  ⟨f.left ∘ i, f.right ∘ i⟩

/-! ## A charge calculus (compare TP) -/

namespace LogPrice

variable {S : Type}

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

variable {P} {f : S → S → ℝ}

variable (P)

section Split

variable [Fintype X]

/-- Tensor term after inserting four-point tensor V into the first leg.
The exposed pair of auxiliary legs is appended to I. -/
def insertCut (T : X × Z × I → ℂ) (V : Quad X Y → ℂ)
    (w : X × Z × I × (Y × Y)) :=
  ∑ j, T (j,w.2.1,w.2.2.1) * V ((w.1,j),w.2.2.2)

end Split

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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_WireGeometry_Kirsz
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Kirszbraun extension with auxiliary constraints

Here is a simple proof from CAT(0) comparison. For one more point, first
allow its majorizing Euclidean position to vary. Feasible positions form a
closed set. For an active constraint we can move the position *towards*
that site by moving the added metric point along a geodesic; this follows
from CAT(0) comparison. At a position closest to a given target, therefore,
the squared distances to all active sites have nonnegative directional
derivative towards target. Thus if we are not at target we can move
a little towards target (with no change to the metric), contradiction.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set Filter Topology AffineMap

variable {F : Family} {A : Type} (C : Constraint F A)
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Insert

-- just a predicate on positions and metrics
def feasible (i : A → I) (d : Distance I) (p : I → E)
    (x : E) (e : Distance (Option I)) : Prop :=
  C.holds (some ∘ i) e ∧ e.pull some = d ∧
  ∀ a, e none (some a) ≤ dist x (p a)

end Insert

open Function

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end


