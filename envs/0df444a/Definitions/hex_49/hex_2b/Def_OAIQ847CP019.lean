-- Prove2me | Definitions.hex_49.hex_2b.Def_OAIQ847CP019
-- name    : OAIQ847CP019
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:25:38.948236+00:00
-- url     : https://prove2.me/theorems/492b1319-0a4b-5173-9ea3-5cc34c54d809
-- title:
--   Definitions bundle OAIQ847CP019 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 934 declarations of OpenAI's Lean: 896 definitions, 12 inductive types or structures and 26 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Exchange.blueprint`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Exchange.path`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Exchange.response`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Exchange.route`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.FeeOK`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Room`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Room.coat`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Room.diff`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Room.knee`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Room.mon`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Room.swing`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.Legal`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.between`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.drain`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.finish`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.output`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.playAll`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.playOne`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.step`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.unload`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.cross`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.exportTensor`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.front`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.jog`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.slip`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.toll`, `OAI.NumberTheory.Transcendence.CurvePeriods.Loop.View`, `OAI.NumberTheory.Transcendence.CurvePeriods.Loop.quota`, `OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Cmd.Ready`, `OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Frames`, `OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Frames.High`, `OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Frames.Low`, `OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Frames.Transit`, `OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Frames.Works`, `OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Frames.resid`, `OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.Bounded`, `OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.Jumps`, `OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.Nice`, `OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.SmallBound`, `OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.Traverses` and 868 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_CurvePeriods_Bridge_Game`, `Transcendence_CurvePeriods_Bridge_Joint`, `Transcendence_CurvePeriods_Bridge_Recovery`, `Transcendence_CurvePeriods_Bridge_Tracking`, `Transcendence_CurvePeriods_Loop_Rectify`, `Transcendence_CurvePeriods_Swap_Gauges`, `Transcendence_CurvePeriods_Swap_Protocol`, `Transcendence_CurvePeriods_Swap_Restriction`, `Transcendence_Curves_Capture`, `Transcendence_Curves_Localization_Carrier`, `Transcendence_Curves_Localization_Packet`, `Transcendence_Curves_Paths_ArithmeticBridge`, `Transcendence_Exponential_ME_Estimates`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskSpec`, `Transcendence_Tensor_Diagonal_HostVerify`, `Transcendence_Tensor_Diagonal_PhaseBOutput`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_SeparatorConstruction`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SeparatorTree`.
--
--   **Imports.** It imports the bundles `OAIQ847CP011`, `OAIQ847CP012` and `OAIQ847CP013` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP023` and `OAIQ847CP024`; the statements `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.term_thin_q847`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep_q847` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.fast_q847`; the proofs of `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled_q847`, `OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled_q847`, `OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled_q847`, `OAI.NumberTheory.Transcendence.Curves.LoopCapture.assembled_q847`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep_q847`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled_q847`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.verifier_fast_q847`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.fast_q847` and `OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled_q847`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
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
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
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
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Directed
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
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
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Determinant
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
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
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
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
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
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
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
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructible
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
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
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Definitions.hex_1f.hex_5f.Def_OAIQ847CP011
import Definitions.hex_4d.hex_61.Def_OAIQ847CP012
import Definitions.hex_69.hex_ba.Def_OAIQ847CP013

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Joint
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {p : Pace L} {Y : Type}

/-! ## Splitting the translations -/

variable {n : Type} {s : ℕ}

variable [Fintype n]

section
variable (e : n ↪ Lane L)

/-- Payment for unboosted lanes. -/
def slip {R : Type} [CommRing R] (ω : Offsets L s) : Alpha L Y → MvPolynomial (Vars L) R
  | (.inl c, i) => ∑ l ∈ (Finset.univ.map e)ᶜ, ((ω c l).val : MvPolynomial _ R) * X (l, i)
  | (.inr _, _) => 0

variable (T : Matrix n n ℂ)

/-- Full translation in base. -/
def jog (ω : Offsets L s) : Alpha L Y → Poly L :=
  slip e ω + vector e T (jump e ω)

end

/-! ## Bend orders -/

/-- Room for the operations on both sides of the bridge. -/
structure Room (p : Pace L) (s : ℕ) : Prop where
  scalar (i) : growth p s i < p.D i
  slow (i) : slowGrowth p i ≤ p.D i
  next : fee p s + added p ≤ growth p (s+1)

variable [Fintype Y]

namespace Room

variable (h : Room p s) (o : Key p s) (d : SlowOps p Y)

/-- Combined derivative index. -/
def diff (h : Room p s) (o : Key p s) (d : SlowOps p Y) : K₀ p Y :=
  pack₀ (fun c i ↦ ⟨_, ((o c).2 i).deriv_le.trans_lt (h.scalar i)⟩)
    (fun i ↦ ⟨_, (d i).1.bound.trans (slowGrowth_le ..)⟩)

/-- Combined multiplication index. -/
def mon (h : Room p s) (o : Key p s) (d : SlowOps p Y) : K₁ p Y :=
  pack₁ (fun c i ↦ ⟨_, ((o c).2 i).mul_le.trans_lt
    (Nat.add_lt_add_right (((o c).2 i).deriv_le.trans_lt (h.scalar i)) _)⟩)
    (fun i ↦ ⟨_, (d i).2.bound.trans (slowGrowth_le ..)⟩)

def knee (h : Room p s) (o : Key p s) (d : SlowOps p Y) :
    Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  weyl _ (h.diff o d) (h.mon o d)

end Room

variable (e : n ↪ Lane L) (T : Matrix n n ℂ)

namespace Room

def swing (h : Room p s) (e : n ↪ Lane L) (T : Matrix n n ℂ) (o : Key p s) (d : SlowOps p Y) :
    Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  h.knee o d * (aMask p Y).shift (jog e T (offsets o))

end Room

/-! ## Recovering with the next scalar register -/

/-! ## Local gauge alignment

We pay a fixed toll for unboosted lanes in any embedded protocol.
After this translation apply a filtered operator, ending the bend on
the output mask. Express this transition `cross` between the gauge
frames selected before and after the move.

At high, the filtered operator is chosen to recover the target
exactly between frames. At low we only need filteredness and obtain
coverage, including the extra operator from low exchange.
-/

/-- Fixed toll within a protocol. -/
def toll (R : Type) [CommRing R] (p : Pace L) (Y : Type) [Fintype Y]
    (e : n ↪ Lane L) (ω : Offsets L s) :
    Matrix (K₀ p Y) (K₀ p Y) (MvPolynomial (Vars L) R) :=
  (aMask p Y).shift (slip e ω)

variable [DecidableEq Y]

def cross (e : n ↪ Lane L) (ω : Offsets L s) (W : Matrix (K₁ p Y) (K₀ p Y) (Poly L))
    (G' G : StageGauge L Y) : Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  G'.back (cMask p Y) * W * toll ℂ p Y e ω * G.g (aMask p Y)

variable {e T} {t : Tiles} {G : t.Pos → StageGauge L Y} {x x' : t.Pos}

namespace Room

def coat (h : Room p s) (o : Key p s) (d : SlowOps p Y) (G : StageGauge L Y) :
    Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  G.g (cMask p Y) * h.knee o d * G.back (aMask p Y)

end Room
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Game
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

local notation "GIdx" => t.GateIdx p Y
local notation "𝔽" => Fore t p Y
local notation "𝔸" => Aft t p Y
local notation "𝔹" => Call t p Y s
local notation "𝔻" => t.Deck p

section
variable {R : Type} [CommRing R]
local notation "𝕡" => MvPolynomial (Vars L) R

namespace Script
variable (S : Script t p Y s (MvPolynomial (Vars L) R))

def drain : Matrix (Rear t p Y) 𝔸 𝕡 :=
  (1 : Matrix _ _ 𝕡) ⊗ₖ ((1 : Matrix _ _ 𝕡) ⊗ₖ S.read)

def finish (j : Rep L) : Matrix (Rear t p Y) 𝔸 𝕡 :=
  S.drain * twist t p Y j 𝕡 * localAt p j S.exit

def step (e : n ↪ Lane L) (j : Rep L) (b : 𝔹) : Matrix 𝔸 𝔽 𝕡 :=
  localAt p j (S.act b) * (toll R p Y e (offsets b.1) ⊗ₖ S.follow j b)

/-- A single term (one choice of the active track). -/
def playOne (e : n ↪ Lane L) (A : Matrix GIdx GIdx 𝕡) (j : Rep L) (b : 𝔹) :
    Matrix (Rear t p Y) (Front t p Y) 𝕡 :=
  S.finish j * (S.step e j b * play j A) * localAt p j S.pre * S.feed

/-- The sum of terms. -/
def playAll (e : n ↪ Lane L) (A : Matrix GIdx GIdx 𝕡) (b : 𝔹) :=
  ∑ j, S.playOne e A j b

end Script
end

section
variable [NeZero (M p)]
local notation "fmt" => Format t p Y s

def front (a : (fmt).A) (w : (fmt).W) : Front t p Y :=
  (pack₀ a.1 a.2.1, a.2.2, w.2)

/-- From all-call responses to an external tensor. -/
def exportTensor {P : Type} (F : 𝔹 → Matrix (Rear t p Y) (Front t p Y) P) (x : (fmt).Idx) : P :=
  F x.2.2.1 (rear x.2.2.2) (front x.2.1 x.1)

end

/-! ## Going into the gauge frames -/

local notation "𝕡" => Poly L
local notation "A₀" => aMask p Y
local notation "A₁" => cMask p Y

namespace Script
variable (S : Script t p Y s (Poly L))

section
variable (G : t.Pos → StageGauge L Y)

/-- Modified finishing operations (from the frame). -/
def unload (j : Rep L) : Matrix (Rear t p Y) 𝔸 𝕡 :=
  S.finish j * localAt p j (fun x ↦ (G x).g A₁)

/-- Step seen between frames. -/
def between (e : n ↪ Lane L) (j : Rep L) (b : 𝔹) : Matrix 𝔸 𝔽 𝕡 :=
  localAt p j (fun x ↦ (G x).back A₁) * S.step e j b * localAt p j (fun x ↦ (G x).g A₀)

end

end Script

namespace Exchange

variable (E : Exchange t p Y e s hi)

def route (j : Rep L) (b : 𝔹) (x y : 𝔻) : Prop :=
  t.Ride (E.ride b) (t.whereAt j x) (t.whereAt j y)

end Exchange

namespace Script

open Clock

structure Legal (S : Script t p Y s (Poly L)) (E : Exchange t p Y e s hi) : Prop where
  filtered (b x) : Filtered (fee p s) (S.act b x)
  routed (j b) : Routed (E.route j b) (S.follow j b)

end Script

/-! ## High script -/

namespace Exchange

variable (E : Exchange t p Y e s hi)

variable (h : Room p s) (ξ : ℂ)

/-- The high script. -/
def blueprint (E : Exchange t p Y e s hi) (h : Room p s) (ξ : ℂ) :
    Script t p Y s (Poly L) where
  send := (t.sendCode L ξ).map C
  read := (t.readCode L ξ).map C
  pre x := (E.G x).g A₀
  exit x := (E.G x).back A₁
  follow j b := (t.post j E.X (E.order b)).map C
  act b x := h.coat b.1 b.2.1 (E.G x)

/-- Target response with any deck operator. -/
def response (E : Exchange t p Y e s hi) (h : Room p s) (ξ : ℂ) (b : 𝔹) :
    Matrix 𝔻 𝔻 ℂ →+ Matrix (Rear t p Y) (Front t p Y) 𝕡 where
  toFun Q := (E.blueprint h ξ).drain * (h.swing e hi b.1 b.2.1 ⊗ₖ Q.map (C (σ := Vars L))) *
    (E.blueprint h ξ).feed
  map_zero' := by simp
  map_add' Q Q' := by simp [Matrix.map_add _ (map_add _), Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]

variable {ξ}

variable [NeZero (M p)]

/-- The high deformation. -/
def path (E : Exchange t p Y e s hi) (h : Room p s)
    (x : (Format t p Y s).Idx) : Polynomial 𝕡 :=
  let b := x.2.2.1
  let i := front x.2.1 x.1
  let k := rear x.2.2.2
  Polynomial.C (h.swing e hi b.1 b.2.1 k.1 i.1) *
    (Polynomial.C (C (t.unitMat b.2.2 k.2.1 i.2.1)) *
      pascal (Polynomial.X * Polynomial.C (C (t.stepCode L (E.ride b)))) i.2.2.val k.2.2.val)

end Exchange
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Recovery
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-! ## Resources -/

/-! ## Expand one term of the script -/

namespace Script
variable (S : Script t p Y s (Poly L)) (j : Rep L)

local notation "fmt" => Format t p Y s
local notation "𝕡" => Poly L

section
variable (load : t.Pos → Matrix (K₀ p Y) (K₀ p Y) (Poly L))
  (mid : Call t p Y s → Matrix (Aft t p Y) (Fore t p Y) (Poly L))
  (out : Matrix (Rear t p Y) (Aft t p Y) (Poly L))

variable [NeZero (M p)]

def output : (fmt).Idx → 𝕡 :=
  exportTensor (fun b ↦ out * mid b * localAt p j load * S.feed)

end

open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

end Script
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Tracking
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
variable {t : Tiles} {n Y : Type} [Fintype n] [Fintype Y] [DecidableEq Y] {e : n ↪ Lane L} {s : ℕ}


/-- Fixed tolls and overhead are affordable. -/
structure FeeOK (p : Pace L) (Y : Type) [Fintype Y] (e : n ↪ Lane L) (s : ℕ) : Prop where
  toll (ω : Offsets L s) : ‖Bridge.toll ℂ p Y e ω‖ ≤ Real.exp p.light
  rep : (Fintype.card (Rep L) : ℝ) ≤ Real.exp p.light

open TracksAt

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Loop_Rectify
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correcting the loop gate

Patch both endpoints of the sandwich. Also tune factors of the low
rank correction furnished by the arc property. This gives an
arithmetic matrix approximating the desired model at high with no
rank cost. At other embeddings it costs twice the rank, and we
ensure global house and denominator bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

open Topology MatrixApprox

/-! ## Rectangular gate on primitive sheets -/

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {L : ℕ} {p : Pace L}

variable {t : Transition ι} {h h' : Hol ι} {w : Poly ι (Clk p Y)}
variable {V c n : ℕ} [NeZero V] {q : ℝ}

/-- Scalar model data we need at one embedding, recast with the scheduled margins. -/
def quota (p : Pace L) (ι Y : Type) [Fintype ι] [DecidableEq ι] [Fintype Y]
    (V : ℕ) [NeZero V] : ℝ :=
  Fintype.card (Nodes p ι Y V (M p)) / (rate L : ℝ)

open Curves in
structure View (t : Transition ι) (w : Poly ι (Clk p Y)) (c : ℕ) (σ : GQ)
    (C : Panel p ι Y V n ℂ) where
  model : Panel p ι Y V n ℂ
  mem : model ∈ Menu t w V c n σ
  small : MatSmall (fee p) C
  bound : MatSmall (fee p) model
  near : Near (quota p ι Y V) (-((rate L : ℝ) * M p)) C model
  fault : σ = 1 → ‖Continuation.cut 0 model -
      simultaneous t σ V w t.target ⊗ₖ (1 : Matrix (Fin (M p)) (Fin (M p)) ℂ)‖ ≤
      exp (-5 * M p)

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Swap_Gauges
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exchange gauges

Each position determines a gauge on the joint clocks. It depends on
the chart (high or low). We establish how it's transported, for
simple commands (the exact moves), loop commands (each move as in
the gate model, possibly noisy), and the final central
displacements.

We work at a fixed stage of the asymptotic parameters and allow
an arbitrary integral choice of outer covectors `η`. Their
selection along with concrete charts and jumps will happen in
the final application to projected comparisons.

Paper 6 §i19–21.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Matrix hiding ext map
open Bridge NumberField Pace Filter

set_option maxSynthPendingDepth 4

/-! ## Clock representation -/

/-! ## Gauges at position labels -/

open Arith Position
open Seed (Cells)

abbrev inclusion : Emb := algebraMap qbar ℂ

variable {K d : Type} [Field K] [Fintype d] [DecidableEq d]

namespace Stage

variable {A : Arm K d} {L U V H : ℕ} [NeZero V]
variable (S : Stage A L U V H) (σ : Emb) (a : Label d (Cells L) V)

/-- Change of modular frame, high to low. -/
def orient : GL d (ZMod V) := (A.orient_unit S.v σ V).unit

@[simp] theorem orient_inclusion : S.orient inclusion = 1 := Units.ext (A.orient_high ..)

def Nice (t : ℕ) (a : Label d (Cells L) V) : Prop :=
  S.T.Good t (transport (S.orient σ) a)

/-- Integral tile in a given frame. -/
def lift : Panel d (Cells L) ℤ :=
  tile S.T.tiling (transport (S.orient σ) a)

theorem admissible_lift : (S.lift σ a).Admissible := admissible_tile ..

variable [NumberField K]

def place : InfinitePlace K := S.i.move S.v σ

@[simp] theorem place_inclusion : S.place inclusion = S.v :=
  RootI.move_algebraMap ..

def frame : GL d ℂ := (A.cmp.unit (S.place σ)).unit

/-- de Rham position for integral position in this chart. -/
def dR : Panel d (Cells L) ℤ →* Panel d (Cells L) (Poly L) :=
  (Position.map MvPolynomial.C).comp
    ((transport (S.frame σ)).toMonoidHom.comp (Position.map (Int.castRingHom ℂ)))

variable (p : Panel d (Cells L) ℤ)

variable {p} in
theorem admissible_dR (hp : p.Admissible) : (S.dR σ p).Admissible :=
  ((hp.map _).transport (S.frame σ)).map _

variable (k : StageClock L d)

/-- Clock image. -/
def image : Matrix k.Idx k.Idx (Poly L) :=
  (S.dR σ p).act k S.η

/-- Our gauge at each label. -/
def gauge : StageGauge L d :=
  (S.dR σ (S.lift σ a)).gauge S.η (S.admissible_dR σ (S.admissible_lift σ a))

def Bounded (p : Pace L) : Prop :=
  ∀ a, GaugeBound p (aMask p d) (S.gauge inclusion a) ∧
       GaugeBound p (cMask p d) (S.gauge inclusion a)

/-! ## Step rule -/

/-- A move `a → b` accompanied by a linear operator is paid for
by the gauge increment and transports interiority. -/
def Traverses (a b : Label d (Cells L) V) {k : StageClock L d}
    (M : Matrix k.Idx k.Idx (Poly L)) : Prop :=
  ∀ t, S.Nice σ (t + 1) a →
    S.Nice σ t b ∧ M * (S.gauge σ a).g k = (S.gauge σ b).g k

/-! ## Simple steps

We implement the simple commands by their direct action,
without changing frame. -/

def direct : Matrix k.Idx k.Idx (IntPoly L) :=
  (Position.map (Int.castRingHom _) p).act k S.outer

variable (cmd : Simple A) (x : Phase d (Cells L))

section
open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

def SmallBound (p : Pace L) : Prop :=
  ∀ q : Panel d (Cells L) ℤ, q.Small (tier A.grade) U H →
    ‖(S.direct q (aMask p d)).map (MvPolynomial.map (Int.castRingHom ℂ))‖ ≤ Real.exp p.light

end

/-! ## Loop steps -/

variable (p' : Pace L)

/-! ## Final displacement

An output label followed by a central displacement, used instead of
the original label, effectively inserts a scalar-clock shift.

For formulas it is convenient to work with the **negative** of the
label displacement. That is: the original label is obtained from
the new one by a central shift `x`. -/

/-- Vector of the effective scalar shift, in terms of a central
displacement of the lift. -/
def displacement (x : Matrix d (Cells L) ℤ) :
    Clock.Alphabet (Samples L) (Cells L) d → Poly L :=
  let y := (A.cmp.mat (S.place σ) * x.map (Int.castRingHom ℂ)).map MvPolynomial.C
  fun z => fromRows (yᵀ * S.η) (0 : Matrix d (Samples L) (Poly L)) z.1 z.2

end Stage
end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Swap_Protocol
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Protocol invariant for composing exchange commands

We track an arithmetic matrix for executing each word, along with
nearby model matrices at high (preferred embedding) and low (each
embedding in play). All on a joint mask × slot register. Between
gauge frames:

* The high model must act on slots alone, by some scalar matrix
  close to the intended permutation.
* At low the regular part of the model is to be a filtered operator
  blockwise; the rest must factor through a small dimension.

These residual conditions only hold from input slots interior for
the number of steps involved, at the chart in question.

We budget heights, norms, errors, filtration and rank so the
invariant composes cleanly with costs that are additive in the word
length.

Paper 6 §i21–22.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Arith Bridge NumberField Pace
open Real (exp)
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

open Matrix (Precise permMatrixHom)
open MvPolynomial (C)

variable {L : ℕ}

/-! ## Costs -/

/-! ## Slot frame -/

/-- Gauge frames and interiority for a slot type `r`. -/
structure Frames (L : ℕ) (d r : Type) [Fintype d] [DecidableEq d] where
  G : Emb → r → StageGauge L d
  Nice : Emb → ℕ → r → Prop

variable {d r : Type} [Fintype d] [DecidableEq d]

namespace Frames

variable (F : Frames L d r) {p : Pace L} (σ : Emb)

/-- Residual operator between gauge frames. -/
def resid (x y : r) (A : Block p d) : Block p d :=
  (F.G σ x).back _ * A * (F.G σ y).g _

/-- Carries the gauge forward exactly. -/
def Transit (n : ℕ) (x y : r) (A : Block p d) : Prop :=
  ∀ t, F.Nice σ (t + n) y →
    F.Nice σ t x ∧ A * (F.G σ y).g _ = (F.G σ x).g _

variable (p)

/-- High model block: residual action is a given scalar. -/
def High (n : ℕ) (x y : r) (A : Block p d) (a : ℂ) : Prop :=
  ∀ t, F.Nice inclusion (t + n) y →
    F.resid inclusion x y A = (C a : Poly L) • 1 ∧ (¬ F.Nice inclusion t x → a = 0)

/-- Low regular model block: residual action is filtered. -/
def Low (n : ℕ) (x y : r) (A : Block p d) : Prop :=
  ∀ t, F.Nice σ (t + n) y →
    Clock.Filtered (addition p n) (F.resid σ x y A) ∧ (¬ F.Nice σ t x → A = 0)

end Frames

/-! ## The protocol invariant -/

variable [Fintype r] [DecidableEq r]

namespace Frames

variable (F : Frames L d r) (p : Pace L)

/-- Data:
* arithmetic approximation
* high model and its residual scalar
* at each low, full model and its regular part. -/
def Works (n : ℕ) (f : Equiv.Perm r) : Prop :=
  ∃ (A : Matrix (Index p d r) (Index p d r) (ArithPoly L)), ∃ H X,
    GateHeight (n * expense p) A ∧
    Precise (precision p) (n * expense p) (A.map (MvPolynomial.map inclusion)) H ∧
    Precise (faultPrecision p) (n * 2) (permMatrixHom f) X ∧
    (∀ x y, F.High p n x y (cut H x y) (X x y)) ∧
    ∀ σ, RootI.Good σ →
      ∃ D B, Precise (precision p) (n * expense p) (A.map (MvPolynomial.map σ)) D ∧
        Factors (n * thin L (Index p d r)) (D - B) ∧
        (∀ x y, F.Low p σ n x y (cut B x y))

/-! ## Exact moves -/

end Frames

/-! ## Loop gates -/

/-! ## Availability for the phase program -/

variable {K : Type} [Field K] [NumberField K]
variable {A : Arm K d} {v : InfinitePlace K}

open Filter

namespace Cmd

def Ready (i : RootI K) (p : Pace L) (H : ℕ) : Cmd A v → Prop
  | .plain cmd => cmd.bound ≤ H
  | .loop g _ =>
    ∀ {V : ℕ} [NeZero V], 2 ≤ V → V ≤ Pace.K L (depth L) →
      ∀ {S : Type} [Fintype S] [DecidableEq S] (f : GL d (ZMod V) →* Equiv.Perm S),
        (∀ s, Function.Injective (fun z => f z s)) →
          Nonempty (Loop.Gate i A v p f g H)

end Cmd

/-! ## Executing the swap -/

open Seed (Cells)

namespace Stage

variable {U V H : ℕ} [NeZero V]
variable (S : Stage A L U V H)

def frames (p : Pace L) : Frames L d (Ambient p d U V) where
  G σ x := S.gauge σ x.1.1
  Nice σ n x := S.Nice σ n x.1.1

end Stage
end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Swap_Restriction
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restricting to the packed interior

From an implementation of the exchange permutation in our ambient
slot, cut down to the positions and slots used by the Swap Lemma,
taking one more rank loss at low. We obtain the `Bridge.Exchange`
and `Exchange.Low` specifications, given suitable hypotheses for

* realizing high jumps via small integral displacements;
* interpreting the low displacements (not necessarily small) as
  jumps at the next scale;
* budget and growth bookkeeping;
* the inputs for the ambient protocol.

We also complete the tile counts and schedule estimates, leading
to the general exchange theorem `admitsSwap_of_jump`.

Paper 6 §i21–22.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Bridge NumberField Pace
open Real (exp)
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

open Matrix hiding map
open Fintype (card)
open Arith

/-! ## Allowances -/

variable {L : ℕ}

/-! ## Thin loss for slots at the boundary -/

variable {d r : Type} [Fintype d] [DecidableEq d]

/-! ## Score and interior for payloads

Encode a payload as a complex number so that any non-wrapping move
by an integer vector affects the score by a constant additive change.
We use a rationally independent family for simplicity (only payload-score
injectivity would be needed).

Designate an interior for small moves. The resulting inclusion of starts
is to have very little overhead; we use rarity estimates directly to
prove this.
-/

variable {U : ℕ}

/-! ## Tiles -/

variable {V H : ℕ} [NeZero U] [NeZero V]

open Seed (Cells)

open Position

/-! ## The exchange at a stage -/

namespace Stage

variable {K : Type} [Field K] [NumberField K] {A : Arm K d}
variable (S : Stage A L U V H) (b : Margin U)
variable {n τ : Type} [Fintype n] (s : ℕ) (j : n ↪ Lane L)
variable (views : Emb → τ → Prop) (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ)

/-- Jump requirements on phases:
* lift each high jump to a central shift of cost at most our margin;
  the negative shift can then be used for our payload moves.
* charge any central shift of cost at most the modulus, in low charts,
  to a jump with next-stage budget.
-/
structure Jumps : Prop where
  good : ∀ σ v, views σ v → RootI.Good σ
  high : ∀ z : Jump L s n, ∃ x : Matrix d (Cells L) ℤ,
    (∀ i c, (x i c).natAbs ≤ b.size) ∧
    S.displacement inclusion x = vector j hi z
  low : ∀ σ v, views σ v → ∀ y : Matrix d (Cells L) ℤ,
    (∀ i c, (y i c).natAbs ≤ V) →
    ∃ z : Jump L (s + 1) n, S.displacement σ y = vector j (lo v) z

end Stage

/-! ## Allowances and schedule -/

open Filter Topology

/-! ## General exchange theorem -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Capture
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Capturing finite sets of curve periods in loop matrices

We simultaneously descend finitely many ordinary generators, each a word
on a cover by the general shrinking results. Descend covers and endpoint
pairs. Then for the base changes of frames, all word coefficients at
the pair are captured by loop matrices at the two points.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Drive Groups

variable {K : IntermediateField ℚ ℂ}

attribute [local instance] analyticCurve

namespace LoopCapture
open IntermediateField

def Catches (K : IntermediateField ℚ ℂ) (s : Set ℂ) :=
  ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι) (V : Vertex K ι),
    Loops V ∧ s ⊆ matrixField qbar V.P

end LoopCapture

open IntermediateField

end OAI.NumberTheory.Transcendence.Curves

/-! ## Flexibility of generators (separated from Recognition) -/
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Localization_Carrier
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
variable {x y z : U A} {p : πpath x y}
variable {n m : ℕ} {R : ℝ}

namespace CarrierProof

/-! ## Radial projection -/

open AffineMap

variable {s : ℝ} {a u v : ℂ}

/-! ## Clipping -/

-- Clipping radii: slightly larger than 1/R and slightly smaller than R
local notation "small(" t ")" => (1 / t * 21 / 20)
local notation "big(" t ")" => (t * 19 / 20)

structure Clip (R : ℝ) (x : U A) (u : ℂ) : Prop where
  norm : ‖u‖ ≤ big(R)
  dist_ge (a : ℂ) : a ∈ A → small(R) ≤ dist u a
  hole (a : ℂ) : a ∈ A → dist (x : ℂ) a ≤ small(R) →
    u = rad small(R) a x
  far : big(R) ≤ ‖(x : ℂ)‖ → u = rad big(R) 0 x
  close : InCore R x → ∀ a ∈ A, dist (x : ℂ) u ≤ dist (x : ℂ) a / 10

/-! ## Grid markers -/

structure Mark (R : ℝ) (x : U A) where
  pt : U A
  grid : GridPoint ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊ pt
  c : ℂ
  clip : Clip R x c
  snap : dist c (pt : ℂ) ≤ 1 / R / 100
  core : InCore R pt

/-- A scale-free tiny edge. -/
structure Tiny (x y : U A) : Prop where
  left {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (x : ℂ) a / 32
  right {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (y : ℂ) a / 32

structure Square (M : Mark R x) (N : Mark R y) : Prop where
  edge : Edge R M.pt N.pt
  hull : ∃ s : Set ℂ, Convex ℝ s ∧ s ⊆ U A ∧
    (x : ℂ) ∈ s ∧ (y : ℂ) ∈ s ∧ (M.pt : ℂ) ∈ s ∧ (N.pt : ℂ) ∈ s

/-! ## Bounded paths to the markers -/

/-! ## Alphabet -/

end CarrierProof

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Localization_Packet
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative localization

Complete the kernel construction.

* Path length estimate on the trimmed region, linear in disc depth.
* Test growth bound, analyticity of pushforward, polynomialization.
* Depth cutoff for the packet. Group the finite weights into the
  required path weights.
-/

noncomputable section

open Set Metric Filter
open Real (exp)

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

namespace Trim

open Disc Poincare

variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}

/-! ## Two motion lemmas -/

/-! ## Group the weights -/

variable {x y : U A} (m : Model (domain A R T) R h x)

def groupWeights (s : Finset (Fiber m.f y)) : πpath x y →₀ ℂ :=
  ∑ i ∈ s, Finsupp.single (m.path i) (m.weight i.z)

def raw (y : U A) := groupWeights m (m.cut y (40*T))

end Trim

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_ArithmeticBridge
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

section Descent

variable [Algebra k ℂ]

def twist (σ : Gal(ℂ/k)) : ℂ ⊗[k] A →ₐ[k] ℂ ⊗[k] A :=
  Algebra.TensorProduct.map σ.toAlgHom (.id k A)

def satIdeal (e : ℂ ⊗[k] A) : Ideal (ℂ ⊗[k] A) :=
  Ideal.span (range fun σ => twist σ e)

end Descent

end OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

@[reducible] noncomputable def ec60404_825_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11805826133807176351748) ec60404_825_1_72

@[reducible] noncomputable def ec60404_825_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_825_1_184

@[reducible] noncomputable def ec60404_825_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_151

@[reducible] noncomputable def ec60404_825_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_89

@[reducible] noncomputable def ec60404_825_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5131993944444473209520428) ec60404_825_1_216

@[reducible] noncomputable def ec60404_825_1_510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_389

@[reducible] noncomputable def ec60404_825_1_514 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_315

@[reducible] noncomputable def ec60404_825_1_518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_825_1_417

@[reducible] noncomputable def ec60404_825_1_536 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779105068) ec60404_825_1_286

@[reducible] noncomputable def ec60404_825_1_540 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_430

@[reducible] noncomputable def ec60404_825_1_559 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_394

@[reducible] noncomputable def ec60404_825_1_603 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_355

@[reducible] noncomputable def ec60404_825_1_615 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_318

@[reducible] noncomputable def ec60404_825_1_621 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_397

@[reducible] noncomputable def ec60404_825_1_626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25659969722222366047602140) ec60404_825_1_371

@[reducible] noncomputable def ec60404_825_1_657 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_338

@[reducible] noncomputable def ec60404_825_1_661 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_412

@[reducible] noncomputable def ec60404_825_1_664 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_825_1_307

@[reducible] noncomputable def ec60404_825_1_682 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142610684313612) ec60404_825_1_297

@[reducible] noncomputable def ec60404_825_1_871 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_661

@[reducible] noncomputable def ec60404_825_1_891 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_540

@[reducible] noncomputable def ec60404_825_1_937 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_514

@[reducible] noncomputable def ec60404_825_1_947 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_651

@[reducible] noncomputable def ec60404_825_1_954 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_615

@[reducible] noncomputable def ec60404_825_1_958 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_825_1_518

@[reducible] noncomputable def ec60404_825_1_964 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_603

@[reducible] noncomputable def ec60404_825_1_973 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_559

@[reducible] noncomputable def ec60404_825_1_978 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_563

@[reducible] noncomputable def ec60404_825_1_983 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_510

@[reducible] noncomputable def ec60404_825_1_988 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_657

@[reducible] noncomputable def ec60404_825_1_996 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_582

@[reducible] noncomputable def ec60404_825_1_1019 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_653

@[reducible] noncomputable def ec60404_825_1_1021 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_650

@[reducible] noncomputable def ec60404_825_1_1031 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_656

@[reducible] noncomputable def ec60404_825_1_1043 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_607

@[reducible] noncomputable def ec60404_825_1_1053 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_595

@[reducible] noncomputable def ec60404_825_1_1056 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_597

@[reducible] noncomputable def ec60404_825_1_1071 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_621

@[reducible] noncomputable def ec60404_825_1_1080 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_825_1_664

@[reducible] noncomputable def ec60404_825_1_1112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_512

@[reducible] noncomputable def ec60404_825_1_1166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1112

@[reducible] noncomputable def ec60404_825_1_1189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1043

@[reducible] noncomputable def ec60404_825_1_1230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_1019

@[reducible] noncomputable def ec60404_825_1_1236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_937

@[reducible] noncomputable def ec60404_825_1_1266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_988

@[reducible] noncomputable def ec60404_825_1_1276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1021

@[reducible] noncomputable def ec60404_825_1_1277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_1053

@[reducible] noncomputable def ec60404_825_1_1322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_1056

@[reducible] noncomputable def ec60404_825_1_1364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_947

@[reducible] noncomputable def ec60404_825_1_1394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_1071

@[reducible] noncomputable def ec60404_825_1_1422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_891

@[reducible] noncomputable def ec60404_825_1_1435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_871

@[reducible] noncomputable def ec60404_825_1_1441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79228162514264337597839048712400) ec60404_825_1_1016

@[reducible] noncomputable def ec60404_825_1_1450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_964

@[reducible] noncomputable def ec60404_825_1_1461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_996

@[reducible] noncomputable def ec60404_825_1_1466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_973

@[reducible] noncomputable def ec60404_825_1_1475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1031

@[reducible] noncomputable def ec60404_825_1_1496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_983

@[reducible] noncomputable def ec60404_825_1_1498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_954

@[reducible] noncomputable def ec60404_825_1_1549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_1230

@[reducible] noncomputable def ec60404_825_1_1562 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1189

@[reducible] noncomputable def ec60404_825_1_1571 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_1256

@[reducible] noncomputable def ec60404_825_1_1572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_1236

@[reducible] noncomputable def ec60404_825_1_1585 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_1461

@[reducible] noncomputable def ec60404_825_1_1597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_1496

@[reducible] noncomputable def ec60404_825_1_1600 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1475

@[reducible] noncomputable def ec60404_825_1_1609 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_1266

@[reducible] noncomputable def ec60404_825_1_1635 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1276

@[reducible] noncomputable def ec60404_825_1_1637 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_1394

@[reducible] noncomputable def ec60404_825_1_1675 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_1322

@[reducible] noncomputable def ec60404_825_1_1682 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_1466

@[reducible] noncomputable def ec60404_825_1_1683 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1166

@[reducible] noncomputable def ec60404_825_1_1688 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_1450

@[reducible] noncomputable def ec60404_825_1_1690 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_1364

@[reducible] noncomputable def ec60404_825_1_1702 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_1435

@[reducible] noncomputable def ec60404_825_1_1741 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_1498

@[reducible] noncomputable def ec60404_825_1_1744 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_1277

@[reducible] noncomputable def ec60404_825_1_1745 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_1422

@[reducible] noncomputable def ec60404_825_1_1775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_1572

@[reducible] noncomputable def ec60404_825_1_1778 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_1637

@[reducible] noncomputable def ec60404_825_1_1809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_1690

@[reducible] noncomputable def ec60404_825_1_1811 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1600

@[reducible] noncomputable def ec60404_825_1_1812 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1635

@[reducible] noncomputable def ec60404_825_1_1819 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_1571

@[reducible] noncomputable def ec60404_825_1_1824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_1744

@[reducible] noncomputable def ec60404_825_1_1835 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_1597

@[reducible] noncomputable def ec60404_825_1_1839 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1683

@[reducible] noncomputable def ec60404_825_1_1842 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_1675

@[reducible] noncomputable def ec60404_825_1_1848 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1562

@[reducible] noncomputable def ec60404_825_1_1850 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_1688

@[reducible] noncomputable def ec60404_825_1_1870 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_1741

@[reducible] noncomputable def ec60404_825_1_1877 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_1682

@[reducible] noncomputable def ec60404_825_1_1892 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_1609

@[reducible] noncomputable def ec60404_825_1_1894 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_1702

@[reducible] noncomputable def ec60404_825_1_1896 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_1745

@[reducible] noncomputable def ec60404_825_1_1900 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_1549

@[reducible] noncomputable def ec60404_825_1_1904 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_1585

@[reducible] noncomputable def ec60404_825_1_1930 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_1835

@[reducible] noncomputable def ec60404_825_1_1941 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_1809

@[reducible] noncomputable def ec60404_825_1_1942 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_1877

@[reducible] noncomputable def ec60404_825_1_1943 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_1892

@[reducible] noncomputable def ec60404_825_1_1944 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1839

@[reducible] noncomputable def ec60404_825_1_1945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1811

@[reducible] noncomputable def ec60404_825_1_1947 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1848

@[reducible] noncomputable def ec60404_825_1_1951 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_1842

@[reducible] noncomputable def ec60404_825_1_1954 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_1896

@[reducible] noncomputable def ec60404_825_1_1957 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_1904

@[reducible] noncomputable def ec60404_825_1_1960 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_1824

@[reducible] noncomputable def ec60404_825_1_1967 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_1894

@[reducible] noncomputable def ec60404_825_1_1969 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_1775

@[reducible] noncomputable def ec60404_825_1_1975 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_1819

@[reducible] noncomputable def ec60404_825_1_1980 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_1778

@[reducible] noncomputable def ec60404_825_1_1983 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_1870

@[reducible] noncomputable def ec60404_825_1_1990 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1812

@[reducible] noncomputable def ec60404_825_1_1994 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_1850

@[reducible] noncomputable def ec60404_825_1_2020 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_1942

@[reducible] noncomputable def ec60404_825_1_2031 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_1975

@[reducible] noncomputable def ec60404_825_1_2035 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1945

@[reducible] noncomputable def ec60404_825_1_2036 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_1960

@[reducible] noncomputable def ec60404_825_1_2037 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_1941

@[reducible] noncomputable def ec60404_825_1_2041 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_1994

@[reducible] noncomputable def ec60404_825_1_2044 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_1981

@[reducible] noncomputable def ec60404_825_1_2048 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_1943

@[reducible] noncomputable def ec60404_825_1_2049 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_1983

@[reducible] noncomputable def ec60404_825_1_2053 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1990

@[reducible] noncomputable def ec60404_825_1_2054 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_1954

@[reducible] noncomputable def ec60404_825_1_2055 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_1930

@[reducible] noncomputable def ec60404_825_1_2058 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_1980

@[reducible] noncomputable def ec60404_825_1_2059 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_1951

@[reducible] noncomputable def ec60404_825_1_2060 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1944

@[reducible] noncomputable def ec60404_825_1_2075 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_1936

@[reducible] noncomputable def ec60404_825_1_2076 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_1957

@[reducible] noncomputable def ec60404_825_1_2081 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1947

@[reducible] noncomputable def ec60404_825_1_2086 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_1969

@[reducible] noncomputable def ec60404_825_1_2090 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_1967

@[reducible] noncomputable def ec60404_825_1_2112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2059

@[reducible] noncomputable def ec60404_825_1_2115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2081

@[reducible] noncomputable def ec60404_825_1_2116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2037

@[reducible] noncomputable def ec60404_825_1_2122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_2058

@[reducible] noncomputable def ec60404_825_1_2125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2076

@[reducible] noncomputable def ec60404_825_1_2127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2075

@[reducible] noncomputable def ec60404_825_1_2138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2060

@[reducible] noncomputable def ec60404_825_1_2139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2053

@[reducible] noncomputable def ec60404_825_1_2142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_2086

@[reducible] noncomputable def ec60404_825_1_2144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_2041

@[reducible] noncomputable def ec60404_825_1_2148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2035

@[reducible] noncomputable def ec60404_825_1_2152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2020

@[reducible] noncomputable def ec60404_825_1_2153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_2049

@[reducible] noncomputable def ec60404_825_1_2156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_2054

@[reducible] noncomputable def ec60404_825_1_2162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_2090

@[reducible] noncomputable def ec60404_825_1_2163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2031

@[reducible] noncomputable def ec60404_825_1_2165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2048

@[reducible] noncomputable def ec60404_825_1_2176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2044

@[reducible] noncomputable def ec60404_825_1_2178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_2055

@[reducible] noncomputable def ec60404_825_1_2191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2125

@[reducible] noncomputable def ec60404_825_1_2197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2177

@[reducible] noncomputable def ec60404_825_1_2198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2152

@[reducible] noncomputable def ec60404_825_1_2199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2112

@[reducible] noncomputable def ec60404_825_1_2207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2138

@[reducible] noncomputable def ec60404_825_1_2213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2165

@[reducible] noncomputable def ec60404_825_1_2219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2127

@[reducible] noncomputable def ec60404_825_1_2222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2115

@[reducible] noncomputable def ec60404_825_1_2233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2116

@[reducible] noncomputable def ec60404_825_1_2240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_2142

@[reducible] noncomputable def ec60404_825_1_2241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2163

@[reducible] noncomputable def ec60404_825_1_2242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_2178

@[reducible] noncomputable def ec60404_825_1_2243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_2144

@[reducible] noncomputable def ec60404_825_1_2260 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_2162

@[reducible] noncomputable def ec60404_825_1_2261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2176

@[reducible] noncomputable def ec60404_825_1_2267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2139

@[reducible] noncomputable def ec60404_825_1_2278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2148

@[reducible] noncomputable def ec60404_825_1_2279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_2122

@[reducible] noncomputable def ec60404_825_1_2281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_2156

@[reducible] noncomputable def ec60404_825_1_2309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_2240

@[reducible] noncomputable def ec60404_825_1_2311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2191

@[reducible] noncomputable def ec60404_825_1_2314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2265

@[reducible] noncomputable def ec60404_825_1_2323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2219

@[reducible] noncomputable def ec60404_825_1_2332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_2281

@[reducible] noncomputable def ec60404_825_1_2343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2222

@[reducible] noncomputable def ec60404_825_1_2344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_2260

@[reducible] noncomputable def ec60404_825_1_2345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2198

@[reducible] noncomputable def ec60404_825_1_2357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_2279

@[reducible] noncomputable def ec60404_825_1_2365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_2242

@[reducible] noncomputable def ec60404_825_1_2377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2267

@[reducible] noncomputable def ec60404_825_1_2378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2261

@[reducible] noncomputable def ec60404_825_1_2381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2213

@[reducible] noncomputable def ec60404_825_1_2382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2241

@[reducible] noncomputable def ec60404_825_1_2383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2233

@[reducible] noncomputable def ec60404_825_1_2392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_2243

@[reducible] noncomputable def ec60404_825_1_2396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2197

@[reducible] noncomputable def ec60404_825_1_2398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2278

@[reducible] noncomputable def ec60404_825_1_2405 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2199

@[reducible] noncomputable def ec60404_825_1_2409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2207

@[reducible] noncomputable def ec60404_825_1_2423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2378

@[reducible] noncomputable def ec60404_825_1_2427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2396

@[reducible] noncomputable def ec60404_825_1_2429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2383

@[reducible] noncomputable def ec60404_825_1_2438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_2365

@[reducible] noncomputable def ec60404_825_1_2441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2381

@[reducible] noncomputable def ec60404_825_1_2442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2343

@[reducible] noncomputable def ec60404_825_1_2444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_2344

@[reducible] noncomputable def ec60404_825_1_2454 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2377

@[reducible] noncomputable def ec60404_825_1_2459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_2357

@[reducible] noncomputable def ec60404_825_1_2462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2370

@[reducible] noncomputable def ec60404_825_1_2472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2382

@[reducible] noncomputable def ec60404_825_1_2478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2409

@[reducible] noncomputable def ec60404_825_1_2483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2323

@[reducible] noncomputable def ec60404_825_1_2487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_2392

@[reducible] noncomputable def ec60404_825_1_2492 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2314

@[reducible] noncomputable def ec60404_825_1_2493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2398

@[reducible] noncomputable def ec60404_825_1_2496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2311

@[reducible] noncomputable def ec60404_825_1_2505 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2405

@[reducible] noncomputable def ec60404_825_1_2510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2345

@[reducible] noncomputable def ec60404_825_1_2514 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2400

@[reducible] noncomputable def ec60404_825_1_2547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2483

@[reducible] noncomputable def ec60404_825_1_2550 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2429

@[reducible] noncomputable def ec60404_825_1_2554 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2441

@[reducible] noncomputable def ec60404_825_1_2559 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_2438

@[reducible] noncomputable def ec60404_825_1_2565 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2442

@[reducible] noncomputable def ec60404_825_1_2569 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2472

@[reducible] noncomputable def ec60404_825_1_2573 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2496

@[reducible] noncomputable def ec60404_825_1_2576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2514

@[reducible] noncomputable def ec60404_825_1_2587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2493

@[reducible] noncomputable def ec60404_825_1_2590 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2423

@[reducible] noncomputable def ec60404_825_1_2591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2478

@[reducible] noncomputable def ec60404_825_1_2594 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2462

@[reducible] noncomputable def ec60404_825_1_2596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2454

@[reducible] noncomputable def ec60404_825_1_2599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2427

@[reducible] noncomputable def ec60404_825_1_2600 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2505

@[reducible] noncomputable def ec60404_825_1_2601 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2492

@[reducible] noncomputable def ec60404_825_1_2605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2510

@[reducible] noncomputable def ec60404_825_1_2656 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2576

@[reducible] noncomputable def ec60404_825_1_2662 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2550

@[reducible] noncomputable def ec60404_825_1_2676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2599

@[reducible] noncomputable def ec60404_825_1_2678 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2587

@[reducible] noncomputable def ec60404_825_1_2683 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2605

@[reducible] noncomputable def ec60404_825_1_2689 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2565

@[reducible] noncomputable def ec60404_825_1_2691 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2591

@[reducible] noncomputable def ec60404_825_1_2692 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2594

@[reducible] noncomputable def ec60404_825_1_2699 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2554

@[reducible] noncomputable def ec60404_825_1_2702 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2596

@[reducible] noncomputable def ec60404_825_1_2704 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2547

@[reducible] noncomputable def ec60404_825_1_2706 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2600

@[reducible] noncomputable def ec60404_825_1_2711 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2590

@[reducible] noncomputable def ec60404_825_1_2720 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2573

@[reducible] noncomputable def ec60404_825_1_2723 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2569

@[reducible] noncomputable def ec60404_825_1_2724 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2601

@[reducible] noncomputable def ec60404_825_1_2747 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2656

@[reducible] noncomputable def ec60404_825_1_2751 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2723

@[reducible] noncomputable def ec60404_825_1_2753 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2692

@[reducible] noncomputable def ec60404_825_1_2756 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2704

@[reducible] noncomputable def ec60404_825_1_2759 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2691

@[reducible] noncomputable def ec60404_825_1_2768 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2724

@[reducible] noncomputable def ec60404_825_1_2786 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2699

@[reducible] noncomputable def ec60404_825_1_2787 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2676

@[reducible] noncomputable def ec60404_825_1_2788 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2711

@[reducible] noncomputable def ec60404_825_1_2789 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2683

@[reducible] noncomputable def ec60404_825_1_2797 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2662

@[reducible] noncomputable def ec60404_825_1_2799 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2689

@[reducible] noncomputable def ec60404_825_1_2802 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2702

@[reducible] noncomputable def ec60404_825_1_2803 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2720

@[reducible] noncomputable def ec60404_825_1_2805 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2706

@[reducible] noncomputable def ec60404_825_1_2808 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2678

@[reducible] noncomputable def ec60404_825_1_2826 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2747

@[reducible] noncomputable def ec60404_825_1_2827 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2787

@[reducible] noncomputable def ec60404_825_1_2830 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2799

@[reducible] noncomputable def ec60404_825_1_2839 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2789

@[reducible] noncomputable def ec60404_825_1_2849 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2751

@[reducible] noncomputable def ec60404_825_1_2851 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2786

@[reducible] noncomputable def ec60404_825_1_2852 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2797

@[reducible] noncomputable def ec60404_825_1_2853 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2753

@[reducible] noncomputable def ec60404_825_1_2859 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2805

@[reducible] noncomputable def ec60404_825_1_2862 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2788

@[reducible] noncomputable def ec60404_825_1_2873 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2756

@[reducible] noncomputable def ec60404_825_1_2875 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2759

@[reducible] noncomputable def ec60404_825_1_2878 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2803

@[reducible] noncomputable def ec60404_825_1_2885 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2768

@[reducible] noncomputable def ec60404_825_1_2893 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2808

@[reducible] noncomputable def ec60404_825_1_2897 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2802

@[reducible] noncomputable def ec60404_825_1_2914 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2859

@[reducible] noncomputable def ec60404_825_1_2915 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2878

@[reducible] noncomputable def ec60404_825_1_2919 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2826

@[reducible] noncomputable def ec60404_825_1_2926 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2827

@[reducible] noncomputable def ec60404_825_1_2929 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2839

@[reducible] noncomputable def ec60404_825_1_2930 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2893

@[reducible] noncomputable def ec60404_825_1_2931 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2897

@[reducible] noncomputable def ec60404_825_1_2936 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2853

@[reducible] noncomputable def ec60404_825_1_2937 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2875

@[reducible] noncomputable def ec60404_825_1_2938 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2852

@[reducible] noncomputable def ec60404_825_1_2939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2830

@[reducible] noncomputable def ec60404_825_1_2945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2885

@[reducible] noncomputable def ec60404_825_1_2947 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2873

@[reducible] noncomputable def ec60404_825_1_2951 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2849

@[reducible] noncomputable def ec60404_825_1_2968 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2862

@[reducible] noncomputable def ec60404_825_1_2969 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2851

@[reducible] noncomputable def ec60404_825_1_2995 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2926

@[reducible] noncomputable def ec60404_825_1_2996 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2938

@[reducible] noncomputable def ec60404_825_1_3004 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2919

@[reducible] noncomputable def ec60404_825_1_3006 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2968

@[reducible] noncomputable def ec60404_825_1_3009 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2969

@[reducible] noncomputable def ec60404_825_1_3010 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2936

@[reducible] noncomputable def ec60404_825_1_3011 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2929

@[reducible] noncomputable def ec60404_825_1_3024 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2947

@[reducible] noncomputable def ec60404_825_1_3027 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2914

@[reducible] noncomputable def ec60404_825_1_3028 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2930

@[reducible] noncomputable def ec60404_825_1_3038 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2931

@[reducible] noncomputable def ec60404_825_1_3044 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2937

@[reducible] noncomputable def ec60404_825_1_3047 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2939

@[reducible] noncomputable def ec60404_825_1_3049 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2945

@[reducible] noncomputable def ec60404_825_1_3055 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2915

@[reducible] noncomputable def ec60404_825_1_3056 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2951

@[reducible] noncomputable def ec60404_825_1_3082 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3047

@[reducible] noncomputable def ec60404_825_1_3083 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3024

@[reducible] noncomputable def ec60404_825_1_3084 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3056

@[reducible] noncomputable def ec60404_825_1_3088 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3006

@[reducible] noncomputable def ec60404_825_1_3091 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3038

@[reducible] noncomputable def ec60404_825_1_3092 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3044

@[reducible] noncomputable def ec60404_825_1_3094 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_3028

@[reducible] noncomputable def ec60404_825_1_3095 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_3049

@[reducible] noncomputable def ec60404_825_1_3096 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_3009

@[reducible] noncomputable def ec60404_825_1_3100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_3011

@[reducible] noncomputable def ec60404_825_1_3104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_3010

@[reducible] noncomputable def ec60404_825_1_3105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_3004

@[reducible] noncomputable def ec60404_825_1_3106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3055

@[reducible] noncomputable def ec60404_825_1_3125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_3027

@[reducible] noncomputable def ec60404_825_1_3135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2996

@[reducible] noncomputable def ec60404_825_1_3160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3106

@[reducible] noncomputable def ec60404_825_1_3161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3088

@[reducible] noncomputable def ec60404_825_1_3164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3091

@[reducible] noncomputable def ec60404_825_1_3173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_3105

@[reducible] noncomputable def ec60404_825_1_3177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_3104

@[reducible] noncomputable def ec60404_825_1_3181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3083

@[reducible] noncomputable def ec60404_825_1_3183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3092

@[reducible] noncomputable def ec60404_825_1_3187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_3125

@[reducible] noncomputable def ec60404_825_1_3191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3084

@[reducible] noncomputable def ec60404_825_1_3198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_3094

@[reducible] noncomputable def ec60404_825_1_3199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3082

@[reducible] noncomputable def ec60404_825_1_3201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3135

@[reducible] noncomputable def ec60404_825_1_3231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3201

@[reducible] noncomputable def ec60404_825_1_3236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_3198

@[reducible] noncomputable def ec60404_825_1_3237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3191

@[reducible] noncomputable def ec60404_825_1_3240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3183

@[reducible] noncomputable def ec60404_825_1_3244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3164

@[reducible] noncomputable def ec60404_825_1_3262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3199

@[reducible] noncomputable def ec60404_825_1_3266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3161

@[reducible] noncomputable def ec60404_825_1_3271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3160

@[reducible] noncomputable def ec60404_825_1_3276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3181

@[reducible] noncomputable def ec60404_825_1_3277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_3177

@[reducible] noncomputable def ec60404_825_1_3281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_3173

@[reducible] noncomputable def ec60404_825_1_3295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3271

@[reducible] noncomputable def ec60404_825_1_3303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3266

@[reducible] noncomputable def ec60404_825_1_3307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3276

@[reducible] noncomputable def ec60404_825_1_3314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3231

@[reducible] noncomputable def ec60404_825_1_3316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3244

@[reducible] noncomputable def ec60404_825_1_3323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3240

@[reducible] noncomputable def ec60404_825_1_3338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3262

@[reducible] noncomputable def ec60404_825_1_3339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3237

@[reducible] noncomputable def ec60404_825_1_3362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3303

@[reducible] noncomputable def ec60404_825_1_3373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3316

@[reducible] noncomputable def ec60404_825_1_3385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3314

@[reducible] noncomputable def ec60404_825_1_3397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3338

@[reducible] noncomputable def ec60404_825_1_3399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3307

@[reducible] noncomputable def ec60404_825_1_3402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3339

@[reducible] noncomputable def ec60404_825_1_3403 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3295

@[reducible] noncomputable def ec60404_825_1_3405 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3323

@[reducible] noncomputable def ec60404_825_1_3422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3405

@[reducible] noncomputable def ec60404_825_1_3430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3403

@[reducible] noncomputable def ec60404_825_1_3431 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3402

@[reducible] noncomputable def ec60404_825_1_3433 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3385

@[reducible] noncomputable def ec60404_825_1_3443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3362

@[reducible] noncomputable def ec60404_825_1_3452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3373

@[reducible] noncomputable def ec60404_825_1_3462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3399

@[reducible] noncomputable def ec60404_825_1_3468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3397

@[reducible] noncomputable def ec60404_825_1_3486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3422

@[reducible] noncomputable def ec60404_825_1_3488 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3443

@[reducible] noncomputable def ec60404_825_1_3491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3433

@[reducible] noncomputable def ec60404_825_1_3495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3452

@[reducible] noncomputable def ec60404_825_1_3521 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3468

@[reducible] noncomputable def ec60404_825_1_3527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3430

@[reducible] noncomputable def ec60404_825_1_3548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3521

@[reducible] noncomputable def ec60404_825_1_3553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3488

@[reducible] noncomputable def ec60404_825_1_3610 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3548

@[reducible] noncomputable def ec60404_825_1_8468 :
    Nat → Real → Real :=
  fun (dk : Nat) (A : Real) ↦ ec60404_825_1_6075 dk A

@[reducible] noncomputable def ec60404_825_1_9726 :
    Nat → Real → Real :=
  fun (dk : Nat) (A : Real) ↦ ec60404_825_1_8468 dk A

@[reducible] noncomputable def ec60404_825_1_9792 :
    Nat → Real → Nat → Real :=
  fun (dk : Nat) (A : Real) (z : Nat) ↦ ec60404_825_1_9276 dk A z

@[reducible] noncomputable def ec60404_825_1_10614 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_651) :=
  fun (A : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_651 ec60404_825_1_2123 (ec60404_825_1_10490 A m)

@[reducible] noncomputable def ec60404_825_1_10615 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291816) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291816) ec60404_825_1_357) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291816) ec60404_825_1_357 (ec60404_825_1_10014 z m) (ec60404_825_1_10309 z m)

@[reducible] noncomputable def ec60404_825_1_10616 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908692400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_615) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908692400) ec60404_825_1_615 (ec60404_825_1_9851 m) (ec60404_825_1_10418 z m)

@[reducible] noncomputable def ec60404_825_1_10619 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_540) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) ec60404_825_1_540 (ec60404_825_1_10014 z m) (ec60404_825_1_10336 m)

@[reducible] noncomputable def ec60404_825_1_10624 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_621) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_621 (ec60404_825_1_10014 z m) (ec60404_825_1_10350 m)

@[reducible] noncomputable def ec60404_825_1_10626 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (z m : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_10265 z m) (ec60404_825_1_10317 m)

@[reducible] noncomputable def ec60404_825_1_10627 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_657) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_657 (ec60404_825_1_10033 m) (ec60404_825_1_10335 z m)

@[reducible] noncomputable def ec60404_825_1_10629 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (m : Nat) ↦ ec60404_825_1_631 (ec60404_825_1_9820 m) (ec60404_825_1_10488 m)

@[reducible] noncomputable def ec60404_825_1_10630 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_661) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_661 (ec60404_825_1_10014 z m) (ec60404_825_1_10361 m)

@[reducible] noncomputable def ec60404_825_1_10640 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_510) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_510 (ec60404_825_1_8601 z) (ec60404_825_1_10498 z m)

@[reducible] noncomputable def ec60404_825_1_10649 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2075) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2075 (ec60404_825_1_8509 z) (ec60404_825_1_10524 A z m)

@[reducible] noncomputable def ec60404_825_1_10652 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_355) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_355 (ec60404_825_1_10189 z m) (ec60404_825_1_10291 m)

@[reducible] noncomputable def ec60404_825_1_10654 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2044) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2044 (ec60404_825_1_119 m) (ec60404_825_1_10511 A z m)

@[reducible] noncomputable def ec60404_825_1_10657 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_315) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) ec60404_825_1_315 (ec60404_825_1_10189 z m) (ec60404_825_1_10296 m)

@[reducible] noncomputable def ec60404_825_1_10658 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11805826133807176351748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11805826133807176351748) ec60404_825_1_281) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11805826133807176351748) ec60404_825_1_281 (ec60404_825_1_10142 z m) (ec60404_825_1_10303 z m)

@[reducible] noncomputable def ec60404_825_1_10661 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41018483035779105068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779105068) ec60404_825_1_536) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41018483035779105068) ec60404_825_1_536 (ec60404_825_1_10013 z m) (ec60404_825_1_10382 z m)

@[reducible] noncomputable def ec60404_825_1_10674 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_1056) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_1056 (ec60404_825_1_8601 z) (ec60404_825_1_10527 z m)

@[reducible] noncomputable def ec60404_825_1_10679 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_825_1_129 (ec60404_825_1_10608 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec60404_825_1_10680 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_1019) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371800) ec60404_825_1_1019 (ec60404_825_1_10136 z m) (ec60404_825_1_10345 z m)

@[reducible] noncomputable def ec60404_825_1_10684 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79228162514264337597839048712400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79228162514264337597839048712400) ec60404_825_1_1441) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79228162514264337597839048712400) ec60404_825_1_1441 ec60404_825_1_269 (ec60404_825_1_10584 z m)

@[reducible] noncomputable def ec60404_825_1_10687 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (z m : Nat) ↦ ec60404_825_1_8625 z (ec60404_825_1_10626 z m)

@[reducible] noncomputable def ec60404_825_1_10692 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142610684313612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142610684313612) ec60404_825_1_682) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142610684313612) ec60404_825_1_682 (ec60404_825_1_10142 z m) (ec60404_825_1_10340 z m)

@[reducible] noncomputable def ec60404_825_1_10703 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (z m : Nat) ↦ ec60404_825_1_631 (ec60404_825_1_9833 z m) (ec60404_825_1_10539 z m)

@[reducible] noncomputable def ec60404_825_1_10706 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_1304) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_1304 (ec60404_825_1_3394 A) (ec60404_825_1_10583 z m)

@[reducible] noncomputable def ec60404_825_1_10711 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_1571) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_1571 (ec60404_825_1_8608 z) (ec60404_825_1_10567 z m)

@[reducible] noncomputable def ec60404_825_1_10713 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1043) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1043 ec60404_825_1_2123 (ec60404_825_1_10604 z m)

@[reducible] noncomputable def ec60404_825_1_10714 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (z m : Nat) ↦ ec60404_825_1_10289 z m (ec60404_825_1_10432 z m)

@[reducible] noncomputable def ec60404_825_1_10728 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (z m : Nat) ↦ ec60404_825_1_10289 z m (ec60404_825_1_10431 z m)

@[reducible] noncomputable def ec60404_825_1_10741 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1112) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1112 (ec60404_825_1_8535 z) (ec60404_825_1_10592 z m)

@[reducible] noncomputable def ec60404_825_1_10742 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1021) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1021 (ec60404_825_1_8535 z) (ec60404_825_1_10591 z m)

@[reducible] noncomputable def ec60404_825_1_10744 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_947) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_947 (ec60404_825_1_8883 z) (ec60404_825_1_10614 A m)

@[reducible] noncomputable def ec60404_825_1_10746 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_1053) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347596) ec60404_825_1_1053 (ec60404_825_1_8611 z) (ec60404_825_1_10594 z m)

@[reducible] noncomputable def ec60404_825_1_10748 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_996) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_996 (ec60404_825_1_8535 z) (ec60404_825_1_10603 z m)

@[reducible] noncomputable def ec60404_825_1_10753 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_988) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_988 ec60404_825_1_2123 (ec60404_825_1_10627 z m)

@[reducible] noncomputable def ec60404_825_1_10765 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_825_1_307) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec60404_825_1_307 (ec60404_825_1_9869 z m) (ec60404_825_1_10521 z m)

@[reducible] noncomputable def ec60404_825_1_10769 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_891) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) ec60404_825_1_891 (ec60404_825_1_8489 z) (ec60404_825_1_10619 z m)

@[reducible] noncomputable def ec60404_825_1_10784 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_514) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) ec60404_825_1_514 ec60404_825_1_4661 (ec60404_825_1_10657 z m)

@[reducible] noncomputable def ec60404_825_1_10785 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_983) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_983 (ec60404_825_1_8558 z) (ec60404_825_1_10640 z m)

@[reducible] noncomputable def ec60404_825_1_10794 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_603) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_603 ec60404_825_1_2123 (ec60404_825_1_10652 z m)

@[reducible] noncomputable def ec60404_825_1_10795 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_1071) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_1071 (ec60404_825_1_8489 z) (ec60404_825_1_10624 z m)

@[reducible] noncomputable def ec60404_825_1_10800 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_871) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_871 (ec60404_825_1_8489 z) (ec60404_825_1_10630 z m)

@[reducible] noncomputable def ec60404_825_1_10805 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_1230) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371800) ec60404_825_1_1230 ec60404_825_1_2123 (ec60404_825_1_10680 z m)

@[reducible] noncomputable def ec60404_825_1_10807 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2176) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2176 (ec60404_825_1_8509 z) (ec60404_825_1_10654 A z m)

@[reducible] noncomputable def ec60404_825_1_10808 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (z m : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_10455 z m) (ec60404_825_1_10352 z m)

@[reducible] noncomputable def ec60404_825_1_10814 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5131993944444473209520428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5131993944444473209520428) ec60404_825_1_414) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5131993944444473209520428) ec60404_825_1_414 (ec60404_825_1_10234 z m) (ec60404_825_1_10471 z m)

@[reducible] noncomputable def ec60404_825_1_10820 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_559) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_559 (ec60404_825_1_10152 z m) (ec60404_825_1_10496 z m)

@[reducible] noncomputable def ec60404_825_1_10823 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2514) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2514 (ec60404_825_1_10068 m) (ec60404_825_1_10538 A z m)

@[reducible] noncomputable def ec60404_825_1_10824 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2314) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2314 (ec60404_825_1_10068 m) (ec60404_825_1_10531 A z m)

@[reducible] noncomputable def ec60404_825_1_10825 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2127) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2127 (ec60404_825_1_9777 m) (ec60404_825_1_10649 A z m)

@[reducible] noncomputable def ec60404_825_1_10827 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2462) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2462 (ec60404_825_1_10068 m) (ec60404_825_1_10550 A z m)

@[reducible] noncomputable def ec60404_825_1_10828 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2197) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2197 (ec60404_825_1_10068 m) (ec60404_825_1_10541 A z m)

@[reducible] noncomputable def ec60404_825_1_10830 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1189) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1189 (ec60404_825_1_8535 z) (ec60404_825_1_10713 z m)

@[reducible] noncomputable def ec60404_825_1_10833 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25659969722222366047602140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25659969722222366047602140) ec60404_825_1_626) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25659969722222366047602140) ec60404_825_1_626 (ec60404_825_1_10234 z m) (ec60404_825_1_10486 z m)

@[reducible] noncomputable def ec60404_825_1_10834 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_825_1_129 (ec60404_825_1_10783 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec60404_825_1_10839 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_937) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) ec60404_825_1_937 ec60404_825_1_2123 (ec60404_825_1_10784 z m)

@[reducible] noncomputable def ec60404_825_1_10842 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_1266) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_1266 (ec60404_825_1_8552 z) (ec60404_825_1_10753 z m)

@[reducible] noncomputable def ec60404_825_1_10843 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_1364) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_1364 (ec60404_825_1_8814 z) (ec60404_825_1_10744 A z m)

@[reducible] noncomputable def ec60404_825_1_10846 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_1422) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) ec60404_825_1_1422 (ec60404_825_1_8608 z) (ec60404_825_1_10769 z m)

@[reducible] noncomputable def ec60404_825_1_10848 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_964) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_964 (ec60404_825_1_8601 z) (ec60404_825_1_10794 z m)

@[reducible] noncomputable def ec60404_825_1_10850 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_825_1_518) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec60404_825_1_518 (ec60404_825_1_10333 z m) (ec60404_825_1_10492 z m)

@[reducible] noncomputable def ec60404_825_1_10851 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_1435) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_1435 (ec60404_825_1_8608 z) (ec60404_825_1_10800 z m)

@[reducible] noncomputable def ec60404_825_1_10857 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_1394) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_1394 (ec60404_825_1_8608 z) (ec60404_825_1_10795 z m)

@[reducible] noncomputable def ec60404_825_1_10864 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_1496) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_1496 (ec60404_825_1_9726 dk A) (ec60404_825_1_10785 z m)

@[reducible] noncomputable def ec60404_825_1_10865 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908692400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_954) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908692400) ec60404_825_1_954 (ec60404_825_1_10045 m) (ec60404_825_1_10616 z m)

@[reducible] noncomputable def ec60404_825_1_10870 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_1549) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371800) ec60404_825_1_1549 (ec60404_825_1_8489 z) (ec60404_825_1_10805 z m)

@[reducible] noncomputable def ec60404_825_1_10872 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec60404_825_1_86) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec60404_825_1_86 (ec60404_825_1_10392 z m) (ec60404_825_1_10483 z m)

@[reducible] noncomputable def ec60404_825_1_10873 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2261) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2261 (ec60404_825_1_8503 z) (ec60404_825_1_10807 A z m)

@[reducible] noncomputable def ec60404_825_1_10876 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_563) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec60404_825_1_563 (ec60404_825_1_10234 z m) (ec60404_825_1_10582 z m)

@[reducible] noncomputable def ec60404_825_1_10877 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1031) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1031 (ec60404_825_1_10343 z m) (ec60404_825_1_10535 z m)

@[reducible] noncomputable def ec60404_825_1_10878 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_825_1_664) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec60404_825_1_664 (ec60404_825_1_9836 z m) (ec60404_825_1_10765 z m)

@[reducible] noncomputable def ec60404_825_1_10882 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1166) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1166 (ec60404_825_1_9869 z m) (ec60404_825_1_10741 z m)

@[reducible] noncomputable def ec60404_825_1_10884 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_1461) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_1461 (ec60404_825_1_9869 z m) (ec60404_825_1_10748 z m)

@[reducible] noncomputable def ec60404_825_1_10888 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_973) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_973 (ec60404_825_1_8492 z) (ec60404_825_1_10820 z m)

@[reducible] noncomputable def ec60404_825_1_10890 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1276) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1276 (ec60404_825_1_9869 z m) (ec60404_825_1_10742 z m)

@[reducible] noncomputable def ec60404_825_1_10897 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_1819) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_1819 (ec60404_825_1_10003 z m) (ec60404_825_1_10711 z m)

@[reducible] noncomputable def ec60404_825_1_10904 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_1609) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_1609 (ec60404_825_1_8883 z) (ec60404_825_1_10842 z m)

@[reducible] noncomputable def ec60404_825_1_10906 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_1636) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_1636 (ec60404_825_1_10045 m) (ec60404_825_1_10706 A z m)

@[reducible] noncomputable def ec60404_825_1_10909 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_1690) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_1690 (ec60404_825_1_8864 z) (ec60404_825_1_10843 A z m)

@[reducible] noncomputable def ec60404_825_1_10910 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (z m : Nat) ↦ ec60404_825_1_631 (ec60404_825_1_10035 z m) (ec60404_825_1_10808 z m)

@[reducible] noncomputable def ec60404_825_1_10912 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_1236) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) ec60404_825_1_1236 (ec60404_825_1_8601 z) (ec60404_825_1_10839 z m)

@[reducible] noncomputable def ec60404_825_1_10913 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_1277) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347596) ec60404_825_1_1277 (ec60404_825_1_9971 z m) (ec60404_825_1_10746 z m)

@[reducible] noncomputable def ec60404_825_1_10914 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_1322) :=
  fun (dk z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_1322 (ec60404_825_1_10313 dk z m) (ec60404_825_1_10674 z m)

@[reducible] noncomputable def ec60404_825_1_10915 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_1450) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_1450 (ec60404_825_1_8489 z) (ec60404_825_1_10848 z m)

@[reducible] noncomputable def ec60404_825_1_10923 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908692400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_1498) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908692400) ec60404_825_1_1498 (ec60404_825_1_8489 z) (ec60404_825_1_10865 z m)

@[reducible] noncomputable def ec60404_825_1_10926 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_1597) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_1597 (ec60404_825_1_8489 z) (ec60404_825_1_10864 dk A z m)

@[reducible] noncomputable def ec60404_825_1_10930 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1562) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1562 (ec60404_825_1_9869 z m) (ec60404_825_1_10830 z m)

@[reducible] noncomputable def ec60404_825_1_10933 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1475) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1475 (ec60404_825_1_8489 z) (ec60404_825_1_10877 z m)

@[reducible] noncomputable def ec60404_825_1_10935 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2219) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2219 (ec60404_825_1_9952 m) (ec60404_825_1_10825 A z m)

@[reducible] noncomputable def ec60404_825_1_10941 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2378) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2378 (ec60404_825_1_9777 m) (ec60404_825_1_10873 A z m)

@[reducible] noncomputable def ec60404_825_1_10942 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_978) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec60404_825_1_978 (ec60404_825_1_9836 z m) (ec60404_825_1_10876 z m)

@[reducible] noncomputable def ec60404_825_1_10943 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_1975) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_1975 (ec60404_825_1_9721 A z) (ec60404_825_1_10897 z m)

@[reducible] noncomputable def ec60404_825_1_10944 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_1744) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347596) ec60404_825_1_1744 (ec60404_825_1_8579 z) (ec60404_825_1_10913 z m)

@[reducible] noncomputable def ec60404_825_1_10945 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_1828) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_1828 (ec60404_825_1_8489 z) (ec60404_825_1_10906 A z m)

@[reducible] noncomputable def ec60404_825_1_10947 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_1745) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) ec60404_825_1_1745 (ec60404_825_1_10003 z m) (ec60404_825_1_10846 z m)

@[reducible] noncomputable def ec60404_825_1_10948 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1683) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1683 (ec60404_825_1_9836 z m) (ec60404_825_1_10882 z m)

@[reducible] noncomputable def ec60404_825_1_10949 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_1688) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_1688 (ec60404_825_1_8608 z) (ec60404_825_1_10915 z m)

@[reducible] noncomputable def ec60404_825_1_10950 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_1809) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_1809 (ec60404_825_1_9726 dk A) (ec60404_825_1_10909 A z m)

@[reducible] noncomputable def ec60404_825_1_10951 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1635) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1635 (ec60404_825_1_9836 z m) (ec60404_825_1_10890 z m)

@[reducible] noncomputable def ec60404_825_1_10954 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_1585) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_1585 (ec60404_825_1_9836 z m) (ec60404_825_1_10884 z m)

@[reducible] noncomputable def ec60404_825_1_10955 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_1637) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_1637 (ec60404_825_1_10003 z m) (ec60404_825_1_10857 z m)

@[reducible] noncomputable def ec60404_825_1_10956 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_1702) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_1702 (ec60404_825_1_10003 z m) (ec60404_825_1_10851 z m)

@[reducible] noncomputable def ec60404_825_1_10957 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2576) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2576 (ec60404_825_1_10244 z m) (ec60404_825_1_10823 A z m)

@[reducible] noncomputable def ec60404_825_1_10958 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_1835) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_1835 (ec60404_825_1_8608 z) (ec60404_825_1_10926 dk A z m)

@[reducible] noncomputable def ec60404_825_1_10959 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_1675) :=
  fun (dk z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_1675 (ec60404_825_1_9750 dk z) (ec60404_825_1_10914 dk z m)

@[reducible] noncomputable def ec60404_825_1_10960 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2396) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2396 (ec60404_825_1_10244 z m) (ec60404_825_1_10828 A z m)

@[reducible] noncomputable def ec60404_825_1_10962 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2594) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2594 (ec60404_825_1_10244 z m) (ec60404_825_1_10827 A z m)

@[reducible] noncomputable def ec60404_825_1_10964 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2492) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2492 (ec60404_825_1_10244 z m) (ec60404_825_1_10824 A z m)

@[reducible] noncomputable def ec60404_825_1_10973 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1600) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1600 (ec60404_825_1_8608 z) (ec60404_825_1_10933 z m)

@[reducible] noncomputable def ec60404_825_1_10979 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_1900) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371800) ec60404_825_1_1900 (ec60404_825_1_10142 z m) (ec60404_825_1_10870 z m)

@[reducible] noncomputable def ec60404_825_1_10980 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2423) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2423 (ec60404_825_1_8506 z) (ec60404_825_1_10941 A z m)

@[reducible] noncomputable def ec60404_825_1_10982 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_825_1_958) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec60404_825_1_958 (ec60404_825_1_10234 z m) (ec60404_825_1_10850 z m)

@[reducible] noncomputable def ec60404_825_1_10986 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2031) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2031 (ec60404_825_1_8509 z) (ec60404_825_1_10943 A z m)

@[reducible] noncomputable def ec60404_825_1_10987 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2000) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2000 (ec60404_825_1_8608 z) (ec60404_825_1_10945 A z m)

@[reducible] noncomputable def ec60404_825_1_10988 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1848) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1848 (ec60404_825_1_9836 z m) (ec60404_825_1_10930 z m)

@[reducible] noncomputable def ec60404_825_1_10989 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1812) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1812 (ec60404_825_1_8483 z) (ec60404_825_1_10951 z m)

@[reducible] noncomputable def ec60404_825_1_10990 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1839) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1839 (ec60404_825_1_8483 z) (ec60404_825_1_10948 z m)

@[reducible] noncomputable def ec60404_825_1_10991 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_825_1_1080) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec60404_825_1_1080 (ec60404_825_1_10234 z m) (ec60404_825_1_10878 z m)

@[reducible] noncomputable def ec60404_825_1_10992 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_1904) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_1904 (ec60404_825_1_8483 z) (ec60404_825_1_10954 z m)

@[reducible] noncomputable def ec60404_825_1_10994 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_1466) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_1466 (ec60404_825_1_10232 z m) (ec60404_825_1_10888 z m)

@[reducible] noncomputable def ec60404_825_1_10996 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_1572) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) ec60404_825_1_1572 (ec60404_825_1_10082 m) (ec60404_825_1_10912 z m)

@[reducible] noncomputable def ec60404_825_1_10997 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_1892) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_1892 (ec60404_825_1_10058 m) (ec60404_825_1_10904 z m)

@[reducible] noncomputable def ec60404_825_1_10998 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_1941) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_1941 (ec60404_825_1_8489 z) (ec60404_825_1_10950 dk A z m)

@[reducible] noncomputable def ec60404_825_1_10999 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2067) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2143 ec60404_825_1_2193 (ec60404_825_1_10987 A z m)

@[reducible] noncomputable def ec60404_825_1_11002 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_1824) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347596) ec60404_825_1_1824 (ec60404_825_1_9778 m) (ec60404_825_1_10944 z m)

@[reducible] noncomputable def ec60404_825_1_11021 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1811) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1811 (ec60404_825_1_8673 z) (ec60404_825_1_10973 z m)

@[reducible] noncomputable def ec60404_825_1_11032 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2323) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2323 (ec60404_825_1_10068 m) (ec60404_825_1_10935 A z m)

@[reducible] noncomputable def ec60404_825_1_11034 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2067) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2143 (ec60404_825_1_9721 A z) (ec60404_825_1_10987 A z m)

@[reducible] noncomputable def ec60404_825_1_11035 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908692400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_1741) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908692400) ec60404_825_1_1741 (ec60404_825_1_10158 z m) (ec60404_825_1_10923 z m)

@[reducible] noncomputable def ec60404_825_1_11036 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1947) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_1947 (ec60404_825_1_8483 z) (ec60404_825_1_10988 z m)

@[reducible] noncomputable def ec60404_825_1_11044 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_1957) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_1957 (ec60404_825_1_8489 z) (ec60404_825_1_10992 z m)

@[reducible] noncomputable def ec60404_825_1_11046 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2157) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2255 (ec60404_825_1_9721 A z) (ec60404_825_1_10999 A z m)

@[reducible] noncomputable def ec60404_825_1_11047 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_1896) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) ec60404_825_1_1896 (ec60404_825_1_10031 z m) (ec60404_825_1_10947 z m)

@[reducible] noncomputable def ec60404_825_1_11048 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_1894) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_1894 (ec60404_825_1_10031 z m) (ec60404_825_1_10956 z m)

@[reducible] noncomputable def ec60404_825_1_11049 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_1682) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_1682 (ec60404_825_1_8579 z) (ec60404_825_1_10994 z m)

@[reducible] noncomputable def ec60404_825_1_11050 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_1943) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_1943 (ec60404_825_1_8489 z) (ec60404_825_1_10997 z m)

@[reducible] noncomputable def ec60404_825_1_11051 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1944) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_1944 (ec60404_825_1_8489 z) (ec60404_825_1_10990 z m)

@[reducible] noncomputable def ec60404_825_1_11052 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2037) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2037 (ec60404_825_1_8872 z) (ec60404_825_1_10998 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11053 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1990) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_1990 (ec60404_825_1_8489 z) (ec60404_825_1_10989 z m)

@[reducible] noncomputable def ec60404_825_1_11054 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_1778) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_1778 (ec60404_825_1_10031 z m) (ec60404_825_1_10955 z m)

@[reducible] noncomputable def ec60404_825_1_11055 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2163) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2163 (ec60404_825_1_9777 m) (ec60404_825_1_10986 A z m)

@[reducible] noncomputable def ec60404_825_1_11056 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2692) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2692 (ec60404_825_1_9993 z m) (ec60404_825_1_10962 A z m)

@[reducible] noncomputable def ec60404_825_1_11057 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2427) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2427 (ec60404_825_1_9993 z m) (ec60404_825_1_10960 A z m)

@[reducible] noncomputable def ec60404_825_1_11058 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2656) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2656 (ec60404_825_1_9993 z m) (ec60404_825_1_10957 A z m)

@[reducible] noncomputable def ec60404_825_1_11059 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2157) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2255 (ec60404_825_1_8509 z) (ec60404_825_1_11034 A z m)

@[reducible] noncomputable def ec60404_825_1_11060 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2601) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2601 (ec60404_825_1_9993 z m) (ec60404_825_1_10964 A z m)

@[reducible] noncomputable def ec60404_825_1_11061 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1945) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_1945 (ec60404_825_1_8632 z) (ec60404_825_1_11021 z m)

@[reducible] noncomputable def ec60404_825_1_11063 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2590) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2590 (ec60404_825_1_9952 m) (ec60404_825_1_10980 A z m)

@[reducible] noncomputable def ec60404_825_1_11064 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_1850) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_1850 (ec60404_825_1_10216 z m) (ec60404_825_1_10949 z m)

@[reducible] noncomputable def ec60404_825_1_11066 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2483) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2483 (ec60404_825_1_8575 z) (ec60404_825_1_11032 A z m)

@[reducible] noncomputable def ec60404_825_1_11068 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2250) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2385 (ec60404_825_1_8509 z) (ec60404_825_1_11046 A z m)

@[reducible] noncomputable def ec60404_825_1_11070 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2081) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2081 (ec60404_825_1_8489 z) (ec60404_825_1_11036 z m)

@[reducible] noncomputable def ec60404_825_1_11075 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_1930) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_1930 (ec60404_825_1_10243 z m) (ec60404_825_1_10958 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11076 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_1967) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_1967 (ec60404_825_1_8588 z) (ec60404_825_1_11048 z m)

@[reducible] noncomputable def ec60404_825_1_11077 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_1954) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) ec60404_825_1_1954 (ec60404_825_1_8588 z) (ec60404_825_1_11047 z m)

@[reducible] noncomputable def ec60404_825_1_11078 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2116) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2116 (ec60404_825_1_8608 z) (ec60404_825_1_11052 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11079 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2060) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2060 (ec60404_825_1_8608 z) (ec60404_825_1_11051 z m)

@[reducible] noncomputable def ec60404_825_1_11080 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2053) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2053 (ec60404_825_1_8608 z) (ec60404_825_1_11053 z m)

@[reducible] noncomputable def ec60404_825_1_11081 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2076) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2076 (ec60404_825_1_8608 z) (ec60404_825_1_11044 z m)

@[reducible] noncomputable def ec60404_825_1_11082 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_1980) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_1980 (ec60404_825_1_8588 z) (ec60404_825_1_11054 z m)

@[reducible] noncomputable def ec60404_825_1_11083 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2048) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2048 (ec60404_825_1_8872 z) (ec60404_825_1_11050 z m)

@[reducible] noncomputable def ec60404_825_1_11084 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2250) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2385 (ec60404_825_1_9777 m) (ec60404_825_1_11059 A z m)

@[reducible] noncomputable def ec60404_825_1_11085 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_1842) :=
  fun (dk z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_1842 (ec60404_825_1_10363 dk z m) (ec60404_825_1_10959 dk z m)

@[reducible] noncomputable def ec60404_825_1_11086 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_1960) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347596) ec60404_825_1_1960 (ec60404_825_1_10039 z m) (ec60404_825_1_11002 z m)

@[reducible] noncomputable def ec60404_825_1_11088 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_1775) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) ec60404_825_1_1775 (ec60404_825_1_10185 m) (ec60404_825_1_10996 z m)

@[reducible] noncomputable def ec60404_825_1_11089 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2747) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2747 (ec60404_825_1_9755 m) (ec60404_825_1_11058 A z m)

@[reducible] noncomputable def ec60404_825_1_11092 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2336) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2476 (ec60404_825_1_9777 m) (ec60404_825_1_11068 A z m)

@[reducible] noncomputable def ec60404_825_1_11093 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2547) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2547 (ec60404_825_1_8603 z) (ec60404_825_1_11066 A z m)

@[reducible] noncomputable def ec60404_825_1_11094 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2115) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2115 (ec60404_825_1_8608 z) (ec60404_825_1_11070 z m)

@[reducible] noncomputable def ec60404_825_1_11098 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_1994) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_1994 (ec60404_825_1_9790 m) (ec60404_825_1_11064 z m)

@[reducible] noncomputable def ec60404_825_1_11101 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2035) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2035 (ec60404_825_1_9777 m) (ec60404_825_1_11061 z m)

@[reducible] noncomputable def ec60404_825_1_11107 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_2090) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_2090 (ec60404_825_1_8603 z) (ec60404_825_1_11076 z m)

@[reducible] noncomputable def ec60404_825_1_11116 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2165) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2165 (ec60404_825_1_8608 z) (ec60404_825_1_11083 z m)

@[reducible] noncomputable def ec60404_825_1_11118 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_2058) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_2058 (ec60404_825_1_8603 z) (ec60404_825_1_11082 z m)

@[reducible] noncomputable def ec60404_825_1_11119 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2241) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2241 (ec60404_825_1_9952 m) (ec60404_825_1_11055 A z m)

@[reducible] noncomputable def ec60404_825_1_11123 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_2054) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) ec60404_825_1_2054 (ec60404_825_1_8603 z) (ec60404_825_1_11077 z m)

@[reducible] noncomputable def ec60404_825_1_11129 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_1951) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_1951 (ec60404_825_1_9726 dk A) (ec60404_825_1_11085 dk z m)

@[reducible] noncomputable def ec60404_825_1_11130 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2233) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2233 (ec60404_825_1_9790 m) (ec60404_825_1_11078 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11132 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2336) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2476 (ec60404_825_1_9952 m) (ec60404_825_1_11084 A z m)

@[reducible] noncomputable def ec60404_825_1_11134 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_1969) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) ec60404_825_1_1969 (ec60404_825_1_9726 dk A) (ec60404_825_1_11088 z m)

@[reducible] noncomputable def ec60404_825_1_11135 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2711) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2711 (ec60404_825_1_10068 m) (ec60404_825_1_11063 A z m)

@[reducible] noncomputable def ec60404_825_1_11145 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2501) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2561 (ec60404_825_1_9952 m) (ec60404_825_1_11092 A z m)

@[reducible] noncomputable def ec60404_825_1_11147 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2222) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2222 (ec60404_825_1_9721 A z) (ec60404_825_1_11094 z m)

@[reducible] noncomputable def ec60404_825_1_11148 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2139) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2139 (ec60404_825_1_10003 z m) (ec60404_825_1_11080 z m)

@[reducible] noncomputable def ec60404_825_1_11150 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2125) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2125 (ec60404_825_1_10003 z m) (ec60404_825_1_11081 z m)

@[reducible] noncomputable def ec60404_825_1_11152 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2138) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2138 (ec60404_825_1_10003 z m) (ec60404_825_1_11079 z m)

@[reducible] noncomputable def ec60404_825_1_11159 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2704) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2704 (ec60404_825_1_9851 m) (ec60404_825_1_11093 A z m)

@[reducible] noncomputable def ec60404_825_1_11160 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_2036) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347596) ec60404_825_1_2036 (ec60404_825_1_10021 z m) (ec60404_825_1_11086 z m)

@[reducible] noncomputable def ec60404_825_1_11162 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2059) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_2059 (ec60404_825_1_8606 z) (ec60404_825_1_11129 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11163 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_2055) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_2055 (ec60404_825_1_10300 z m) (ec60404_825_1_11075 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11164 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_2041) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_2041 (ec60404_825_1_9927 z m) (ec60404_825_1_11098 z m)

@[reducible] noncomputable def ec60404_825_1_11165 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2148) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2148 (ec60404_825_1_9952 m) (ec60404_825_1_11101 z m)

@[reducible] noncomputable def ec60404_825_1_11166 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2788) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2788 (ec60404_825_1_8603 z) (ec60404_825_1_11135 A z m)

@[reducible] noncomputable def ec60404_825_1_11167 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_2086) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) ec60404_825_1_2086 (ec60404_825_1_8489 z) (ec60404_825_1_11134 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11169 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_1877) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_1877 (ec60404_825_1_10455 z m) (ec60404_825_1_11049 z m)

@[reducible] noncomputable def ec60404_825_1_11175 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2213) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2213 (ec60404_825_1_9948 m) (ec60404_825_1_11116 z m)

@[reducible] noncomputable def ec60404_825_1_11176 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2383) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2383 (ec60404_825_1_9792 dk A z) (ec60404_825_1_11130 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11179 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_2122) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_2122 (ec60404_825_1_10009 z m) (ec60404_825_1_11118 z m)

@[reducible] noncomputable def ec60404_825_1_11182 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2343) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2343 (ec60404_825_1_8509 z) (ec60404_825_1_11147 A z m)

@[reducible] noncomputable def ec60404_825_1_11183 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_2156) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) ec60404_825_1_2156 (ec60404_825_1_10009 z m) (ec60404_825_1_11123 z m)

@[reducible] noncomputable def ec60404_825_1_11194 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_2162) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_2162 (ec60404_825_1_10009 z m) (ec60404_825_1_11107 z m)

@[reducible] noncomputable def ec60404_825_1_11196 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2382) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2382 (ec60404_825_1_10068 m) (ec60404_825_1_11119 A z m)

@[reducible] noncomputable def ec60404_825_1_11199 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908692400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_1870) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908692400) ec60404_825_1_1870 (ec60404_825_1_10588 z m) (ec60404_825_1_11035 z m)

@[reducible] noncomputable def ec60404_825_1_11200 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2207) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2207 (ec60404_825_1_9721 A z) (ec60404_825_1_11152 z m)

@[reducible] noncomputable def ec60404_825_1_11201 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2267) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2267 (ec60404_825_1_9721 A z) (ec60404_825_1_11148 z m)

@[reducible] noncomputable def ec60404_825_1_11202 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2191) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2191 (ec60404_825_1_9721 A z) (ec60404_825_1_11150 z m)

@[reducible] noncomputable def ec60404_825_1_11205 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2112) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_2112 (ec60404_825_1_2017 dk) (ec60404_825_1_11162 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11206 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2501) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2561 (ec60404_825_1_10068 m) (ec60404_825_1_11132 A z m)

@[reducible] noncomputable def ec60404_825_1_11207 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_2178) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_2178 (ec60404_825_1_8619 z) (ec60404_825_1_11163 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11208 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_2142) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) ec60404_825_1_2142 (ec60404_825_1_8608 z) (ec60404_825_1_11167 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11212 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2592) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2679 (ec60404_825_1_10068 m) (ec60404_825_1_11145 A z m)

@[reducible] noncomputable def ec60404_825_1_11214 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2592) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2679 (ec60404_825_1_8575 z) (ec60404_825_1_11206 A z m)

@[reducible] noncomputable def ec60404_825_1_11216 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_2144) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_2144 (ec60404_825_1_9777 m) (ec60404_825_1_11164 z m)

@[reducible] noncomputable def ec60404_825_1_11223 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2409) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2409 (ec60404_825_1_8509 z) (ec60404_825_1_11200 A z m)

@[reducible] noncomputable def ec60404_825_1_11224 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908692400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_1983) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908692400) ec60404_825_1_1983 (ec60404_825_1_8608 z) (ec60404_825_1_11199 z m)

@[reducible] noncomputable def ec60404_825_1_11225 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2472) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2472 (ec60404_825_1_8575 z) (ec60404_825_1_11196 A z m)

@[reducible] noncomputable def ec60404_825_1_11226 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2381) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2381 (ec60404_825_1_9792 dk A z) (ec60404_825_1_11175 z m)

@[reducible] noncomputable def ec60404_825_1_11227 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2311) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2311 (ec60404_825_1_8509 z) (ec60404_825_1_11202 A z m)

@[reducible] noncomputable def ec60404_825_1_11228 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2377) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2377 (ec60404_825_1_8509 z) (ec60404_825_1_11201 A z m)

@[reducible] noncomputable def ec60404_825_1_11229 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2429) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2429 (ec60404_825_1_9777 m) (ec60404_825_1_11176 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11230 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2862) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2862 (ec60404_825_1_9851 m) (ec60404_825_1_11166 A z m)

@[reducible] noncomputable def ec60404_825_1_11231 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2657) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2801 (ec60404_825_1_8575 z) (ec60404_825_1_11212 A z m)

@[reducible] noncomputable def ec60404_825_1_11233 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2442) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2442 (ec60404_825_1_9777 m) (ec60404_825_1_11182 A z m)

@[reducible] noncomputable def ec60404_825_1_11234 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2199) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_2199 (ec60404_825_1_8575 z) (ec60404_825_1_11205 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11235 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_1942) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_1942 (ec60404_825_1_10035 z m) (ec60404_825_1_11169 z m)

@[reducible] noncomputable def ec60404_825_1_11236 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2756) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2756 (ec60404_825_1_10158 z m) (ec60404_825_1_11159 A z m)

@[reducible] noncomputable def ec60404_825_1_11238 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2278) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2278 (ec60404_825_1_10068 m) (ec60404_825_1_11165 z m)

@[reducible] noncomputable def ec60404_825_1_11240 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_2260) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_2260 (ec60404_825_1_10013 z m) (ec60404_825_1_11194 z m)

@[reducible] noncomputable def ec60404_825_1_11242 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_2281) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) ec60404_825_1_2281 (ec60404_825_1_10013 z m) (ec60404_825_1_11183 z m)

@[reducible] noncomputable def ec60404_825_1_11244 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_2279) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_2279 (ec60404_825_1_10013 z m) (ec60404_825_1_11179 z m)

@[reducible] noncomputable def ec60404_825_1_11246 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2569) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2569 (ec60404_825_1_8603 z) (ec60404_825_1_11225 A z m)

@[reducible] noncomputable def ec60404_825_1_11247 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2405) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_2405 (ec60404_825_1_8489 z) (ec60404_825_1_11234 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11248 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2454) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2454 (ec60404_825_1_9777 m) (ec60404_825_1_11228 A z m)

@[reducible] noncomputable def ec60404_825_1_11249 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2478) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2478 (ec60404_825_1_9777 m) (ec60404_825_1_11223 A z m)

@[reducible] noncomputable def ec60404_825_1_11250 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2441) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2441 (ec60404_825_1_9777 m) (ec60404_825_1_11226 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11251 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2496) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2496 (ec60404_825_1_9777 m) (ec60404_825_1_11227 A z m)

@[reducible] noncomputable def ec60404_825_1_11252 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_2242) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_2242 (ec60404_825_1_10045 m) (ec60404_825_1_11207 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11253 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2657) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2801 (ec60404_825_1_10116 A m) (ec60404_825_1_11214 A z m)

@[reducible] noncomputable def ec60404_825_1_11254 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_2240) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) ec60404_825_1_2240 (ec60404_825_1_10045 m) (ec60404_825_1_11208 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11255 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2873) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2873 (ec60404_825_1_9790 m) (ec60404_825_1_11236 A z m)

@[reducible] noncomputable def ec60404_825_1_11257 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2550) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2550 (ec60404_825_1_9952 m) (ec60404_825_1_11229 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11258 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2762) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2883 (ec60404_825_1_10004 m) (ec60404_825_1_11231 A z m)

@[reducible] noncomputable def ec60404_825_1_11259 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2565) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2565 (ec60404_825_1_9952 m) (ec60404_825_1_11233 A z m)

@[reducible] noncomputable def ec60404_825_1_11260 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_2243) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_2243 (ec60404_825_1_10045 m) (ec60404_825_1_11216 z m)

@[reducible] noncomputable def ec60404_825_1_11261 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2505) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_2505 (ec60404_825_1_8608 z) (ec60404_825_1_11247 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11262 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2762) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_2883 (ec60404_825_1_313 A) (ec60404_825_1_11253 A z m)

@[reducible] noncomputable def ec60404_825_1_11263 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2723) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2723 (ec60404_825_1_9755 m) (ec60404_825_1_11246 A z m)

@[reducible] noncomputable def ec60404_825_1_11264 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2968) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_2968 (ec60404_825_1_10158 z m) (ec60404_825_1_11230 A z m)

@[reducible] noncomputable def ec60404_825_1_11269 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2020) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_2020 (ec60404_825_1_10069 m) (ec60404_825_1_11235 z m)

@[reducible] noncomputable def ec60404_825_1_11271 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_2365) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_2365 (ec60404_825_1_8595 z) (ec60404_825_1_11252 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11274 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2573) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2573 (ec60404_825_1_9952 m) (ec60404_825_1_11251 A z m)

@[reducible] noncomputable def ec60404_825_1_11275 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2596) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2596 (ec60404_825_1_9952 m) (ec60404_825_1_11248 A z m)

@[reducible] noncomputable def ec60404_825_1_11277 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2591) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2591 (ec60404_825_1_9952 m) (ec60404_825_1_11249 A z m)

@[reducible] noncomputable def ec60404_825_1_11279 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2899) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_10054 m (ec60404_825_1_11258 A z m)

@[reducible] noncomputable def ec60404_825_1_11280 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2554) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2554 (ec60404_825_1_10012 m) (ec60404_825_1_11250 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11281 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_2438) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_2438 ec60404_825_1_2193 (ec60404_825_1_11271 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11283 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2152) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_2152 (ec60404_825_1_8572 z) (ec60404_825_1_11269 z m)

@[reducible] noncomputable def ec60404_825_1_11284 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3006) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3006 (ec60404_825_1_9790 m) (ec60404_825_1_11264 A z m)

@[reducible] noncomputable def ec60404_825_1_11285 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_2332) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) ec60404_825_1_2332 (ec60404_825_1_10338 z m) (ec60404_825_1_11242 z m)

@[reducible] noncomputable def ec60404_825_1_11286 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2899) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_10054 m (ec60404_825_1_11262 A z m)

@[reducible] noncomputable def ec60404_825_1_11287 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2751) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2751 (ec60404_825_1_9851 m) (ec60404_825_1_11263 A z m)

@[reducible] noncomputable def ec60404_825_1_11288 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2928) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_8788 z (ec60404_825_1_11279 A z m)

@[reducible] noncomputable def ec60404_825_1_11289 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908692400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_2049) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908692400) ec60404_825_1_2049 (ec60404_825_1_10479 z m) (ec60404_825_1_11224 z m)

@[reducible] noncomputable def ec60404_825_1_11290 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2724) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2724 (ec60404_825_1_10952 A z m) (ec60404_825_1_11060 A z m)

@[reducible] noncomputable def ec60404_825_1_11291 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2662) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2662 (ec60404_825_1_10068 m) (ec60404_825_1_11257 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11292 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2398) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2398 (ec60404_825_1_10415 z m) (ec60404_825_1_11238 z m)

@[reducible] noncomputable def ec60404_825_1_11293 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2753) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2753 (ec60404_825_1_10952 A z m) (ec60404_825_1_11056 A z m)

@[reducible] noncomputable def ec60404_825_1_11294 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2599) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2599 (ec60404_825_1_10952 A z m) (ec60404_825_1_11057 A z m)

@[reducible] noncomputable def ec60404_825_1_11295 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_2357) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_2357 (ec60404_825_1_10430 z m) (ec60404_825_1_11244 z m)

@[reducible] noncomputable def ec60404_825_1_11296 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_2309) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) ec60404_825_1_2309 (ec60404_825_1_10246 z m) (ec60404_825_1_11254 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11297 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2689) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2689 (ec60404_825_1_10068 m) (ec60404_825_1_11259 A z m)

@[reducible] noncomputable def ec60404_825_1_11298 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2928) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_8788 z (ec60404_825_1_11286 A z m)

@[reducible] noncomputable def ec60404_825_1_11299 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_2344) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_2344 (ec60404_825_1_10430 z m) (ec60404_825_1_11240 z m)

@[reducible] noncomputable def ec60404_825_1_11304 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2947) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_2947 (ec60404_825_1_10275 z m) (ec60404_825_1_11255 A z m)

@[reducible] noncomputable def ec60404_825_1_11313 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_2392) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_2392 (ec60404_825_1_10246 z m) (ec60404_825_1_11260 z m)

@[reducible] noncomputable def ec60404_825_1_11328 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2797) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2797 (ec60404_825_1_8890 z) (ec60404_825_1_11291 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11337 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908692400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_2153) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908692400) ec60404_825_1_2153 (ec60404_825_1_9777 m) (ec60404_825_1_11289 z m)

@[reducible] noncomputable def ec60404_825_1_11338 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2826) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2826 (ec60404_825_1_10952 A z m) (ec60404_825_1_11089 A z m)

@[reducible] noncomputable def ec60404_825_1_11339 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2699) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2699 (ec60404_825_1_9952 m) (ec60404_825_1_11280 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11340 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3088) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3088 (ec60404_825_1_9806 m) (ec60404_825_1_11284 A z m)

@[reducible] noncomputable def ec60404_825_1_11341 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2799) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2799 (ec60404_825_1_8575 z) (ec60404_825_1_11297 A z m)

@[reducible] noncomputable def ec60404_825_1_11342 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2702) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2702 (ec60404_825_1_10068 m) (ec60404_825_1_11275 A z m)

@[reducible] noncomputable def ec60404_825_1_11343 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2720) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2720 (ec60404_825_1_10068 m) (ec60404_825_1_11274 A z m)

@[reducible] noncomputable def ec60404_825_1_11344 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2691) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2691 (ec60404_825_1_10068 m) (ec60404_825_1_11277 A z m)

@[reducible] noncomputable def ec60404_825_1_11347 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2768) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2768 (ec60404_825_1_9851 m) (ec60404_825_1_11290 A z m)

@[reducible] noncomputable def ec60404_825_1_11348 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2600) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_2600 (ec60404_825_1_10425 dk z m) (ec60404_825_1_11261 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11349 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2853) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2853 (ec60404_825_1_9851 m) (ec60404_825_1_11293 A z m)

@[reducible] noncomputable def ec60404_825_1_11350 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2676) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2676 (ec60404_825_1_9851 m) (ec60404_825_1_11294 A z m)

@[reducible] noncomputable def ec60404_825_1_11367 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_2559) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_2559 (ec60404_825_1_10246 z m) (ec60404_825_1_11281 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11368 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3014) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_10351 z m (ec60404_825_1_11288 A z m)

@[reducible] noncomputable def ec60404_825_1_11369 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2849) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2849 (ec60404_825_1_10158 z m) (ec60404_825_1_11287 A z m)

@[reducible] noncomputable def ec60404_825_1_11371 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2759) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2759 (ec60404_825_1_8575 z) (ec60404_825_1_11344 A z m)

@[reducible] noncomputable def ec60404_825_1_11373 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2803) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2803 (ec60404_825_1_8575 z) (ec60404_825_1_11343 A z m)

@[reducible] noncomputable def ec60404_825_1_11376 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2830) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2830 (ec60404_825_1_9755 m) (ec60404_825_1_11341 A z m)

@[reducible] noncomputable def ec60404_825_1_11377 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2802) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2802 (ec60404_825_1_8575 z) (ec60404_825_1_11342 A z m)

@[reducible] noncomputable def ec60404_825_1_11379 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2706) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_2706 ec60404_825_1_269 (ec60404_825_1_11348 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11383 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3024) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3024 (ec60404_825_1_10045 m) (ec60404_825_1_11304 A z m)

@[reducible] noncomputable def ec60404_825_1_11387 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2493) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2493 (ec60404_825_1_10244 z m) (ec60404_825_1_11292 z m)

@[reducible] noncomputable def ec60404_825_1_11390 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3128) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_8680 z (ec60404_825_1_11368 A z m)

@[reducible] noncomputable def ec60404_825_1_11392 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3014) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_10351 z m (ec60404_825_1_11298 A z m)

@[reducible] noncomputable def ec60404_825_1_11399 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2919) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2919 (ec60404_825_1_9851 m) (ec60404_825_1_11338 A z m)

@[reducible] noncomputable def ec60404_825_1_11415 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_2487) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_2487 (ec60404_825_1_10158 z m) (ec60404_825_1_11313 z m)

@[reducible] noncomputable def ec60404_825_1_11419 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3128) :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_8680 z (ec60404_825_1_11392 A z m)

@[reducible] noncomputable def ec60404_825_1_11425 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2198) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_2198 (ec60404_825_1_10445 z m) (ec60404_825_1_11283 z m)

@[reducible] noncomputable def ec60404_825_1_11426 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_2444) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_2444 (ec60404_825_1_10338 z m) (ec60404_825_1_11299 z m)

@[reducible] noncomputable def ec60404_825_1_11430 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_2459) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_2459 (ec60404_825_1_10338 z m) (ec60404_825_1_11295 z m)

@[reducible] noncomputable def ec60404_825_1_11435 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2878) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2878 (ec60404_825_1_8603 z) (ec60404_825_1_11373 A z m)

@[reducible] noncomputable def ec60404_825_1_11439 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2897) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2897 (ec60404_825_1_8603 z) (ec60404_825_1_11377 A z m)

@[reducible] noncomputable def ec60404_825_1_11441 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2786) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2786 (ec60404_825_1_10068 m) (ec60404_825_1_11339 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11442 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2875) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2875 (ec60404_825_1_8603 z) (ec60404_825_1_11371 A z m)

@[reducible] noncomputable def ec60404_825_1_11447 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2852) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2852 (ec60404_825_1_10246 z m) (ec60404_825_1_11328 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11449 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2951) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_2951 (ec60404_825_1_9790 m) (ec60404_825_1_11369 A z m)

@[reducible] noncomputable def ec60404_825_1_11475 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3161) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3161 (ec60404_825_1_10275 z m) (ec60404_825_1_11340 A z m)

@[reducible] noncomputable def ec60404_825_1_11494 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2939) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_2939 (ec60404_825_1_9851 m) (ec60404_825_1_11376 A z m)

@[reducible] noncomputable def ec60404_825_1_11510 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2915) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_2915 (ec60404_825_1_9755 m) (ec60404_825_1_11435 A z m)

@[reducible] noncomputable def ec60404_825_1_11511 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2805) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_2805 (ec60404_825_1_10045 m) (ec60404_825_1_11379 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11512 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2931) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_2931 (ec60404_825_1_9755 m) (ec60404_825_1_11439 A z m)

@[reducible] noncomputable def ec60404_825_1_11513 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2587) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2587 (ec60404_825_1_9993 z m) (ec60404_825_1_11387 z m)

@[reducible] noncomputable def ec60404_825_1_11514 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2937) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_2937 (ec60404_825_1_9755 m) (ec60404_825_1_11442 A z m)

@[reducible] noncomputable def ec60404_825_1_11519 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3083) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3083 (ec60404_825_1_10148 z m) (ec60404_825_1_11383 A z m)

@[reducible] noncomputable def ec60404_825_1_11520 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3047) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3047 (ec60404_825_1_9790 m) (ec60404_825_1_11494 A z m)

@[reducible] noncomputable def ec60404_825_1_11521 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2859) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_2859 ec60404_825_1_271 (ec60404_825_1_11511 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11522 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2938) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2938 (ec60404_825_1_9965 m) (ec60404_825_1_11447 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11526 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2851) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2851 (ec60404_825_1_10244 z m) (ec60404_825_1_11441 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11527 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3266) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3266 (ec60404_825_1_10045 m) (ec60404_825_1_11475 A z m)

@[reducible] noncomputable def ec60404_825_1_11528 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3055) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3055 (ec60404_825_1_9851 m) (ec60404_825_1_11510 A z m)

@[reducible] noncomputable def ec60404_825_1_11529 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3038) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3038 (ec60404_825_1_9851 m) (ec60404_825_1_11512 A z m)

@[reducible] noncomputable def ec60404_825_1_11530 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3056) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3056 (ec60404_825_1_10275 z m) (ec60404_825_1_11449 A z m)

@[reducible] noncomputable def ec60404_825_1_11531 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3044) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3044 (ec60404_825_1_9851 m) (ec60404_825_1_11514 A z m)

@[reducible] noncomputable def ec60404_825_1_11532 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2345) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_2345 (ec60404_825_1_10416 z m) (ec60404_825_1_11425 z m)

@[reducible] noncomputable def ec60404_825_1_11533 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3082) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3082 (ec60404_825_1_9806 m) (ec60404_825_1_11520 A z m)

@[reducible] noncomputable def ec60404_825_1_11534 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3303) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3303 (ec60404_825_1_8641 z) (ec60404_825_1_11527 A z m)

@[reducible] noncomputable def ec60404_825_1_11535 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2678) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2678 (ec60404_825_1_10158 z m) (ec60404_825_1_11513 z m)

@[reducible] noncomputable def ec60404_825_1_11536 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3181) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3181 (ec60404_825_1_10031 z m) (ec60404_825_1_11519 A z m)

@[reducible] noncomputable def ec60404_825_1_11539 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2996) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_2996 (ec60404_825_1_10189 z m) (ec60404_825_1_11522 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11541 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2969) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_2969 (ec60404_825_1_9993 z m) (ec60404_825_1_11526 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11545 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3084) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3084 (ec60404_825_1_10045 m) (ec60404_825_1_11530 A z m)

@[reducible] noncomputable def ec60404_825_1_11546 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3091) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3091 (ec60404_825_1_10158 z m) (ec60404_825_1_11529 A z m)

@[reducible] noncomputable def ec60404_825_1_11547 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3199) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3199 (ec60404_825_1_9954 m) (ec60404_825_1_11533 A z m)

@[reducible] noncomputable def ec60404_825_1_11548 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3106) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3106 (ec60404_825_1_10158 z m) (ec60404_825_1_11528 A z m)

@[reducible] noncomputable def ec60404_825_1_11550 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3092) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3092 (ec60404_825_1_10158 z m) (ec60404_825_1_11531 A z m)

@[reducible] noncomputable def ec60404_825_1_11554 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3135) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3135 (ec60404_825_1_8601 z) (ec60404_825_1_11539 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11555 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2808) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2808 (ec60404_825_1_10005 m) (ec60404_825_1_11535 z m)

@[reducible] noncomputable def ec60404_825_1_11556 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3362) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3362 (ec60404_825_1_10013 z m) (ec60404_825_1_11534 A z m)

@[reducible] noncomputable def ec60404_825_1_11559 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3262) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3262 ec60404_825_1_2193 (ec60404_825_1_11547 A z m)

@[reducible] noncomputable def ec60404_825_1_11561 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_2914) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_2914 (ec60404_825_1_10500 dk z m) (ec60404_825_1_11521 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11562 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3276) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3276 (ec60404_825_1_10144 z m) (ec60404_825_1_11536 A z m)

@[reducible] noncomputable def ec60404_825_1_11563 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2885) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2885 (ec60404_825_1_10925 A z m) (ec60404_825_1_11347 A z m)

@[reducible] noncomputable def ec60404_825_1_11565 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2936) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2936 (ec60404_825_1_10925 A z m) (ec60404_825_1_11349 A z m)

@[reducible] noncomputable def ec60404_825_1_11566 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2787) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2787 (ec60404_825_1_10925 A z m) (ec60404_825_1_11350 A z m)

@[reducible] noncomputable def ec60404_825_1_11568 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3183) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3183 (ec60404_825_1_9790 m) (ec60404_825_1_11550 A z m)

@[reducible] noncomputable def ec60404_825_1_11569 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3164) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3164 (ec60404_825_1_9790 m) (ec60404_825_1_11546 A z m)

@[reducible] noncomputable def ec60404_825_1_11570 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3160) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3160 (ec60404_825_1_9790 m) (ec60404_825_1_11548 A z m)

@[reducible] noncomputable def ec60404_825_1_11571 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_3027) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_3027 (ec60404_825_1_8650 z) (ec60404_825_1_11561 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11572 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3307) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3307 (ec60404_825_1_8641 z) (ec60404_825_1_11562 A z m)

@[reducible] noncomputable def ec60404_825_1_11573 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_3009) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_3009 (ec60404_825_1_10233 z m) (ec60404_825_1_11541 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11575 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3201) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3201 (ec60404_825_1_9921 A m) (ec60404_825_1_11554 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11578 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3338) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3338 (ec60404_825_1_9839 m) (ec60404_825_1_11559 A z m)

@[reducible] noncomputable def ec60404_825_1_11579 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_3004) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_3004 (ec60404_825_1_10925 A z m) (ec60404_825_1_11399 A z m)

@[reducible] noncomputable def ec60404_825_1_11581 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_3125) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_3125 (ec60404_825_1_8587 z) (ec60404_825_1_11571 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11582 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3191) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3191 (ec60404_825_1_10333 z m) (ec60404_825_1_11545 A z m)

@[reducible] noncomputable def ec60404_825_1_11583 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3231) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3231 (ec60404_825_1_8795 z) (ec60404_825_1_11575 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11585 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2510) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_2510 (ec60404_825_1_10710 z m) (ec60404_825_1_11532 z m)

@[reducible] noncomputable def ec60404_825_1_11586 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2945) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2945 (ec60404_825_1_10158 z m) (ec60404_825_1_11563 A z m)

@[reducible] noncomputable def ec60404_825_1_11587 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2827) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2827 (ec60404_825_1_10158 z m) (ec60404_825_1_11566 A z m)

@[reducible] noncomputable def ec60404_825_1_11588 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3399) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3399 (ec60404_825_1_10013 z m) (ec60404_825_1_11572 A z m)

@[reducible] noncomputable def ec60404_825_1_11589 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3237) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3237 (ec60404_825_1_8641 z) (ec60404_825_1_11582 A z m)

@[reducible] noncomputable def ec60404_825_1_11590 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3443) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3443 (ec60404_825_1_10430 z m) (ec60404_825_1_11556 A z m)

@[reducible] noncomputable def ec60404_825_1_11591 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2893) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2893 (ec60404_825_1_10440 z m) (ec60404_825_1_11555 z m)

@[reducible] noncomputable def ec60404_825_1_11592 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_3096) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_3096 (ec60404_825_1_10036 z m) (ec60404_825_1_11573 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11593 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3244) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3244 (ec60404_825_1_10275 z m) (ec60404_825_1_11569 A z m)

@[reducible] noncomputable def ec60404_825_1_11594 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3271) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3271 (ec60404_825_1_10275 z m) (ec60404_825_1_11570 A z m)

@[reducible] noncomputable def ec60404_825_1_11595 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3240) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3240 (ec60404_825_1_10275 z m) (ec60404_825_1_11568 A z m)

@[reducible] noncomputable def ec60404_825_1_11596 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3314) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3314 (ec60404_825_1_8575 z) (ec60404_825_1_11583 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11597 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3397) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3397 (ec60404_825_1_10004 m) (ec60404_825_1_11578 A z m)

@[reducible] noncomputable def ec60404_825_1_11600 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2605) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_2605 (ec60404_825_1_8614 z) (ec60404_825_1_11585 z m)

@[reducible] noncomputable def ec60404_825_1_11602 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3462) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_3462 (ec60404_825_1_8523 z) (ec60404_825_1_11588 A z m)

@[reducible] noncomputable def ec60404_825_1_11606 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_3187) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_3187 (ec60404_825_1_10246 z m) (ec60404_825_1_11581 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11612 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2683) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_2683 (ec60404_825_1_8597 z) (ec60404_825_1_11600 z m)

@[reducible] noncomputable def ec60404_825_1_11618 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2930) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_2930 (ec60404_825_1_9851 m) (ec60404_825_1_11591 z m)

@[reducible] noncomputable def ec60404_825_1_11621 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3339) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3339 (ec60404_825_1_10013 z m) (ec60404_825_1_11589 A z m)

@[reducible] noncomputable def ec60404_825_1_11630 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3295) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3295 (ec60404_825_1_10045 m) (ec60404_825_1_11594 A z m)

@[reducible] noncomputable def ec60404_825_1_11632 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3316) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3316 (ec60404_825_1_10045 m) (ec60404_825_1_11593 A z m)

@[reducible] noncomputable def ec60404_825_1_11635 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3323) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3323 (ec60404_825_1_10045 m) (ec60404_825_1_11595 A z m)

@[reducible] noncomputable def ec60404_825_1_11640 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3385) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3385 (ec60404_825_1_10045 m) (ec60404_825_1_11596 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11642 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2789) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_2789 (ec60404_825_1_8628 z) (ec60404_825_1_11612 z m)

@[reducible] noncomputable def ec60404_825_1_11649 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3468) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3468 (ec60404_825_1_10333 z m) (ec60404_825_1_11597 A z m)

@[reducible] noncomputable def ec60404_825_1_11650 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3433) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3433 (ec60404_825_1_8935 z) (ec60404_825_1_11640 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11651 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2839) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_2839 ec60404_825_1_267 (ec60404_825_1_11642 z m)

@[reducible] noncomputable def ec60404_825_1_11654 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_3028) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_3028 (ec60404_825_1_10045 m) (ec60404_825_1_11618 z m)

@[reducible] noncomputable def ec60404_825_1_11656 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_2929) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_2929 ec60404_825_1_253 (ec60404_825_1_11651 z m)

@[reducible] noncomputable def ec60404_825_1_11657 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3521) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3521 (ec60404_825_1_8641 z) (ec60404_825_1_11649 A z m)

@[reducible] noncomputable def ec60404_825_1_11658 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_3010) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_3010 (ec60404_825_1_10867 z m) (ec60404_825_1_11565 A z m)

@[reducible] noncomputable def ec60404_825_1_11659 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3402) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3402 (ec60404_825_1_10234 z m) (ec60404_825_1_11621 A z m)

@[reducible] noncomputable def ec60404_825_1_11660 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3488) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3488 (ec60404_825_1_10588 z m) (ec60404_825_1_11590 A z m)

@[reducible] noncomputable def ec60404_825_1_11661 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3491) :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_3491 (ec60404_825_1_8587 z) (ec60404_825_1_11650 dk A z m)

@[reducible] noncomputable def ec60404_825_1_11665 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_3094) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_3094 (ec60404_825_1_8483 z) (ec60404_825_1_11654 z m)

@[reducible] noncomputable def ec60404_825_1_11671 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_3011) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_3011 ec60404_825_1_270 (ec60404_825_1_11656 z m)

@[reducible] noncomputable def ec60404_825_1_11675 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3373) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3373 (ec60404_825_1_10333 z m) (ec60404_825_1_11632 A z m)

@[reducible] noncomputable def ec60404_825_1_11679 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3405) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3405 (ec60404_825_1_10333 z m) (ec60404_825_1_11635 A z m)

@[reducible] noncomputable def ec60404_825_1_11684 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3403) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3403 (ec60404_825_1_10333 z m) (ec60404_825_1_11630 A z m)

@[reducible] noncomputable def ec60404_825_1_11688 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_3105) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_3105 (ec60404_825_1_10867 z m) (ec60404_825_1_11579 A z m)

@[reducible] noncomputable def ec60404_825_1_11689 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_3198) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_3198 (ec60404_825_1_8587 z) (ec60404_825_1_11665 z m)

@[reducible] noncomputable def ec60404_825_1_11692 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3452) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3452 (ec60404_825_1_8641 z) (ec60404_825_1_11675 A z m)

@[reducible] noncomputable def ec60404_825_1_11693 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3422) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3422 (ec60404_825_1_8641 z) (ec60404_825_1_11679 A z m)

@[reducible] noncomputable def ec60404_825_1_11694 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3430) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3430 (ec60404_825_1_8641 z) (ec60404_825_1_11684 A z m)

@[reducible] noncomputable def ec60404_825_1_11695 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_3104) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_3104 (ec60404_825_1_9925 A m) (ec60404_825_1_11658 A z m)

@[reducible] noncomputable def ec60404_825_1_11698 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2926) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2926 (ec60404_825_1_10867 z m) (ec60404_825_1_11587 A z m)

@[reducible] noncomputable def ec60404_825_1_11699 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_3049) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_3049 (ec60404_825_1_10867 z m) (ec60404_825_1_11586 A z m)

@[reducible] noncomputable def ec60404_825_1_11701 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3548) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3548 (ec60404_825_1_10234 z m) (ec60404_825_1_11657 A z m)

@[reducible] noncomputable def ec60404_825_1_11702 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_3173) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_3173 (ec60404_825_1_9925 A m) (ec60404_825_1_11688 A z m)

@[reducible] noncomputable def ec60404_825_1_11703 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_3177) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_3177 (ec60404_825_1_9790 m) (ec60404_825_1_11695 A z m)

@[reducible] noncomputable def ec60404_825_1_11705 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3431) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3431 (ec60404_825_1_10430 z m) (ec60404_825_1_11659 A z m)

@[reducible] noncomputable def ec60404_825_1_11706 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3610) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_3610 (ec60404_825_1_8523 z) (ec60404_825_1_11701 A z m)

@[reducible] noncomputable def ec60404_825_1_11707 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3553) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3553 (ec60404_825_1_10479 z m) (ec60404_825_1_11660 A z m)

@[reducible] noncomputable def ec60404_825_1_11709 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3486) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3486 (ec60404_825_1_10013 z m) (ec60404_825_1_11693 A z m)

@[reducible] noncomputable def ec60404_825_1_11710 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3527) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3527 (ec60404_825_1_10013 z m) (ec60404_825_1_11694 A z m)

@[reducible] noncomputable def ec60404_825_1_11711 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_3236) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_3236 (ec60404_825_1_10147 z m) (ec60404_825_1_11689 z m)

@[reducible] noncomputable def ec60404_825_1_11712 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3495) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3495 (ec60404_825_1_10013 z m) (ec60404_825_1_11692 A z m)

@[reducible] noncomputable def ec60404_825_1_11713 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2995) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2995 (ec60404_825_1_9925 A m) (ec60404_825_1_11698 A z m)

@[reducible] noncomputable def ec60404_825_1_11715 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_3100) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_3100 (ec60404_825_1_10439 z m) (ec60404_825_1_11671 z m)

@[reducible] noncomputable def ec60404_825_1_11716 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_3095) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_3095 (ec60404_825_1_9925 A m) (ec60404_825_1_11699 A z m)

end OAI.NumberTheory.Transcendence.Exponential.ME
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_DiskSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interfaces for disk theorems

* `HasOpenLift`: ordering exposed stubs for substitution
* `SparseGenus`: sparse minors from low rank
* `HasPanelCert`: locally certifiable disk/terminals

-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

class SparseGenus : Prop where
  sparse {V : Type} [Finite V] {G : Map V} {k : ℕ} :
    G.Limited k → G.Sparse k

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

def key (n : Fin M) (t : Option (Fin b)) (p : Port) : Fin (8*M) :=
  ⟨4*n.val + p.val + (if mark t p = none then 4*M else 0), by
    have : p.val < 4 := p.isLt; split <;> omega⟩

def runs (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name) :
    Runs (Dart V) (8*M) b where
  perm := face G
  mark d := mark (t d.1) d.2
  key d := key (name d.1) (t d.1) d.2
  inj := by
    rintro ⟨v,p⟩ ⟨w,q⟩ e
    have h := congrArg Fin.val e
    simp only [key] at h
    have : p.val < 4 := p.isLt
    have : q.val < 4 := q.isLt
    obtain ⟨h₁,h₂⟩ : name v = name w ∧ p.val = q.val := by split_ifs at h <;> omega
    exact Prod.ext (hi h₁) (Fin.ext h₂)
  priority := by
    intro d e hd he
    rw [Fin.le_def]
    simp [key,hd,he]
    have : d.2.val < 4 := d.2.isLt; omega


section Criterion

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
local notation "R" => runs G t name hi

theorem mark_eq (v : V) (p : Port) (i : Fin b) :
    (R).mark (v,p) = some i ↔ p = 0 ∧ t v = some i := by
  simp [runs,mark]

theorem each_iff (i : Fin b) :
    (∃! d, (R).mark d = some i) ↔ ∃! v, t v = some i := by
  simp [ExistsUnique, mark_eq]

theorem criterion [NeZero b] [Fintype V] (hr : ∃! v, t v = some 0) (conn : G.Preconn) :
    G.Panel t ↔
      (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧
      CountEq G R ∧ (R).Ordered := by
  have aux (each : ∀ i, ∃! v, t v = some i)
      (stub : ∀ v, t v ≠ none → G.flip (v,0) = (v,0))
      (f : Fin b → V) (hf : ∀ i, t (f i) = some i) :
      G.Disk (List.ofFn fun i => (f i,0)) ↔ CountEq G R ∧ (R).Ordered := by
    have inj : Injective f :=
      fun i j e => Option.some.inj (by rw [← hf i, ← hf j, e])
    let n : Net V b := {
      g := G, conn := conn
      t i := (f i,0)
      inj := fun _ _ e => inj (congrArg Prod.fst e)
      fixed i := stub _ (by simp [hf])
    }
    apply n.criterion_runs R rfl
    rintro ⟨v,p⟩ i
    rw [mark_eq]
    change _ ↔ (v,p) = (f i,(0 : Port))
    rw [Prod.mk.injEq]
    exact ⟨fun ⟨h,k⟩ => ⟨(each i).unique k (hf i),h⟩, by rintro ⟨rfl,rfl⟩; exact ⟨rfl,hf i⟩⟩
  constructor
  · intro h
    exact ⟨h.stub, (aux h.each h.stub _ h.terminal_root).mp h.disk⟩
  · rintro ⟨stub,num,ord⟩
    have each (i) : ∃! v, t v = some i :=
      (each_iff G t name hi i).mp (ord.each ((each_iff ..).mpr hr) i)
    exact ⟨conn, each, stub, fun f hf => (aux each stub f hf).mpr ⟨num,ord⟩⟩

end Criterion

theorem count_le (P : Port → Prop) : count P ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p := P))

theorem sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun p => P (v,p)) = Nat.card (Subtype P) := by
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]

def code (d : Dart (Data M b)) := key d.1.2.1 d.1.1 d.2

def Generate (e : Env (Data M b)) :=
  ∀ p, Runs.Check (code (e.self,p)) (mark e.self.1 p) (e.self.2.2 p) (nextLabel e p)

def left (e : Env (Data M b)) :=
  count (fun p => (e.self.2.2 p).1 = code (e.self,p)) + 1

def right (e : Env (Data M b)) :=
  count fun p => mark e.self.1 p ≠ none ∨ code (e.self,p) < code (e.nbr p)

def Verify [NeZero b] (e : Env (Data M b)) :=
  (e.self.1 ≠ none → code (e.nbr 0) = code (e.self,0)) ∧
  (∀ p i, mark e.self.1 p = some i → (nextLabel e p).2.2 = some (i+1))

section Data

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)

def view (c : V → Tags M b) (v : V) : Env (Data M b) :=
  G.env (fun x => (t x,name x,c x)) v

variable (hi : Injective name)
local notation "R" => runs G t name hi
local notation "E" => view G t name

include hi

theorem generate_iff (c : V → Tags M b) :
    (∀ v, Generate (E c v)) ↔ c = fun v p => (R).label (v,p) := by
  constructor
  · intro h
    exact funext fun v => funext fun p =>
      congrFun ((R).unique (fun d => c d.1 d.2) (fun d => h d.1 d.2)) (v,p)
  · rintro rfl v p; exact (R).valid (v,p)

theorem gen_unique : ∃! c, ∀ v, Generate (E c v) := by
  simp [generate_iff G t name hi]

theorem verify [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0) (conn : G.Preconn)
    (c : V → Tags M b) (hc : ∀ v, Generate (E c v)) :
    G.Panel t ↔
      (∀ v, Verify (E c v)) ∧
      ∑ v, left (E c v) = ∑ v, right (E c v) + 1 := by
  obtain rfl := (generate_iff G t name hi _).mp hc
  let e := E (fun v p => (R).label (v,p))
  have test :
      (∀ v, Verify (e v)) ↔
        (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ (R).Ordered := by
    constructor
    · intro h
      exact ⟨fun v hv => (R).inj ((h v).1 hv), fun d => (h d.1).2 d.2⟩
    · rintro ⟨hs,ho⟩ v
      exact ⟨fun hv => congrArg (R).key (hs v hv), fun p => ho (v,p)⟩
  have cnt : (∑ v, left (e v) = ∑ v, right (e v) + 1) ↔ CountEq G R := by
    rw [CountEq, ← sum_count, ← sum_count]
    have L (v) : left (e v) = count (fun p => (R).root (v,p) = (v,p)) + 1 := by
      simp_rw [← (R).at_root]
      rfl
    simp only [L, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    rfl
  rw [criterion G t name hi hr conn, test, cnt]
  tauto

end Data

variable (N : NameScheme M) (S : SumScheme M 5)

abbrev alphabet (b : ℕ) := N.alphabet × Tags M b × S.alphabet × S.alphabet

set_option exponentiation.threshold 1100 in
theorem card : Nat.card (alphabet N S b) ≤ (M+b+2)^1000 := by
  simp only [alphabet, Tags, Runs.Label, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    show Nat.card (Option (Fin b)) = b+1 by simp [Nat.card_eq_fintype_card], Port]
  let u := M+b+2
  have hu : 2 ≤ u := by omega
  have h8 : 8*u ≤ u^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (show 2^3 ≤ _ from Nat.pow_le_pow_left hu _)
  have hM : 8*M ≤ u^4 := by omega
  have hb : b+1 ≤ u^1 := by rw [pow_one]; omega
  have hN := N.card.trans (Nat.pow_le_pow_left (show M+2 ≤ u by omega) _)
  have hS := S.card.trans (Nat.pow_le_pow_left (show M+5+2 ≤ u^4 by omega) _)
  apply (Nat.mul_le_mul hN (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul hM (Nat.mul_le_mul hM hb)) 4)
    (Nat.mul_le_mul hS hS))).trans
  simp only [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

variable [NeZero b]

local notation "Local" => Env (Option (Fin b) × alphabet N S b)

def project (e : Local) : Env (Data M b) :=
  e.map fun x => (x.1,N.name x.2.1,x.2.2.1)

structure Fill (e : Local) : Prop where
  names : N.test (e.map fun x => x.2.1) (root e.self.1)
  tags : Generate (project N S e)
  lhs : S.test (e.map fun x => x.2.2.2.1) (root e.self.1) (left (project N S e))
  rhs : S.test (e.map fun x => x.2.2.2.2) (root e.self.1) (right (project N S e))

def Accept (e : Local) :=
  Verify (project N S e) ∧
  S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1

section Proof

variable [Fintype V] (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)

def loc (c : V → alphabet N S b) (v : V) : Local :=
  G.env (fun x => (t x,c x)) v

include hr

local notation "L" => loc N S G t

theorem fill_unique (hm : Nat.card V ≤ M) (conn : G.Preconn) :
    ∃! c, ∀ v, Fill N S (L c v) := by
  have hu := root_unique t hr
  obtain ⟨n, hn, un⟩ := N.valid G _ hm hu conn
  let name := N.name ∘ n
  have hi : Injective name := (N.sound G _ hu n hn).2.1
  obtain ⟨p, hp, up⟩ := gen_unique G t name hi
  let e := view G t name p
  obtain ⟨a, ha, ua⟩ := S.valid G _ hm hu conn (left ∘ e)
    (fun _ => Nat.succ_le_succ (count_le _))
  obtain ⟨b', hb, ub⟩ := S.valid G _ hm hu conn (right ∘ e)
    (fun _ => (count_le _).trans (by decide))
  refine ⟨fun v => (n v,p v,a v,b' v), fun v => ⟨hn v,hp v,ha v,hb v⟩, ?_⟩
  intro c hc
  have hn' : (fun v => (c v).1) = n := un _ fun v => (hc v).names
  subst n
  have hp' : (fun v => (c v).2.1) = p := up _ fun v => (hc v).tags
  subst p
  have ha' : (fun v => (c v).2.2.1) = a := ua _ fun v => (hc v).lhs
  have hb' : (fun v => (c v).2.2.2) = b' := ub _ fun v => (hc v).rhs
  rw [← ha', ← hb']

theorem fill_sound (c : V → alphabet N S b) (hc : ∀ v, Fill N S (L c v)) :
    (G.Panel t ↔ ∀ v, Accept N S (L c v)) ∧
    Injective (fun v => N.name (c v).1) ∧ Nat.card V ≤ M := by
  have hu := root_unique t hr
  obtain ⟨conn,hi,hm⟩ := N.sound G _ hu (fun v => (c v).1) (fun v => (hc v).names)
  refine ⟨?_,hi,hm⟩
  let name v := N.name (c v).1
  let p v := (c v).2.1
  let e := view G t name p
  have ha := S.sound G _ hu (left ∘ e) (fun v => (c v).2.2.1) (fun v => (hc v).lhs)
  have hb := S.sound G _ hu (right ∘ e) (fun v => (c v).2.2.2) (fun v => (hc v).rhs)
  rw [verify G t name hi hr conn p (fun v => (hc v).tags)]
  change _ ↔ ∀ v, Verify (e v) ∧ S.total (c v).2.2.1 = S.total (c v).2.2.2 + 1
  have : Nonempty V := ⟨hr.exists.choose⟩
  simp only [ha,hb,comp_apply,forall_and,forall_const]
  rfl

end Proof

def cert : PanelCert M b where
  alphabet := alphabet N S b
  finite := inferInstance
  card := card N S
  name x := N.name x.1
  test e := Fill N S e ∧ Accept N S e
  valid := by
    intro V _ G t hm h
    let := Fintype.ofFinite V
    obtain ⟨c,hc,u⟩ := fill_unique N S G t (h.each 0) hm h.preconn
    have k := (fill_sound N S G t (h.each 0) c hc).1.mp h
    exact ⟨c, fun v => ⟨hc v,k v⟩, fun q hq => u q (fun v => (hq v).1)⟩
  sound := by
    intro V _ G t hr c hc
    let := Fintype.ofFinite V
    obtain ⟨h,k⟩ := fill_sound N S G t hr c (fun v => (hc v).1)
    exact ⟨h.mpr (fun v => (hc v).2), k⟩
  rooted := by
    intro V _ G t c hc v
    have := N.rooted G (root ∘ t) (fun w => (c w).1) (fun w => (hc w).1.names) v
    simpa [root] using this

end PanelChecker

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_HostVerify
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

variable {s}

/-! ## Complexity of the local check -/

section
variable (s) (w : ℕ)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono (by
      rw [pow_qh]
      exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 3) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap
    (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true
    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queue_depth s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_pow s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s))
    (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000) (nat_lit 0) (nat_lit 15)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat
    (nat_lit 40)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem length_ok : 2 * (stateCodec s).len < s.n := by
  exact (@Nat.lt_of_le_of_lt (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec s))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.len_le (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec s) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_state s (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))) (@Nat.lt_of_lt_of_le (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))

end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega

def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩

def middle (s : Scale) : Fin s.n :=
  ⟨(stateCodec s).len, by have := length_ok s; omega⟩

/-! ## Global cable compatibility -/

def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {A : Starter s} (E : Stage A)

/-! ## Reading fields off terminal records -/

variable {n : Index s}

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

/-! ## Checking the knitting, on padded colors -/

def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)

abbrev Balanced := Bal (E.socket ∘ E.tile)

variable {V : Type} [Fintype V]

/-! ## Combining local checks -/

def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)

def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PhaseBOutput
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are
global. The root count check is local to a key. All remaining checks
are local to a worker, i.e. key and packet count.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution in each valid worker fiber
(`localize`, using `Rows`).

The second half checks fast local description of this smaller soup;
we finally deduce phase B.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ### Row statistics -/

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

variable (p : A.Profile) (v : Jobs.Choices E.State p)

/-! ### The soup -/

attribute [local instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.colorFinite
def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0

/-- The output rows are the decorated kit records.

Charge components:
* packets posted into the original public coordinates;
* grammar acceptance plus one volume coordinate, with constant offsets supplied
  at the exterior;
* key uniqueness via root count (threshold 1);
* per-worker check charges from `Rows` (threshold zero).

The output exponent adds the packet contribution to the kit fee exponent. -/
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2

def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat

/-! ### Validity of an aggregate -/

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

/-! ### Gate fees -/

/-! ### Local checks -/

/-! ### Exterior charges -/

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorProgress
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {G : Map V} {n p : V → I}

variable [Fintype I]

variable {f : I → I} {Q : ℕ}

theorem Step.led (h : Step G p Q f) (hp : Led G n p) :
    Led G n (fun v => f (p v)) := by
  constructor
  · intro i
    let t (v) := f (p v) = i
    have toCenter (x : Subtype t) : ∃ y : Subtype t,
        (G.induce t).Reach x y ∧ p y = i := by
      by_cases hx : f (p x) = p x
      · exact ⟨x, .refl _, hx.symm.trans x.property⟩
      obtain ⟨d, hd, _, hd'⟩ := h.dart hx
      let z : Subtype t := ⟨d.1, (congrArg f hd).trans x.property⟩
      have rz : (G.induce t).Reach x z :=
        flood (hp.part (p x)) (fun _ e => (congrArg f e).trans x.property) rfl hd
      have rz' := (G.induce t).reach_flip (z, d.2)
      rw [G.induce_flip_of_pos t (z, d.2)
        (((congrArg f hd').trans (h.idem _)).trans x.property)] at rz'
      exact ⟨_, rz.trans rz', hd'.trans x.property⟩
    intro x y
    obtain ⟨x', r, he⟩ := toCenter x
    obtain ⟨y', r', he'⟩ := toCenter y

    have hsub : ∀ v, p v = i → t v := fun _ e =>
      (congrArg f (e.trans he.symm)).trans x'.property
    exact r.trans ((flood (hp.part i) hsub he he').trans r'.symm)
  · intro v
    obtain ⟨x, hx⟩ : ∃ x, p x = f (p v) := by
      by_cases he : f (p v) = p v
      · exact ⟨_, he.symm⟩
      · obtain ⟨d, _, _, e⟩ := h.dart he
        exact ⟨_, e⟩
    obtain ⟨w, hw, hw'⟩ := hp.leader x
    exact ⟨w, (congrArg f (hw.trans hx)).trans (h.idem _), hw'.trans hx⟩

/-! ## Iterating -/

theorem iterates (G : Map V) (n : V → I) (hn : Function.Injective n)
    (p : ℕ → V → I) (p0 : p 0 = n) {b Q}
    (hs : ∀ t < 4096*b, ∃ f, Step G (p t) Q f ∧ p (t+1) = fun v => f (p t v))
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    Cut G n (p (4096*b)) a K := by
  have good (t) (ht : t ≤ 4096*b) :
      Led G n (p t) ∧ ∀ i, load G (p t) Q i ≤ 1025^t * (Q*4+1) := by
    induction t with
    | zero =>
      rw [p0, pow_zero, one_mul]
      exact ⟨.base _ _ hn, load_singleton _ _ hn _⟩
    | succ t ih =>
      obtain ⟨ihg, ih⟩ := ih (by omega)
      obtain ⟨f, hf, e⟩ := hs t (by omega)
      rw [e, pow_succ', mul_assoc]
      exact ⟨hf.led ihg, fun i => le_trans (hf.load_le i) (Nat.mul_le_mul_left _ (ih i))⟩
  have reach (t) (ht : t ≤ 4096*b) (i) : load G (p t) Q i ≤ K :=
    ((good t ht).2 i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ht)).trans hK)
  have led := (good _ le_rfl).1
  refine ⟨led.part, led.leader, fun i => ?_, ?_⟩
  · rw [←vol_card]
    exact le_trans (Nat.le_add_left ..) (reach _ le_rfl i)

  · intro k hk
    have raw (t) (ht : t < 4096*b) :
        Q * G.cross (p t) + 4096 * (Q * G.cross (p (t+1))) ≤
          4096 * (Q * G.cross (p t)) + (Nat.card V + K * k) := by
      obtain ⟨f, hf, e⟩ := hs t ht
      rw [e, ←add_assoc (4096 * (Q * G.cross (p t)))]
      exact hf.progress (good t ht.le).1.part (reach t ht.le) hk
    have bound : Q * G.cross (p (4096*b)) - (Nat.card V + K * k) ≤ Nat.card V := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
      exact (decay (fun t => Q * G.cross (p t)) _ b raw).trans (calc
        Q * G.cross (p 0) ≤ Q * Nat.card (Dart V) :=
          Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)
        _ = 4*Q * Nat.card V := by
          rw [Nat.card_prod, Nat.card_fin, mul_comm _ 4, ← mul_assoc, mul_comm Q 4]
        _ ≤ 2^b * Nat.card V := Nat.mul_le_mul_right _ hb)
    have := Nat.mul_le_mul_right (G.cross (p (4096*b))) ha
    rw [mul_assoc] at this
    omega

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

namespace Parent

variable {M : ℕ}

variable {G : Map V} {root : V → Bool} {p : V → Label M}

theorem Valid.preconn (h : Valid G root p) (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := (h.path x).reached
  obtain ⟨_, e', hy⟩ := (h.path y).reached
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm

theorem exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  classical
  obtain ⟨r, er, _⟩ := hr
  have hex (v) : ∃ n, Path G root v n := by
    refine (hg r v).induct (P := fun v => ∃ n, Path G root v n) ⟨_, .nil _ er⟩ ?_
    rintro x i ⟨n, h⟩
    exact ⟨_, .step (G.adj_flip (x, i)).symm h⟩
  let d (v) := Nat.find (hex v)
  have path (v) : Path G root v (d v) := Nat.find_spec (hex v)
  have zero (v) (e : root v = true) : d v = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (.nil _ e))

  have lip (v) (i) : d v ≤ d (G.flip (v, i)).1 + 1 :=
    Nat.find_min' _ (.step (G.adj_flip (v, i)) (path _))
  have down (v) (e : root v = false) : ∃ i, d v = d (G.flip (v, i)).1 + 1 := by
    have h := path v
    generalize hv : d v = n at h ⊢
    cases h with
    | nil _ ee => simp [e] at ee
    | step a h =>
      obtain ⟨i, rfl⟩ := a
      exact ⟨i, le_antisymm (hv ▸ lip v i) (Nat.succ_le_succ (Nat.find_min' _ h))⟩
  have bound (v) : d v < M := by
    have surj (k) (z) (hk : k ≤ d z) : ∃ x, d x = k := by
      induction z using (measure d).wf.induction with
      | h z ih =>
        rcases hk.eq_or_lt with he | h
        · exact ⟨z, he.symm⟩
        have e : root z = false := Bool.eq_false_iff.mpr fun t => by have := zero z t; omega
        obtain ⟨i, hi⟩ := down z e
        exact ih _ (Nat.lt_of_succ_le hi.symm.le) (by omega)
    choose f hf using fun k : Fin (d v + 1) => surj k v (Nat.le_of_lt_succ k.isLt)
    have h := Nat.card_le_card_of_injective f
      (fun i j e => Fin.ext ((hf i).symm.trans ((congrArg d e).trans (hf j))))
    rw [Nat.card_fin] at h
    exact lt_of_lt_of_le h hm
  have slot (v) : ∃ i : Port,
      (root v = true → i = 0) ∧
      (root v = false → d v = d (G.flip (v, i)).1 + 1 ∧
        ∀ j, d v = d (G.flip (v, j)).1 + 1 → i ≤ j) := by
    cases e : root v
    · let s := Finset.univ.filter fun i => d v = d (G.flip (v, i)).1 + 1
      have h : s.Nonempty := by simpa [s, Finset.Nonempty] using down v e
      refine ⟨s.min' h, by simp, fun _ => ⟨?_, fun j hj => ?_⟩⟩
      · exact (Finset.mem_filter.mp (s.min'_mem h)).2
      · exact s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · exact ⟨0, by simp⟩
  choose slot hs using slot
  exact ⟨fun v => (⟨d v, bound v⟩, slot v), fun v =>
    ⟨lip v, fun e => ⟨zero v e, (hs v).1 e⟩, (hs v).2⟩⟩

variable {s wt : V → ℕ}

/-! ## Names by intervals -/

variable {n : V → ℕ}

/-! ## Packaging the local certificates -/

variable {t u : ℕ}

theorem count [Fintype V] (c : V → Row M t u)
    (hr : ∃! x, root x = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (wt v)) (v : V) :
    (c v).2.2.val = ∑ u, wt u := by
  obtain ⟨hp, ht⟩ := checked (wt := wt) c fun v => (h v).1
  obtain ⟨r, er, _⟩ := id hr
  have const := (hp.preconn hr v r).const (fun x => (c x).2.2)
    (fun d => (h d.1).2.2 d.2)

  exact (congrArg Fin.val const).trans (((h r).2.1 er).trans (ht.root_val hp hr r er))

/-- Local certificate for sums. -/
def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have ht : M*B + 1 ≤ (M+B+2)^2 := by rw [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht ht
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg wt hw := by
    let := Fintype.ofFinite V
    have hb : ∑ u, wt u ≤ M*B := calc
      _ ≤ ∑ _u : V, B := Finset.sum_le_sum fun u _ => hw u
      _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right B hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c (v : V) : Row M (M*B) (M*B+1) :=
      (p v, ⟨s v, Nat.lt_succ_of_le ((ht.bound hp hr v).trans hb)⟩, ⟨_, Nat.lt_succ_of_le hb⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, fun e => (ht.root_val hp hr v e).symm, fun _ => rfl⟩, ?_⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked (wt := wt) b fun v => (hb' v).1
    have p_eq := hp'.unique hp

    rw [p_eq] at ht'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun (uniq _ ht') v)) (Fin.ext (count b hr hb' v)))
  sound _ _ hr _ b hb' v := count b hr hb' v

/-- Number-and-connect certificate. -/
def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := by
    have ht : M+1 ≤ (M+2)^2 := by rw [pow_two, mul_add]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht (by omega)
  test := NameCheck
  name r := r.2.2
  valid {V} _ G root hm hr hg := by
    let := Fintype.ofFinite V
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp (fun _ => 1)
    obtain ⟨n, hn⟩ := prefix_exists hp s
    have rangeS (v) : s v < M+1 := by
      have hs := ht.bound hp hr v
      simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le
        ((show s v ≤ Nat.card V by simpa [Nat.card_eq_fintype_card] using hs).trans hm)
    let c (v) : Row M M M := (p v, ⟨s v, rangeS v⟩,
      ⟨n v, lt_of_lt_of_le ((hn.numbering hp ht hr).2 v) hm⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, hn v⟩, ?_⟩
    intro b hb
    obtain ⟨hp', ht'⟩ := checked (wt := fun _ => 1) b fun v => (hb v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'

    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun s_eq v)) (Fin.ext (congrFun (hn'.unique hp hn) v)))
  sound {V} _ G root hr c hc := by
    let := Fintype.ofFinite V
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    have hn := checkedPrefix c hc
    have inj : Injective (fun v => (c v).2.2) :=
      fun _ _ e => (hn.numbering hp ht hr).1 (congrArg Fin.val e)
    exact ⟨hp.preconn hr, inj, by simpa using Nat.card_le_card_of_injective _ inj⟩
  rooted G root c hc v := by
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    obtain ⟨r, er, _⟩ := (hp.path v).reached
    exact ⟨r, er⟩

end Parent
end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

/-! ## Local certificate -/

abbrev sums (M : ℕ) := Parent.sumScheme M 4
abbrev Label (M : ℕ) := Block.Label (sums M) (Header M) Stat

def merge (r : Label M) : Fin M := r.1.1

def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (sums M) (system M Q)

variable {G p}

def Valid (G : Map V) (n p : V → Fin M) (Q : ℕ) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u, p u, c u)) v)

variable {n : V → Fin M}

theorem valid (hn : Injective n) (hp : Led G n p) :
    ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)

theorem step (hn : Injective n) (hp : Led G n p) {c} (hc : Valid G n p Q c) :
    ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h, ok, eq⟩ := Block.Valid.solution (S := sums M) hc hn hp (solved G p Q hn).exists
  exact ⟨_, ((solution_iff ..).mp ok).2.2.2.step, fun v => congrArg Prod.fst (congrFun eq v)⟩

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorConstruction
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)

variable {M t : ℕ}

def Test (Q : ℕ) (e : Env (Fin M × Label M t)) : Prop :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)

def key (r : Label M t) := r.1 (Fin.last t)

variable {V : Type} [Fintype V]

def Valid (G : Map V) (n : V → Fin M) (Q : ℕ) (s : V → Label M t) :=
  ∀ v, Test Q (G.env (fun v => (n v, s v)) v)

variable (G : Map V) (n : V → Fin M)

theorem certificate (hn : Injective n) (Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (4096*b), Valid G n Q s) ∧
    ∀ s : V → Label M (4096*b), Valid G n Q s → Cut G n (key ∘ s) a K := by
  let P := {p // Led G n p}
  choose c ok uniq using fun p : P => Round.valid Q hn p.property
  choose f step eq using fun p : P => Round.step Q hn p.property (ok p)
  let init : P := ⟨n, .base _ _ hn⟩
  let go (p : P) : P := ⟨fun v => f p (p.val v), (step p).led p.property⟩
  let p : ℕ → P := Nat.rec init (fun _ => go)
  have peq (i) (v) : (p (i+1)).val v = Round.merge (c (p i) v) :=
    (eq (p i) v).symm
  let t := 4096*b
  let s (v) : Label M t := (fun i => (p i.val).val v, fun i => c (p i.val) v)
  have hs : Valid G n Q s := fun v => ⟨rfl, fun i => ⟨ok (p i.val) v, peq i.val v⟩⟩
  have only (w : V → Label M t) (hw : Valid G n Q w) : w = s := by

    let correct (i : Fin (t+1)) := (fun v => (w v).1 i) = (p i.val).val
    have rd (i : Fin t) (hi : correct i.castSucc) :
        (fun v => (w v).2 i) = c (p i.val) := by
      apply uniq (p i.val)
      have hi : (fun v => (w v).1 i.castSucc) = (p i.val).val := hi
      rw [←hi]
      exact fun v => ((hw v).2 i).1
    have all (i : Fin (t+1)) : correct i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (hw v).1
      | succ i ih =>
          refine funext fun v => (((hw v).2 i).2.trans ?_).trans (peq i.val v).symm
          exact congrArg Round.merge (congrFun (rd i ih) v)
    funext v
    exact Prod.ext (funext fun i => congrFun (all i) v)
      (funext fun i => congrFun (rd i (all _)) v)
  refine ⟨⟨s, hs, only⟩, fun w hw => ?_⟩
  rw [only w hw]
  exact iterates G n hn (fun i => (p i).val) rfl
    (fun i _ => ⟨_, step (p i), rfl⟩) ha hb hK

def scheme (M Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M (4096*b)
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).1
  cut {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).2

end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Fast
open Graded

variable {M Q t : ℕ} {σ : Type} {S : Source σ}

abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)

abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)

abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))

abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)

abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)

/-! ## Tree checks -/

/-! ## Header stats and checks -/

/-! ## Iteration -/

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end


