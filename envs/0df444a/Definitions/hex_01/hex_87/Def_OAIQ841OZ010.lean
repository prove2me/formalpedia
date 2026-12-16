-- Prove2me | Definitions.hex_01.hex_87.Def_OAIQ841OZ010
-- name    : OAIQ841OZ010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T11:22:48.664048+00:00
-- url     : https://prove2.me/theorems/01872b09-dacf-50aa-b6ee-b058916059df
-- title:
--   Definitions bundle OAIQ841OZ010 of the split of OpenAI, Algebraic independence of odd zeta values
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1368 declarations of OpenAI's Lean: 1293 definitions, 8 inductive types or structures, 4 instances and 63 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.satIdeal`, `OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.twist`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1000`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1003`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_101`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1026`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1033`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1035`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1066`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1077`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1078`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1088`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1091`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1092`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1108`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1110`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1118`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1123`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1125`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1143`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1152`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1169`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1174`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_119`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1195`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_120`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1203`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1211`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1213`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1215`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1217`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_122`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1244`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1252`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1265`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1277`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1285`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1299`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1306` and 1261 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Curves_Paths_ArithmeticBridge`, `Transcendence_Geo_ModSh_Defs`, `Transcendence_MixedTate_Actor_Series`, `Transcendence_MixedTate_Hoffman_Lead`, `Transcendence_MixedTate_LoopD_Scales`, `Transcendence_Shared_ModCyc`, `Transcendence_Tensor_Diagonal_DSL`, `Transcendence_Tensor_Diagonal_DiskSpec`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_PhaseBOutput`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_SeparatorBlock`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SeparatorTree`, `Transcendence_Tensor_Sensor_Game`, `Transcendence_Tensor_Sensor_Principle`.
--
--   **Imports.** It imports the bundles `OAIQ841OZ003`, `OAIQ841OZ004`, `OAIQ841OZ005`, `OAIQ841OZ006` and `OAIQ841OZ007` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ841OZ013`, `OAIQ841OZ014` and `OAIQ841OZ015`; the statements `OAI_NumberTheory_Transcendence_Compiler_Principle_assemblyStep`, `OAI.NumberTheory.Transcendence.Compiler.Principle.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_quota_pos`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_SparseGenus_assembled`, `OAI_NumberTheory_Transcendence_Tensor_Sensor_SensorStrong_assemblyStep` and `OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assemblyStep_s841`; the proofs of `OAI_NumberTheory_Transcendence_Compiler_Principle_assembled`, `OAI_NumberTheory_Transcendence_Compiler_Principle_assemblyStep`, `OAI.NumberTheory.Transcendence.Compiler.Principle.assemblyStep_s841`, `OAI_NumberTheory_Transcendence_Curves_Cover_FrameSheets_assembled`, `OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled_s841`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI_NumberTheory_Transcendence_Mobile_Layout_quota_pos`, `OAI_NumberTheory_Transcendence_Tensor_Sensor_SensorStrong_assemblyStep` and `OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assemblyStep_s841`.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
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
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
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
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.UniformSpace.Pi
import Definitions.hex_cb.hex_d3.Def_OAIQ841OZ003
import Definitions.hex_e4.hex_e9.Def_OAIQ841OZ004
import Definitions.hex_b6.hex_5f.Def_OAIQ841OZ005
import Definitions.hex_a2.hex_a3.Def_OAIQ841OZ006
import Definitions.hex_80.hex_66.Def_OAIQ841OZ007

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_ModSh_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {R : RingSh S}

instance instCoeFunPairingForallLinearMapStalkIdStalk {M : ModSh R} {N : ModSh R} {P : ModSh R} :
    CoeFun (M.Pairing N P) (fun _ ↦ ∀ p, M p →ₗ[R p] N p →ₗ[R p] P p) :=
  ⟨ModSh.Pairing.stalk⟩

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_ArithmeticBridge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Actor_Series
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {R S : Type} [CommRing R] [CommRing S]

/-! ## Coordinate projections -/

namespace Solution

variable {b a : Bool → U R}

variable (h : Solution b a)
include h

def reduced (b : Bool → U R) (i : Bool) : U R :=
  b i * (axis i (b i))⁻¹

end Solution

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Lead
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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


section three

def err_c (i : Bool) : SF := a.act red a.c (X i) - X i

end three

/-! ## Integral lifting

For the degree n IA layers, tests of triangularity imply full
surjectivity on designated coordinates. Smaller-degree lifting and
_detection_ (the condition that these coordinates on IA are complete
in each degree) in turn permit construction of the new tests. This is
the group-theoretic side of our induction.
-/

end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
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

@[reducible] noncomputable def ec53842_526_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) ec53842_526_1_55

@[reducible] noncomputable def ec53842_526_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec53842_526_1_149

@[reducible] noncomputable def ec53842_526_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec53842_526_1_15

@[reducible] noncomputable def ec53842_526_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825848) ec53842_526_1_142

@[reducible] noncomputable def ec53842_526_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec53842_526_1_126

@[reducible] noncomputable def ec53842_526_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec53842_526_1_146

@[reducible] noncomputable def ec53842_526_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558134685700) ec53842_526_1_43

@[reducible] noncomputable def ec53842_526_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec53842_526_1_1

@[reducible] noncomputable def ec53842_526_1_364 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_182

@[reducible] noncomputable def ec53842_526_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_526_1_310

@[reducible] noncomputable def ec53842_526_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_526_1_286

@[reducible] noncomputable def ec53842_526_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec53842_526_1_277

@[reducible] noncomputable def ec53842_526_1_394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec53842_526_1_252

@[reducible] noncomputable def ec53842_526_1_402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886120004) ec53842_526_1_215

@[reducible] noncomputable def ec53842_526_1_410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec53842_526_1_268

@[reducible] noncomputable def ec53842_526_1_423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec53842_526_1_237

@[reducible] noncomputable def ec53842_526_1_435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) ec53842_526_1_200

@[reducible] noncomputable def ec53842_526_1_444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53842_526_1_221

@[reducible] noncomputable def ec53842_526_1_452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_299

@[reducible] noncomputable def ec53842_526_1_458 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) ec53842_526_1_289

@[reducible] noncomputable def ec53842_526_1_465 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) ec53842_526_1_311

@[reducible] noncomputable def ec53842_526_1_467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862728) ec53842_526_1_249

@[reducible] noncomputable def ec53842_526_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) ec53842_526_1_206

@[reducible] noncomputable def ec53842_526_1_474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) ec53842_526_1_192

@[reducible] noncomputable def ec53842_526_1_481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392) ec53842_526_1_275

@[reducible] noncomputable def ec53842_526_1_486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558139142148) ec53842_526_1_276

@[reducible] noncomputable def ec53842_526_1_491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_526_1_223

@[reducible] noncomputable def ec53842_526_1_587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_493

@[reducible] noncomputable def ec53842_526_1_599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) ec53842_526_1_388

@[reducible] noncomputable def ec53842_526_1_612 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) ec53842_526_1_448

@[reducible] noncomputable def ec53842_526_1_618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_526_1_371

@[reducible] noncomputable def ec53842_526_1_633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) ec53842_526_1_395

@[reducible] noncomputable def ec53842_526_1_642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) ec53842_526_1_400

@[reducible] noncomputable def ec53842_526_1_663 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) ec53842_526_1_378

@[reducible] noncomputable def ec53842_526_1_668 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) ec53842_526_1_480

@[reducible] noncomputable def ec53842_526_1_673 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec53842_526_1_401

@[reducible] noncomputable def ec53842_526_1_697 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_429

@[reducible] noncomputable def ec53842_526_1_703 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_455

@[reducible] noncomputable def ec53842_526_1_717 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_452

@[reducible] noncomputable def ec53842_526_1_733 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_421

@[reducible] noncomputable def ec53842_526_1_735 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) ec53842_526_1_432

@[reducible] noncomputable def ec53842_526_1_739 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec53842_526_1_472

@[reducible] noncomputable def ec53842_526_1_742 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_526_1_484

@[reducible] noncomputable def ec53842_526_1_830 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_703

@[reducible] noncomputable def ec53842_526_1_833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) ec53842_526_1_740

@[reducible] noncomputable def ec53842_526_1_836 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_694

@[reducible] noncomputable def ec53842_526_1_837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_697

@[reducible] noncomputable def ec53842_526_1_839 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_733

@[reducible] noncomputable def ec53842_526_1_840 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_678

@[reducible] noncomputable def ec53842_526_1_853 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) ec53842_526_1_620

@[reducible] noncomputable def ec53842_526_1_861 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_715

@[reducible] noncomputable def ec53842_526_1_868 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_705

@[reducible] noncomputable def ec53842_526_1_896 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_586

@[reducible] noncomputable def ec53842_526_1_911 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_736

@[reducible] noncomputable def ec53842_526_1_927 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_717

@[reducible] noncomputable def ec53842_526_1_931 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_608

@[reducible] noncomputable def ec53842_526_1_944 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_587

@[reducible] noncomputable def ec53842_526_1_950 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_686

@[reducible] noncomputable def ec53842_526_1_958 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_716

@[reducible] noncomputable def ec53842_526_1_984 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_625

@[reducible] noncomputable def ec53842_526_1_1020 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_596

@[reducible] noncomputable def ec53842_526_1_1063 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_801

@[reducible] noncomputable def ec53842_526_1_1065 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_927

@[reducible] noncomputable def ec53842_526_1_1074 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1020

@[reducible] noncomputable def ec53842_526_1_1075 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_836

@[reducible] noncomputable def ec53842_526_1_1076 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) ec53842_526_1_800

@[reducible] noncomputable def ec53842_526_1_1080 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_884

@[reducible] noncomputable def ec53842_526_1_1086 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_816

@[reducible] noncomputable def ec53842_526_1_1095 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_931

@[reducible] noncomputable def ec53842_526_1_1103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) ec53842_526_1_834

@[reducible] noncomputable def ec53842_526_1_1116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) ec53842_526_1_939

@[reducible] noncomputable def ec53842_526_1_1121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_840

@[reducible] noncomputable def ec53842_526_1_1127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_952

@[reducible] noncomputable def ec53842_526_1_1130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_944

@[reducible] noncomputable def ec53842_526_1_1151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_958

@[reducible] noncomputable def ec53842_526_1_1152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_830

@[reducible] noncomputable def ec53842_526_1_1154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_957

@[reducible] noncomputable def ec53842_526_1_1169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_993

@[reducible] noncomputable def ec53842_526_1_1175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_934

@[reducible] noncomputable def ec53842_526_1_1186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_837

@[reducible] noncomputable def ec53842_526_1_1189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_984

@[reducible] noncomputable def ec53842_526_1_1192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_839

@[reducible] noncomputable def ec53842_526_1_1201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_911

@[reducible] noncomputable def ec53842_526_1_1206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_950

@[reducible] noncomputable def ec53842_526_1_1207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_912

@[reducible] noncomputable def ec53842_526_1_1210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_924

@[reducible] noncomputable def ec53842_526_1_1214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_986

@[reducible] noncomputable def ec53842_526_1_1216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_896

@[reducible] noncomputable def ec53842_526_1_1220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_868

@[reducible] noncomputable def ec53842_526_1_1221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_789

@[reducible] noncomputable def ec53842_526_1_1225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_861

@[reducible] noncomputable def ec53842_526_1_1248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_1151

@[reducible] noncomputable def ec53842_526_1_1255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1214

@[reducible] noncomputable def ec53842_526_1_1257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1172

@[reducible] noncomputable def ec53842_526_1_1261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_1086

@[reducible] noncomputable def ec53842_526_1_1262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_1095

@[reducible] noncomputable def ec53842_526_1_1267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1181

@[reducible] noncomputable def ec53842_526_1_1270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1075

@[reducible] noncomputable def ec53842_526_1_1276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1158

@[reducible] noncomputable def ec53842_526_1_1277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1206

@[reducible] noncomputable def ec53842_526_1_1280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1175

@[reducible] noncomputable def ec53842_526_1_1281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_1063

@[reducible] noncomputable def ec53842_526_1_1285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1220

@[reducible] noncomputable def ec53842_526_1_1288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_1136

@[reducible] noncomputable def ec53842_526_1_1289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1147

@[reducible] noncomputable def ec53842_526_1_1290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1210

@[reducible] noncomputable def ec53842_526_1_1291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_1080

@[reducible] noncomputable def ec53842_526_1_1292 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1154

@[reducible] noncomputable def ec53842_526_1_1297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1060

@[reducible] noncomputable def ec53842_526_1_1300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1225

@[reducible] noncomputable def ec53842_526_1_1303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1192

@[reducible] noncomputable def ec53842_526_1_1304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1065

@[reducible] noncomputable def ec53842_526_1_1307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1169

@[reducible] noncomputable def ec53842_526_1_1309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1201

@[reducible] noncomputable def ec53842_526_1_1312 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1087

@[reducible] noncomputable def ec53842_526_1_1315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_1110

@[reducible] noncomputable def ec53842_526_1_1316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1130

@[reducible] noncomputable def ec53842_526_1_1317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_1193

@[reducible] noncomputable def ec53842_526_1_1319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1057

@[reducible] noncomputable def ec53842_526_1_1327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1098

@[reducible] noncomputable def ec53842_526_1_1331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1127

@[reducible] noncomputable def ec53842_526_1_1332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1216

@[reducible] noncomputable def ec53842_526_1_1338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1074

@[reducible] noncomputable def ec53842_526_1_1339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1189

@[reducible] noncomputable def ec53842_526_1_1340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1221

@[reducible] noncomputable def ec53842_526_1_1347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_1152

@[reducible] noncomputable def ec53842_526_1_1353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1186

@[reducible] noncomputable def ec53842_526_1_1354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1207

@[reducible] noncomputable def ec53842_526_1_1356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1185

@[reducible] noncomputable def ec53842_526_1_1359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1121

@[reducible] noncomputable def ec53842_526_1_1377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1285

@[reducible] noncomputable def ec53842_526_1_1390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1304

@[reducible] noncomputable def ec53842_526_1_1391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1319

@[reducible] noncomputable def ec53842_526_1_1394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1354

@[reducible] noncomputable def ec53842_526_1_1397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1340

@[reducible] noncomputable def ec53842_526_1_1398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1332

@[reducible] noncomputable def ec53842_526_1_1399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1292

@[reducible] noncomputable def ec53842_526_1_1400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_1256

@[reducible] noncomputable def ec53842_526_1_1407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1307

@[reducible] noncomputable def ec53842_526_1_1410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_1248

@[reducible] noncomputable def ec53842_526_1_1411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1270

@[reducible] noncomputable def ec53842_526_1_1412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_1317

@[reducible] noncomputable def ec53842_526_1_1413 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1303

@[reducible] noncomputable def ec53842_526_1_1415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1277

@[reducible] noncomputable def ec53842_526_1_1417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1297

@[reducible] noncomputable def ec53842_526_1_1422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1255

@[reducible] noncomputable def ec53842_526_1_1427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1290

@[reducible] noncomputable def ec53842_526_1_1436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1267

@[reducible] noncomputable def ec53842_526_1_1439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1359

@[reducible] noncomputable def ec53842_526_1_1441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1331

@[reducible] noncomputable def ec53842_526_1_1443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_1288

@[reducible] noncomputable def ec53842_526_1_1449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1353

@[reducible] noncomputable def ec53842_526_1_1452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1289

@[reducible] noncomputable def ec53842_526_1_1453 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_1281

@[reducible] noncomputable def ec53842_526_1_1455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_1315

@[reducible] noncomputable def ec53842_526_1_1458 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1280

@[reducible] noncomputable def ec53842_526_1_1460 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_1261

@[reducible] noncomputable def ec53842_526_1_1462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1356

@[reducible] noncomputable def ec53842_526_1_1467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1338

@[reducible] noncomputable def ec53842_526_1_1469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1312

@[reducible] noncomputable def ec53842_526_1_1470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_1262

@[reducible] noncomputable def ec53842_526_1_1476 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1316

@[reducible] noncomputable def ec53842_526_1_1484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_1291

@[reducible] noncomputable def ec53842_526_1_1491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1309

@[reducible] noncomputable def ec53842_526_1_1492 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1257

@[reducible] noncomputable def ec53842_526_1_1494 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1300

@[reducible] noncomputable def ec53842_526_1_1497 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1327

@[reducible] noncomputable def ec53842_526_1_1499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1276

@[reducible] noncomputable def ec53842_526_1_1501 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1339

@[reducible] noncomputable def ec53842_526_1_1522 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1391

@[reducible] noncomputable def ec53842_526_1_1523 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1462

@[reducible] noncomputable def ec53842_526_1_1529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1476

@[reducible] noncomputable def ec53842_526_1_1530 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1439

@[reducible] noncomputable def ec53842_526_1_1531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1422

@[reducible] noncomputable def ec53842_526_1_1532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1413

@[reducible] noncomputable def ec53842_526_1_1534 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1497

@[reducible] noncomputable def ec53842_526_1_1535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1411

@[reducible] noncomputable def ec53842_526_1_1537 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1398

@[reducible] noncomputable def ec53842_526_1_1542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1441

@[reducible] noncomputable def ec53842_526_1_1543 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1449

@[reducible] noncomputable def ec53842_526_1_1545 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_1484

@[reducible] noncomputable def ec53842_526_1_1547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1469

@[reducible] noncomputable def ec53842_526_1_1548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1467

@[reducible] noncomputable def ec53842_526_1_1549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1397

@[reducible] noncomputable def ec53842_526_1_1552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1399

@[reducible] noncomputable def ec53842_526_1_1554 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1427

@[reducible] noncomputable def ec53842_526_1_1561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_1400

@[reducible] noncomputable def ec53842_526_1_1563 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_1453

@[reducible] noncomputable def ec53842_526_1_1565 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1417

@[reducible] noncomputable def ec53842_526_1_1567 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_1470

@[reducible] noncomputable def ec53842_526_1_1568 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1390

@[reducible] noncomputable def ec53842_526_1_1571 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1377

@[reducible] noncomputable def ec53842_526_1_1573 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1452

@[reducible] noncomputable def ec53842_526_1_1574 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_1410

@[reducible] noncomputable def ec53842_526_1_1577 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1436

@[reducible] noncomputable def ec53842_526_1_1578 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_1443

@[reducible] noncomputable def ec53842_526_1_1580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_1455

@[reducible] noncomputable def ec53842_526_1_1581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1458

@[reducible] noncomputable def ec53842_526_1_1582 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1415

@[reducible] noncomputable def ec53842_526_1_1586 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1394

@[reducible] noncomputable def ec53842_526_1_1590 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1423

@[reducible] noncomputable def ec53842_526_1_1591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_1412

@[reducible] noncomputable def ec53842_526_1_1592 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1407

@[reducible] noncomputable def ec53842_526_1_1593 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1501

@[reducible] noncomputable def ec53842_526_1_1594 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1494

@[reducible] noncomputable def ec53842_526_1_1595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1491

@[reducible] noncomputable def ec53842_526_1_1614 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_1574

@[reducible] noncomputable def ec53842_526_1_1616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_1561

@[reducible] noncomputable def ec53842_526_1_1617 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1594

@[reducible] noncomputable def ec53842_526_1_1621 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1522

@[reducible] noncomputable def ec53842_526_1_1624 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_1567

@[reducible] noncomputable def ec53842_526_1_1626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1593

@[reducible] noncomputable def ec53842_526_1_1627 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1582

@[reducible] noncomputable def ec53842_526_1_1628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1543

@[reducible] noncomputable def ec53842_526_1_1630 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_1563

@[reducible] noncomputable def ec53842_526_1_1633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_1545

@[reducible] noncomputable def ec53842_526_1_1636 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1531

@[reducible] noncomputable def ec53842_526_1_1639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1549

@[reducible] noncomputable def ec53842_526_1_1640 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1590

@[reducible] noncomputable def ec53842_526_1_1643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1529

@[reducible] noncomputable def ec53842_526_1_1647 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1532

@[reducible] noncomputable def ec53842_526_1_1650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1523

@[reducible] noncomputable def ec53842_526_1_1652 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1548

@[reducible] noncomputable def ec53842_526_1_1654 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1592

@[reducible] noncomputable def ec53842_526_1_1655 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1577

@[reducible] noncomputable def ec53842_526_1_1657 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_1580

@[reducible] noncomputable def ec53842_526_1_1658 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_1591

@[reducible] noncomputable def ec53842_526_1_1659 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1554

@[reducible] noncomputable def ec53842_526_1_1663 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1586

@[reducible] noncomputable def ec53842_526_1_1664 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1552

@[reducible] noncomputable def ec53842_526_1_1665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1568

@[reducible] noncomputable def ec53842_526_1_1666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1571

@[reducible] noncomputable def ec53842_526_1_1667 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1595

@[reducible] noncomputable def ec53842_526_1_1672 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1573

@[reducible] noncomputable def ec53842_526_1_1676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1537

@[reducible] noncomputable def ec53842_526_1_1683 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1542

@[reducible] noncomputable def ec53842_526_1_1686 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1581

@[reducible] noncomputable def ec53842_526_1_1687 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1534

@[reducible] noncomputable def ec53842_526_1_1689 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_1578

@[reducible] noncomputable def ec53842_526_1_1692 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1535

@[reducible] noncomputable def ec53842_526_1_1693 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1565

@[reducible] noncomputable def ec53842_526_1_1695 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1530

@[reducible] noncomputable def ec53842_526_1_1697 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1547

@[reducible] noncomputable def ec53842_526_1_1726 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_1630

@[reducible] noncomputable def ec53842_526_1_1727 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1659

@[reducible] noncomputable def ec53842_526_1_1732 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_1614

@[reducible] noncomputable def ec53842_526_1_1734 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1664

@[reducible] noncomputable def ec53842_526_1_1740 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1654

@[reducible] noncomputable def ec53842_526_1_1742 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1667

@[reducible] noncomputable def ec53842_526_1_1744 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1695

@[reducible] noncomputable def ec53842_526_1_1745 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1693

@[reducible] noncomputable def ec53842_526_1_1748 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1687

@[reducible] noncomputable def ec53842_526_1_1751 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1627

@[reducible] noncomputable def ec53842_526_1_1754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1665

@[reducible] noncomputable def ec53842_526_1_1755 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1636

@[reducible] noncomputable def ec53842_526_1_1759 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1628

@[reducible] noncomputable def ec53842_526_1_1760 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_1624

@[reducible] noncomputable def ec53842_526_1_1766 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1683

@[reducible] noncomputable def ec53842_526_1_1775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1621

@[reducible] noncomputable def ec53842_526_1_1777 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1643

@[reducible] noncomputable def ec53842_526_1_1780 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1686

@[reducible] noncomputable def ec53842_526_1_1783 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1617

@[reducible] noncomputable def ec53842_526_1_1790 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1652

@[reducible] noncomputable def ec53842_526_1_1791 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1640

@[reducible] noncomputable def ec53842_526_1_1798 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1655

@[reducible] noncomputable def ec53842_526_1_1799 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_1633

@[reducible] noncomputable def ec53842_526_1_1800 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1676

@[reducible] noncomputable def ec53842_526_1_1801 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1647

@[reducible] noncomputable def ec53842_526_1_1802 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1650

@[reducible] noncomputable def ec53842_526_1_1807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1626

@[reducible] noncomputable def ec53842_526_1_1810 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1672

@[reducible] noncomputable def ec53842_526_1_1813 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1692

@[reducible] noncomputable def ec53842_526_1_1816 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1663

@[reducible] noncomputable def ec53842_526_1_1871 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1777

@[reducible] noncomputable def ec53842_526_1_1872 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1791

@[reducible] noncomputable def ec53842_526_1_1880 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1775

@[reducible] noncomputable def ec53842_526_1_1884 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1744

@[reducible] noncomputable def ec53842_526_1_1888 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1727

@[reducible] noncomputable def ec53842_526_1_1893 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1755

@[reducible] noncomputable def ec53842_526_1_1901 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1742

@[reducible] noncomputable def ec53842_526_1_1908 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1751

@[reducible] noncomputable def ec53842_526_1_1910 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1816

@[reducible] noncomputable def ec53842_526_1_1912 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1783

@[reducible] noncomputable def ec53842_526_1_1913 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1745

@[reducible] noncomputable def ec53842_526_1_1914 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1798

@[reducible] noncomputable def ec53842_526_1_1923 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1740

@[reducible] noncomputable def ec53842_526_1_1928 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1748

@[reducible] noncomputable def ec53842_526_1_1935 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1807

@[reducible] noncomputable def ec53842_526_1_1939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1780

@[reducible] noncomputable def ec53842_526_1_1940 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1734

@[reducible] noncomputable def ec53842_526_1_1954 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1802

@[reducible] noncomputable def ec53842_526_1_1964 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1801

@[reducible] noncomputable def ec53842_526_1_1968 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1810

@[reducible] noncomputable def ec53842_526_1_1976 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1759

@[reducible] noncomputable def ec53842_526_1_1992 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1754

@[reducible] noncomputable def ec53842_526_1_2006 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1880

@[reducible] noncomputable def ec53842_526_1_2007 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1893

@[reducible] noncomputable def ec53842_526_1_2009 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1939

@[reducible] noncomputable def ec53842_526_1_2015 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1968

@[reducible] noncomputable def ec53842_526_1_2022 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1964

@[reducible] noncomputable def ec53842_526_1_2025 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1908

@[reducible] noncomputable def ec53842_526_1_2026 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1976

@[reducible] noncomputable def ec53842_526_1_2027 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1923

@[reducible] noncomputable def ec53842_526_1_2034 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1872

@[reducible] noncomputable def ec53842_526_1_2036 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1954

@[reducible] noncomputable def ec53842_526_1_2039 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1910

@[reducible] noncomputable def ec53842_526_1_2042 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1940

@[reducible] noncomputable def ec53842_526_1_2064 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1928

@[reducible] noncomputable def ec53842_526_1_2077 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1913

@[reducible] noncomputable def ec53842_526_1_2083 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1901

@[reducible] noncomputable def ec53842_526_1_2099 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1992

@[reducible] noncomputable def ec53842_526_1_2114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1935

@[reducible] noncomputable def ec53842_526_1_2118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1914

@[reducible] noncomputable def ec53842_526_1_2161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2025

@[reducible] noncomputable def ec53842_526_1_2167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2083

@[reducible] noncomputable def ec53842_526_1_2173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2039

@[reducible] noncomputable def ec53842_526_1_2177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2026

@[reducible] noncomputable def ec53842_526_1_2178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2099

@[reducible] noncomputable def ec53842_526_1_2184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2077

@[reducible] noncomputable def ec53842_526_1_2191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_2118

@[reducible] noncomputable def ec53842_526_1_2193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2015

@[reducible] noncomputable def ec53842_526_1_2194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2034

@[reducible] noncomputable def ec53842_526_1_2203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2042

@[reducible] noncomputable def ec53842_526_1_2204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2064

@[reducible] noncomputable def ec53842_526_1_2216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2027

@[reducible] noncomputable def ec53842_526_1_2224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2007

@[reducible] noncomputable def ec53842_526_1_2242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2036

@[reducible] noncomputable def ec53842_526_1_2244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2006

@[reducible] noncomputable def ec53842_526_1_2248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2009

@[reducible] noncomputable def ec53842_526_1_2292 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2248

@[reducible] noncomputable def ec53842_526_1_2315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2216

@[reducible] noncomputable def ec53842_526_1_2325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2224

@[reducible] noncomputable def ec53842_526_1_2336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2203

@[reducible] noncomputable def ec53842_526_1_2340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2184

@[reducible] noncomputable def ec53842_526_1_2342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2167

@[reducible] noncomputable def ec53842_526_1_2343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2177

@[reducible] noncomputable def ec53842_526_1_2344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2173

@[reducible] noncomputable def ec53842_526_1_2349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2193

@[reducible] noncomputable def ec53842_526_1_2358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2242

@[reducible] noncomputable def ec53842_526_1_2373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2244

@[reducible] noncomputable def ec53842_526_1_2376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2178

@[reducible] noncomputable def ec53842_526_1_2388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2161

@[reducible] noncomputable def ec53842_526_1_2414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2204

@[reducible] noncomputable def ec53842_526_1_2420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2194

@[reducible] noncomputable def ec53842_526_1_2467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2358

@[reducible] noncomputable def ec53842_526_1_2477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2315

@[reducible] noncomputable def ec53842_526_1_2487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2349

@[reducible] noncomputable def ec53842_526_1_2493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2414

@[reducible] noncomputable def ec53842_526_1_2503 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2376

@[reducible] noncomputable def ec53842_526_1_2505 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2292

@[reducible] noncomputable def ec53842_526_1_2506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2325

@[reducible] noncomputable def ec53842_526_1_2507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2336

@[reducible] noncomputable def ec53842_526_1_2517 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2342

@[reducible] noncomputable def ec53842_526_1_2525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2344

@[reducible] noncomputable def ec53842_526_1_2542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2388

@[reducible] noncomputable def ec53842_526_1_2552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2373

@[reducible] noncomputable def ec53842_526_1_2584 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2552

@[reducible] noncomputable def ec53842_526_1_2594 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2493

@[reducible] noncomputable def ec53842_526_1_2596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2525

@[reducible] noncomputable def ec53842_526_1_2597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2505

@[reducible] noncomputable def ec53842_526_1_2599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2542

@[reducible] noncomputable def ec53842_526_1_2605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2503

@[reducible] noncomputable def ec53842_526_1_2625 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2507

@[reducible] noncomputable def ec53842_526_1_2633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2467

@[reducible] noncomputable def ec53842_526_1_2639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2477

@[reducible] noncomputable def ec53842_526_1_2644 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2517

@[reducible] noncomputable def ec53842_526_1_2650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2487

@[reducible] noncomputable def ec53842_526_1_2655 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2506

@[reducible] noncomputable def ec53842_526_1_2701 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2605

@[reducible] noncomputable def ec53842_526_1_2712 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2655

@[reducible] noncomputable def ec53842_526_1_2719 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2597

@[reducible] noncomputable def ec53842_526_1_2721 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2639

@[reducible] noncomputable def ec53842_526_1_2729 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2584

@[reducible] noncomputable def ec53842_526_1_2732 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2594

@[reducible] noncomputable def ec53842_526_1_2748 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2650

@[reducible] noncomputable def ec53842_526_1_2763 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2644

@[reducible] noncomputable def ec53842_526_1_2764 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2599

@[reducible] noncomputable def ec53842_526_1_2767 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2633

@[reducible] noncomputable def ec53842_526_1_2786 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2625

@[reducible] noncomputable def ec53842_526_1_2802 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260

@[reducible] noncomputable def ec53842_526_1_2810 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_2382

@[reducible] noncomputable def ec53842_526_1_2812 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_2361

@[reducible] noncomputable def ec53842_526_1_2818 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_2319

@[reducible] noncomputable def ec53842_526_1_2828 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2767

@[reducible] noncomputable def ec53842_526_1_2837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2763

@[reducible] noncomputable def ec53842_526_1_2857 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2729

@[reducible] noncomputable def ec53842_526_1_2862 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2732

@[reducible] noncomputable def ec53842_526_1_2863 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2701

@[reducible] noncomputable def ec53842_526_1_2865 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2719

@[reducible] noncomputable def ec53842_526_1_2868 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2721

@[reducible] noncomputable def ec53842_526_1_2869 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2786

@[reducible] noncomputable def ec53842_526_1_2878 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2764

@[reducible] noncomputable def ec53842_526_1_2889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2712

@[reducible] noncomputable def ec53842_526_1_2895 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2748

@[reducible] noncomputable def ec53842_526_1_2920 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

@[reducible] noncomputable def ec53842_526_1_2923 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363

@[reducible] noncomputable def ec53842_526_1_2939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2889

@[reducible] noncomputable def ec53842_526_1_2942 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2837

@[reducible] noncomputable def ec53842_526_1_2949 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2863

@[reducible] noncomputable def ec53842_526_1_2964 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2895

@[reducible] noncomputable def ec53842_526_1_2970 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2868

@[reducible] noncomputable def ec53842_526_1_2985 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2862

@[reducible] noncomputable def ec53842_526_1_2987 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2878

@[reducible] noncomputable def ec53842_526_1_2993 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2828

@[reducible] noncomputable def ec53842_526_1_2995 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2857

@[reducible] noncomputable def ec53842_526_1_3015 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2869

@[reducible] noncomputable def ec53842_526_1_3022 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2865

@[reducible] noncomputable def ec53842_526_1_3037 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610

@[reducible] noncomputable def ec53842_526_1_3044 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_488 ec53842_526_1_2687

@[reducible] noncomputable def ec53842_526_1_3062 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2942

@[reducible] noncomputable def ec53842_526_1_3066 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2995

@[reducible] noncomputable def ec53842_526_1_3092 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3022

@[reducible] noncomputable def ec53842_526_1_3103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3015

@[reducible] noncomputable def ec53842_526_1_3116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2964

@[reducible] noncomputable def ec53842_526_1_3125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2985

@[reducible] noncomputable def ec53842_526_1_3126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2970

@[reducible] noncomputable def ec53842_526_1_3130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2939

@[reducible] noncomputable def ec53842_526_1_3141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

@[reducible] noncomputable def ec53842_526_1_3150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

@[reducible] noncomputable def ec53842_526_1_3152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

@[reducible] noncomputable def ec53842_526_1_3167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3062

@[reducible] noncomputable def ec53842_526_1_3169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3066

@[reducible] noncomputable def ec53842_526_1_3191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3116

@[reducible] noncomputable def ec53842_526_1_3198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3130

@[reducible] noncomputable def ec53842_526_1_3208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3092

@[reducible] noncomputable def ec53842_526_1_3237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3126

@[reducible] noncomputable def ec53842_526_1_3281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3208

@[reducible] noncomputable def ec53842_526_1_3303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3237

@[reducible] noncomputable def ec53842_526_1_3310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3198

@[reducible] noncomputable def ec53842_526_1_3321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3167

@[reducible] noncomputable def ec53842_526_1_3327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3169

@[reducible] noncomputable def ec53842_526_1_3398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3281

@[reducible] noncomputable def ec53842_526_1_3414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3321

@[reducible] noncomputable def ec53842_526_1_3417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3303

@[reducible] noncomputable def ec53842_526_1_3426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3310

@[reducible] noncomputable def ec53842_526_1_3453 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3398

@[reducible] noncomputable def ec53842_526_1_3460 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052

@[reducible] noncomputable def ec53842_526_1_3468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038

@[reducible] noncomputable def ec53842_526_1_3477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3414

@[reducible] noncomputable def ec53842_526_1_3483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3426

@[reducible] noncomputable def ec53842_526_1_3497 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3417

@[reducible] noncomputable def ec53842_526_1_3539 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3453

@[reducible] noncomputable def ec53842_526_1_3548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3497

@[reducible] noncomputable def ec53842_526_1_3583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_3269

@[reducible] noncomputable def ec53842_526_1_3588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3483

@[reducible] noncomputable def ec53842_526_1_3596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3548

@[reducible] noncomputable def ec53842_526_1_3602 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159

@[reducible] noncomputable def ec53842_526_1_3620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3588

@[reducible] noncomputable def ec53842_526_1_3622 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163

@[reducible] noncomputable def ec53842_526_1_3651 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158

@[reducible] noncomputable def ec53842_526_1_3653 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3539

@[reducible] noncomputable def ec53842_526_1_3657 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164

@[reducible] noncomputable def ec53842_526_1_3700 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3653

@[reducible] noncomputable def ec53842_526_1_3722 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

@[reducible] noncomputable def ec53842_526_1_3731 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_611 ec53842_526_1_3354

@[reducible] noncomputable def ec53842_526_1_3758 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3620

@[reducible] noncomputable def ec53842_526_1_3759 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366

@[reducible] noncomputable def ec53842_526_1_3770 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357

@[reducible] noncomputable def ec53842_526_1_3775 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_611 ec53842_526_1_3364

@[reducible] noncomputable def ec53842_526_1_3776 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363

@[reducible] noncomputable def ec53842_526_1_3855 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3700

@[reducible] noncomputable def ec53842_526_1_3901 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3855

@[reducible] noncomputable def ec53842_526_1_3954 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3901

@[reducible] noncomputable def ec53842_526_1_4003 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_3764

@[reducible] noncomputable def ec53842_526_1_4048 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3954

@[reducible] noncomputable def ec53842_526_1_4084 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4048

@[reducible] noncomputable def ec53842_526_1_4122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_3900

@[reducible] noncomputable def ec53842_526_1_4154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4084

@[reducible] noncomputable def ec53842_526_1_4214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4154

@[reducible] noncomputable def ec53842_526_1_4288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4214

@[reducible] noncomputable def ec53842_526_1_4340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4288

@[reducible] noncomputable def ec53842_526_1_4376 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125

@[reducible] noncomputable def ec53842_526_1_4383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4340

@[reducible] noncomputable def ec53842_526_1_4428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_4236

@[reducible] noncomputable def ec53842_526_1_4466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4383

@[reducible] noncomputable def ec53842_526_1_4515 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_645 ec53842_526_1_4251

@[reducible] noncomputable def ec53842_526_1_4609 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353

@[reducible] noncomputable def ec53842_526_1_4952 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_645 ec53842_526_1_4829

@[reducible] noncomputable def ec53842_526_1_6483 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6434 s ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_6662 :
    Nat.Primes → Real → Real :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_473 (ec53842_526_1_6580 p)

@[reducible] noncomputable def ec53842_526_1_6797 :
    Nat.Primes → Real :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6580 p)

@[reducible] noncomputable def ec53842_526_1_6940 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6888 s ec53842_526_1_540

@[reducible] noncomputable def ec53842_526_1_6969 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6662 p (ec53842_526_1_6516 s)

@[reducible] noncomputable def ec53842_526_1_7052 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_938 (ec53842_526_1_6990 s)

@[reducible] noncomputable def ec53842_526_1_7071 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s)

@[reducible] noncomputable def ec53842_526_1_7077 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s)

@[reducible] noncomputable def ec53842_526_1_7100 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6969 s p)

@[reducible] noncomputable def ec53842_526_1_7109 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s)

@[reducible] noncomputable def ec53842_526_1_7111 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6979 s p)

@[reducible] noncomputable def ec53842_526_1_7190 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s)

@[reducible] noncomputable def ec53842_526_1_7206 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_7116 s)

@[reducible] noncomputable def ec53842_526_1_7209 :
    Nat → (b : Type) → Fintype b → Real :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_6787 b inst (ec53842_526_1_6772 s)

@[reducible] noncomputable def ec53842_526_1_7215 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s)

@[reducible] noncomputable def ec53842_526_1_7237 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)

@[reducible] noncomputable def ec53842_526_1_7239 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)

@[reducible] noncomputable def ec53842_526_1_7248 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)

@[reducible] noncomputable def ec53842_526_1_7252 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s)

@[reducible] noncomputable def ec53842_526_1_7261 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)

@[reducible] noncomputable def ec53842_526_1_7277 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_581 (ec53842_526_1_7220 s)

@[reducible] noncomputable def ec53842_526_1_7340 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s)

@[reducible] noncomputable def ec53842_526_1_7367 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_581 (ec53842_526_1_7337 s)

@[reducible] noncomputable def ec53842_526_1_7372 :
    Nat → Nat.Primes → Real :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7266 s p)

@[reducible] noncomputable def ec53842_526_1_7412 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s)

@[reducible] noncomputable def ec53842_526_1_7419 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_581 (ec53842_526_1_7377 s)

@[reducible] noncomputable def ec53842_526_1_7420 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_647 (ec53842_526_1_7371 s)

@[reducible] noncomputable def ec53842_526_1_7421 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_647 (ec53842_526_1_7380 s)

@[reducible] noncomputable def ec53842_526_1_7440 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s)

@[reducible] noncomputable def ec53842_526_1_7446 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s)

@[reducible] noncomputable def ec53842_526_1_7448 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_488 (ec53842_526_1_7418 s B)

@[reducible] noncomputable def ec53842_526_1_7484 :
    (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst)

@[reducible] noncomputable def ec53842_526_1_7537 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_1159 (ec53842_526_1_7513 s)

@[reducible] noncomputable def ec53842_526_1_7553 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s)

@[reducible] noncomputable def ec53842_526_1_7578 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_581 (ec53842_526_1_7562 s B)

@[reducible] noncomputable def ec53842_526_1_7588 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s)

@[reducible] noncomputable def ec53842_526_1_7632 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)

@[reducible] noncomputable def ec53842_526_1_7732 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s)

@[reducible] noncomputable def ec53842_526_1_7734 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_1159 (ec53842_526_1_7719 s)

@[reducible] noncomputable def ec53842_526_1_7743 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

@[reducible] noncomputable def ec53842_526_1_7748 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s)

@[reducible] noncomputable def ec53842_526_1_7791 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_581 (ec53842_526_1_7778 s p)

@[reducible] noncomputable def ec53842_526_1_7792 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1423) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1423 (ec53842_526_1_6687 s) (ec53842_526_1_7675 s)

@[reducible] noncomputable def ec53842_526_1_7793 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_715) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) ec53842_526_1_715 (ec53842_526_1_6500 s) (ec53842_526_1_7698 s B)

@[reducible] noncomputable def ec53842_526_1_7794 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_1063) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) ec53842_526_1_1063 ec53842_526_1_364 (ec53842_526_1_7721 s p)

@[reducible] noncomputable def ec53842_526_1_7795 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1169) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1169 (ec53842_526_1_6789 s) (ec53842_526_1_7665 s p)

@[reducible] noncomputable def ec53842_526_1_7796 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1289) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1289 (ec53842_526_1_6523 s) (ec53842_526_1_7692 s)

@[reducible] noncomputable def ec53842_526_1_7798 :
    (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1327) :=
  fun (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_1327 ec53842_526_1_169 (ec53842_526_1_7718 b inst)

@[reducible] noncomputable def ec53842_526_1_7811 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1267) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_1267 (ec53842_526_1_6523 s) (ec53842_526_1_7704 s)

@[reducible] noncomputable def ec53842_526_1_7812 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1297) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1297 (ec53842_526_1_6726 s) (ec53842_526_1_7683 s)

@[reducible] noncomputable def ec53842_526_1_7815 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s)

@[reducible] noncomputable def ec53842_526_1_7816 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_984) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) ec53842_526_1_984 (ec53842_526_1_6496 s) (ec53842_526_1_7701 s)

@[reducible] noncomputable def ec53842_526_1_7819 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1154) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1154 (ec53842_526_1_6634 s) (ec53842_526_1_7681 s)

@[reducible] noncomputable def ec53842_526_1_7824 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s)

@[reducible] noncomputable def ec53842_526_1_7830 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1175) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1175 (ec53842_526_1_6868 s) (ec53842_526_1_7673 s)

@[reducible] noncomputable def ec53842_526_1_7831 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1276) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1276 (ec53842_526_1_6650 s) (ec53842_526_1_7689 s)

@[reducible] noncomputable def ec53842_526_1_7832 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_487) :=
  fun (s : Nat) ↦ ec53842_526_1_738 (ec53842_526_1_6681 s) (ec53842_526_1_7710 s)

@[reducible] noncomputable def ec53842_526_1_7833 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1257) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1257 (ec53842_526_1_6726 s) (ec53842_526_1_7691 s)

@[reducible] noncomputable def ec53842_526_1_7834 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1356) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1356 (ec53842_526_1_6687 s) (ec53842_526_1_7693 s)

@[reducible] noncomputable def ec53842_526_1_7838 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_868) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_868 (ec53842_526_1_6634 s) (ec53842_526_1_7697 s)

@[reducible] noncomputable def ec53842_526_1_7842 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1312) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1312 (ec53842_526_1_6523 s) (ec53842_526_1_7714 s)

@[reducible] noncomputable def ec53842_526_1_7852 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_703) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_6760 s) (ec53842_526_1_7696 s B)

@[reducible] noncomputable def ec53842_526_1_7853 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_958) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) ec53842_526_1_958 (ec53842_526_1_7206 s) (ec53842_526_1_7612 s)

@[reducible] noncomputable def ec53842_526_1_7855 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7673841750725358078882689837321420900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1020) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1020 (ec53842_526_1_6868 s) (ec53842_526_1_7678 s)

@[reducible] noncomputable def ec53842_526_1_7856 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_587) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) ec53842_526_1_587 (ec53842_526_1_6634 s) (ec53842_526_1_7709 s p)

@[reducible] noncomputable def ec53842_526_1_7857 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178167202800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_1288) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178167202800) ec53842_526_1_1288 (ec53842_526_1_6790 s) (ec53842_526_1_7687 s)

@[reducible] noncomputable def ec53842_526_1_7858 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_840) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_840 (ec53842_526_1_6444 p) (ec53842_526_1_7731 s p)

@[reducible] noncomputable def ec53842_526_1_7859 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_1080) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) ec53842_526_1_1080 (ec53842_526_1_6523 s) (ec53842_526_1_7720 s p)

@[reducible] noncomputable def ec53842_526_1_7860 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_452) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_452 (ec53842_526_1_6987 s p) (ec53842_526_1_7674 s p)

@[reducible] noncomputable def ec53842_526_1_7861 :
    (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1497) :=
  fun (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_1497 ec53842_526_1_1329 (ec53842_526_1_7798 b inst)

@[reducible] noncomputable def ec53842_526_1_7864 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_861) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) ec53842_526_1_861 ec53842_526_1_1638 (ec53842_526_1_7793 s B)

@[reducible] noncomputable def ec53842_526_1_7865 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_896) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) ec53842_526_1_896 (ec53842_526_1_7130 s p) (ec53842_526_1_7643 s p)

@[reducible] noncomputable def ec53842_526_1_7866 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 635007951189246000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_1086) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 635007951189246000008) ec53842_526_1_1086 (ec53842_526_1_6866 s) (ec53842_526_1_7690 s)

@[reducible] noncomputable def ec53842_526_1_7868 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)

@[reducible] noncomputable def ec53842_526_1_7879 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

@[reducible] noncomputable def ec53842_526_1_7885 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1388) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_1524 (ec53842_526_1_6726 s) (ec53842_526_1_7780 s p)

@[reducible] noncomputable def ec53842_526_1_7887 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_931) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) ec53842_526_1_931 (ec53842_526_1_7111 s p) (ec53842_526_1_7671 s)

@[reducible] noncomputable def ec53842_526_1_7891 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_950) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_950 (ec53842_526_1_6469 s) (ec53842_526_1_7787 s p)

@[reducible] noncomputable def ec53842_526_1_7893 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_1400) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) ec53842_526_1_1400 (ec53842_526_1_6523 s) (ec53842_526_1_7781 s)

@[reducible] noncomputable def ec53842_526_1_7901 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1319) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1319 (ec53842_526_1_6634 s) (ec53842_526_1_7750 s)

@[reducible] noncomputable def ec53842_526_1_7903 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_911) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_911 (ec53842_526_1_6802 s B) (ec53842_526_1_7724 s p B)

@[reducible] noncomputable def ec53842_526_1_7905 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1127) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1127 (ec53842_526_1_6952 s) (ec53842_526_1_7715 s b inst)

@[reducible] noncomputable def ec53842_526_1_7906 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7673841750725358078882689837321420900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1074) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1074 ec53842_526_1_1804 (ec53842_526_1_7855 s)

@[reducible] noncomputable def ec53842_526_1_7907 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1210) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) ec53842_526_1_1210 (ec53842_526_1_6634 s) (ec53842_526_1_7759 s)

@[reducible] noncomputable def ec53842_526_1_7908 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_1315) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) ec53842_526_1_1315 (ec53842_526_1_6790 s) (ec53842_526_1_7745 s)

@[reducible] noncomputable def ec53842_526_1_7909 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1307) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1307 (ec53842_526_1_6523 s) (ec53842_526_1_7795 s p)

@[reducible] noncomputable def ec53842_526_1_7910 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_1317) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) ec53842_526_1_1317 (ec53842_526_1_6633 s) (ec53842_526_1_7762 s)

@[reducible] noncomputable def ec53842_526_1_7911 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_590) :=
  fun (s : Nat) ↦ ec53842_526_1_963 (ec53842_526_1_6493 s) (ec53842_526_1_7832 s)

@[reducible] noncomputable def ec53842_526_1_7912 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_733) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) ec53842_526_1_733 (ec53842_526_1_7591 s B) (ec53842_526_1_7423 s)

@[reducible] noncomputable def ec53842_526_1_7913 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1214) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1214 (ec53842_526_1_6930 s B) (ec53842_526_1_7712 s B)

@[reducible] noncomputable def ec53842_526_1_7914 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_1281) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) ec53842_526_1_1281 (ec53842_526_1_6523 s) (ec53842_526_1_7794 s p)

@[reducible] noncomputable def ec53842_526_1_7915 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1221) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1221 (ec53842_526_1_6650 s) (ec53842_526_1_7772 s)

@[reducible] noncomputable def ec53842_526_1_7916 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1189) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) ec53842_526_1_1189 (ec53842_526_1_6523 s) (ec53842_526_1_7816 s)

@[reducible] noncomputable def ec53842_526_1_7920 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_836) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9550513974955570480696532803200) ec53842_526_1_836 (ec53842_526_1_7130 s p) (ec53842_526_1_7688 s p)

@[reducible] noncomputable def ec53842_526_1_7923 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_717) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_717 ec53842_526_1_513 (ec53842_526_1_7860 s p)

@[reducible] noncomputable def ec53842_526_1_7925 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1121) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1121 (ec53842_526_1_140 s) (ec53842_526_1_7858 s p)

@[reducible] noncomputable def ec53842_526_1_7926 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1241) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_1419 (ec53842_526_1_7103 s p) (ec53842_526_1_7716 s p)

@[reducible] noncomputable def ec53842_526_1_7927 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_1159 (ec53842_526_1_7911 s)

@[reducible] noncomputable def ec53842_526_1_7929 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1207) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1207 (ec53842_526_1_7266 s p) (ec53842_526_1_7647 s)

@[reducible] noncomputable def ec53842_526_1_7931 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1280) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1280 (ec53842_526_1_6519 b inst) (ec53842_526_1_7830 s)

@[reducible] noncomputable def ec53842_526_1_7932 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1462) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1462 (ec53842_526_1_6523 s) (ec53842_526_1_7834 s)

@[reducible] noncomputable def ec53842_526_1_7934 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1452) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1452 (ec53842_526_1_6726 s) (ec53842_526_1_7796 s)

@[reducible] noncomputable def ec53842_526_1_7936 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178167202800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_1443) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178167202800) ec53842_526_1_1443 (ec53842_526_1_6523 s) (ec53842_526_1_7857 s)

@[reducible] noncomputable def ec53842_526_1_7938 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1436) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_1436 (ec53842_526_1_6726 s) (ec53842_526_1_7811 s)

@[reducible] noncomputable def ec53842_526_1_7939 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_830) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_526_1_830 (ec53842_526_1_6502 s) (ec53842_526_1_7852 s B)

@[reducible] noncomputable def ec53842_526_1_7942 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1469) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1469 (ec53842_526_1_6726 s) (ec53842_526_1_7842 s)

@[reducible] noncomputable def ec53842_526_1_7943 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1225) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1225 (ec53842_526_1_6537 s) (ec53842_526_1_7864 s B)

@[reducible] noncomputable def ec53842_526_1_7944 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1340) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1340 ec53842_526_1_3673 (ec53842_526_1_7915 s)

@[reducible] noncomputable def ec53842_526_1_7945 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1417) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1417 (ec53842_526_1_6868 s) (ec53842_526_1_7812 s)

@[reducible] noncomputable def ec53842_526_1_7947 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_1291) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) ec53842_526_1_1291 (ec53842_526_1_6726 s) (ec53842_526_1_7859 s p)

@[reducible] noncomputable def ec53842_526_1_7949 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1590) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1590 (ec53842_526_1_6946 s B) (ec53842_526_1_7792 s)

@[reducible] noncomputable def ec53842_526_1_7950 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_1151) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) ec53842_526_1_1151 (ec53842_526_1_6739 s) (ec53842_526_1_7853 s)

@[reducible] noncomputable def ec53842_526_1_7951 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_944) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) ec53842_526_1_944 (ec53842_526_1_6649 s) (ec53842_526_1_7856 s p)

@[reducible] noncomputable def ec53842_526_1_7952 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1220) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1220 (ec53842_526_1_6790 s) (ec53842_526_1_7838 s)

@[reducible] noncomputable def ec53842_526_1_7953 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_927) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_927 ec53842_526_1_1638 (ec53842_526_1_7923 s p)

@[reducible] noncomputable def ec53842_526_1_7954 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 635007951189246000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_1261) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 635007951189246000008) ec53842_526_1_1261 (ec53842_526_1_6703 s) (ec53842_526_1_7866 s)

@[reducible] noncomputable def ec53842_526_1_7955 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1216) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) ec53842_526_1_1216 (ec53842_526_1_6649 s) (ec53842_526_1_7865 s p)

@[reducible] noncomputable def ec53842_526_1_7956 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_1455) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) ec53842_526_1_1455 (ec53842_526_1_6523 s) (ec53842_526_1_7908 s)

@[reducible] noncomputable def ec53842_526_1_7957 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_1412) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) ec53842_526_1_1412 (ec53842_526_1_6523 s) (ec53842_526_1_7910 s)

@[reducible] noncomputable def ec53842_526_1_7960 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1206) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1206 (ec53842_526_1_6690 s) (ec53842_526_1_7891 s p)

@[reducible] noncomputable def ec53842_526_1_7961 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1354) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1354 (ec53842_526_1_6523 s) (ec53842_526_1_7929 s p)

@[reducible] noncomputable def ec53842_526_1_7965 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_1561) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) ec53842_526_1_1561 (ec53842_526_1_6726 s) (ec53842_526_1_7893 s)

@[reducible] noncomputable def ec53842_526_1_7967 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7673841750725358078882689837321420900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1338) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1338 (ec53842_526_1_6687 s) (ec53842_526_1_7906 s)

@[reducible] noncomputable def ec53842_526_1_7968 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1565) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1565 ec53842_526_1_1804 (ec53842_526_1_7945 s)

@[reducible] noncomputable def ec53842_526_1_7969 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1388) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_1524 (ec53842_526_1_6762 p) (ec53842_526_1_7926 s p)

@[reducible] noncomputable def ec53842_526_1_7970 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s)

@[reducible] noncomputable def ec53842_526_1_7971 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_839) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) ec53842_526_1_839 (ec53842_526_1_6726 s) (ec53842_526_1_7912 s B)

@[reducible] noncomputable def ec53842_526_1_7973 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1130) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) ec53842_526_1_1130 ec53842_526_1_1804 (ec53842_526_1_7951 s p)

@[reducible] noncomputable def ec53842_526_1_7974 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1285) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1285 ec53842_526_1_3673 (ec53842_526_1_7952 s)

@[reducible] noncomputable def ec53842_526_1_7975 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1577) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_1577 (ec53842_526_1_6445 B) (ec53842_526_1_7938 s)

@[reducible] noncomputable def ec53842_526_1_7978 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1292) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1292 (ec53842_526_1_7124 s b inst) (ec53842_526_1_7819 s)

@[reducible] noncomputable def ec53842_526_1_7979 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1564) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_7026 s B (ec53842_526_1_7885 s p)

@[reducible] noncomputable def ec53842_526_1_7980 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1407) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1407 (ec53842_526_1_6726 s) (ec53842_526_1_7909 s p)

@[reducible] noncomputable def ec53842_526_1_7982 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_1453) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) ec53842_526_1_1453 (ec53842_526_1_6726 s) (ec53842_526_1_7914 s p)

@[reducible] noncomputable def ec53842_526_1_7983 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1391) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1391 (ec53842_526_1_6790 s) (ec53842_526_1_7901 s)

@[reducible] noncomputable def ec53842_526_1_7984 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1331) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1331 (ec53842_526_1_6790 s) (ec53842_526_1_7905 s b inst)

@[reducible] noncomputable def ec53842_526_1_7985 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1339) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) ec53842_526_1_1339 (ec53842_526_1_6726 s) (ec53842_526_1_7916 s)

@[reducible] noncomputable def ec53842_526_1_7988 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1290) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) ec53842_526_1_1290 (ec53842_526_1_6790 s) (ec53842_526_1_7907 s)

@[reducible] noncomputable def ec53842_526_1_7990 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1075) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9550513974955570480696532803200) ec53842_526_1_1075 (ec53842_526_1_6649 s) (ec53842_526_1_7920 s p)

@[reducible] noncomputable def ec53842_526_1_7991 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1359) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1359 (ec53842_526_1_6649 s) (ec53842_526_1_7925 s p)

@[reducible] noncomputable def ec53842_526_1_7993 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1332) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) ec53842_526_1_1332 ec53842_526_1_1804 (ec53842_526_1_7955 s p)

@[reducible] noncomputable def ec53842_526_1_7994 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_1152) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_526_1_1152 (ec53842_526_1_6537 s) (ec53842_526_1_7939 s B)

@[reducible] noncomputable def ec53842_526_1_8005 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1458) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1458 (ec53842_526_1_6687 s) (ec53842_526_1_7931 s b inst)

@[reducible] noncomputable def ec53842_526_1_8006 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1523) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1523 (ec53842_526_1_6726 s) (ec53842_526_1_7932 s)

@[reducible] noncomputable def ec53842_526_1_8009 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1573) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1573 (ec53842_526_1_6687 s) (ec53842_526_1_7934 s)

@[reducible] noncomputable def ec53842_526_1_8011 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)

@[reducible] noncomputable def ec53842_526_1_8012 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1255) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1255 (ec53842_526_1_6837 s) (ec53842_526_1_7913 s B)

@[reducible] noncomputable def ec53842_526_1_8013 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1397) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1397 (ec53842_526_1_6523 s) (ec53842_526_1_7944 s)

@[reducible] noncomputable def ec53842_526_1_8020 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_455) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_710 (ec53842_526_1_7557 s B) (ec53842_526_1_7702 s B)

@[reducible] noncomputable def ec53842_526_1_8025 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1534) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_1534 (ec53842_526_1_7090 s b inst) (ec53842_526_1_7861 b inst)

@[reducible] noncomputable def ec53842_526_1_8027 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178167202800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_1578) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178167202800) ec53842_526_1_1578 (ec53842_526_1_6726 s) (ec53842_526_1_7936 s)

@[reducible] noncomputable def ec53842_526_1_8029 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_697) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_697 (ec53842_526_1_7494 s p B) (ec53842_526_1_7722 s p B)

@[reducible] noncomputable def ec53842_526_1_8033 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B)

@[reducible] noncomputable def ec53842_526_1_8034 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1547) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1547 (ec53842_526_1_6717 s) (ec53842_526_1_7942 s)

@[reducible] noncomputable def ec53842_526_1_8036 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7673841750725358078882689837321420900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1467) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1467 ec53842_526_1_3673 (ec53842_526_1_7967 s)

@[reducible] noncomputable def ec53842_526_1_8039 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1300) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1300 (ec53842_526_1_6717 s) (ec53842_526_1_7943 s B)

@[reducible] noncomputable def ec53842_526_1_8041 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1065) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1065 (ec53842_526_1_6659 s) (ec53842_526_1_7953 s p)

@[reducible] noncomputable def ec53842_526_1_8042 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1427) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) ec53842_526_1_1427 ec53842_526_1_3673 (ec53842_526_1_7988 s)

@[reducible] noncomputable def ec53842_526_1_8043 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_1095) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) ec53842_526_1_1095 (ec53842_526_1_7100 s p) (ec53842_526_1_7887 s p)

@[reducible] noncomputable def ec53842_526_1_8049 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

@[reducible] noncomputable def ec53842_526_1_8052 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4352132950612665029178167202800) ec53842_526_1_1689 (ec53842_526_1_8027 s)

@[reducible] noncomputable def ec53842_526_1_8053 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1640) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1640 (ec53842_526_1_6760 s) (ec53842_526_1_7949 s B)

@[reducible] noncomputable def ec53842_526_1_8058 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1277) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1277 (ec53842_526_1_6522 s) (ec53842_526_1_7960 s p)

@[reducible] noncomputable def ec53842_526_1_8060 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_1591) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) ec53842_526_1_1591 (ec53842_526_1_6726 s) (ec53842_526_1_7957 s)

@[reducible] noncomputable def ec53842_526_1_8062 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1522) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1522 (ec53842_526_1_6523 s) (ec53842_526_1_7983 s)

@[reducible] noncomputable def ec53842_526_1_8063 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_1580) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) ec53842_526_1_1580 (ec53842_526_1_6726 s) (ec53842_526_1_7956 s)

@[reducible] noncomputable def ec53842_526_1_8064 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)

@[reducible] noncomputable def ec53842_526_1_8078 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1377) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1377 (ec53842_526_1_6523 s) (ec53842_526_1_7974 s)

@[reducible] noncomputable def ec53842_526_1_8082 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1441) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1441 (ec53842_526_1_6523 s) (ec53842_526_1_7984 s b inst)

@[reducible] noncomputable def ec53842_526_1_8086 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1661) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_6829 s (ec53842_526_1_7979 s p B)

@[reducible] noncomputable def ec53842_526_1_8088 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_1248) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) ec53842_526_1_1248 (ec53842_526_1_6918 s) (ec53842_526_1_7950 s)

@[reducible] noncomputable def ec53842_526_1_8089 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1439) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1439 (ec53842_526_1_6523 s) (ec53842_526_1_7991 s p)

@[reducible] noncomputable def ec53842_526_1_8091 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1394) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1394 (ec53842_526_1_6726 s) (ec53842_526_1_7961 s p)

@[reducible] noncomputable def ec53842_526_1_8092 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1581) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1581 (ec53842_526_1_6523 s) (ec53842_526_1_8005 s b inst)

@[reducible] noncomputable def ec53842_526_1_8093 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1693) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1693 (ec53842_526_1_6687 s) (ec53842_526_1_7968 s)

@[reducible] noncomputable def ec53842_526_1_8096 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1270) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9550513974955570480696532803200) ec53842_526_1_1270 (ec53842_526_1_6694 s) (ec53842_526_1_7990 s p)

@[reducible] noncomputable def ec53842_526_1_8099 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1398) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) ec53842_526_1_1398 (ec53842_526_1_6679 s) (ec53842_526_1_7993 s p)

@[reducible] noncomputable def ec53842_526_1_8101 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1564) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_7026 s B (ec53842_526_1_7969 s p)

@[reducible] noncomputable def ec53842_526_1_8102 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1687) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_1687 (ec53842_526_1_6522 s) (ec53842_526_1_8025 s b inst)

@[reducible] noncomputable def ec53842_526_1_8105 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s)

@[reducible] noncomputable def ec53842_526_1_8106 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s)

@[reducible] noncomputable def ec53842_526_1_8114 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1655) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_1655 (ec53842_526_1_6868 s) (ec53842_526_1_7975 s B)

@[reducible] noncomputable def ec53842_526_1_8123 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7673841750725358078882689837321420900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1548) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1548 (ec53842_526_1_6523 s) (ec53842_526_1_8036 s)

@[reducible] noncomputable def ec53842_526_1_8127 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1201) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1201 (ec53842_526_1_7372 s p) (ec53842_526_1_7903 s p B)

@[reducible] noncomputable def ec53842_526_1_8128 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1592) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1592 (ec53842_526_1_6826 s) (ec53842_526_1_7980 s p)

@[reducible] noncomputable def ec53842_526_1_8129 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1316) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) ec53842_526_1_1316 (ec53842_526_1_6862 s) (ec53842_526_1_7973 s p)

@[reducible] noncomputable def ec53842_526_1_8132 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1549) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1549 (ec53842_526_1_6726 s) (ec53842_526_1_8013 s)

@[reducible] noncomputable def ec53842_526_1_8135 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_837) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_837 (ec53842_526_1_6523 s) (ec53842_526_1_8029 s p B)

@[reducible] noncomputable def ec53842_526_1_8139 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_1484) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) ec53842_526_1_1484 (ec53842_526_1_7103 s p) (ec53842_526_1_7947 s p)

@[reducible] noncomputable def ec53842_526_1_8142 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1761) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_6504 B (ec53842_526_1_8086 s p B)

@[reducible] noncomputable def ec53842_526_1_8143 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1554) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) ec53842_526_1_1554 (ec53842_526_1_6523 s) (ec53842_526_1_8042 s)

@[reducible] noncomputable def ec53842_526_1_8144 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1399) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1399 (ec53842_526_1_6940 s) (ec53842_526_1_7978 s b inst)

@[reducible] noncomputable def ec53842_526_1_8145 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1192) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1192 (ec53842_526_1_6930 s B) (ec53842_526_1_7971 s B)

@[reducible] noncomputable def ec53842_526_1_8147 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1791) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1791 (ec53842_526_1_6445 B) (ec53842_526_1_8053 s B)

@[reducible] noncomputable def ec53842_526_1_8149 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1650) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1650 (ec53842_526_1_6749 s) (ec53842_526_1_8006 s)

@[reducible] noncomputable def ec53842_526_1_8152 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1672) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1672 (ec53842_526_1_6828 s) (ec53842_526_1_8009 s)

@[reducible] noncomputable def ec53842_526_1_8153 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1415) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1415 (ec53842_526_1_6473 s) (ec53842_526_1_8058 s p)

@[reducible] noncomputable def ec53842_526_1_8154 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1494) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1494 (ec53842_526_1_6680 s B) (ec53842_526_1_8039 s B)

@[reducible] noncomputable def ec53842_526_1_8157 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1501) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) ec53842_526_1_1501 (ec53842_526_1_6930 s B) (ec53842_526_1_7985 s)

@[reducible] noncomputable def ec53842_526_1_8161 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s)

@[reducible] noncomputable def ec53842_526_1_8162 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1411) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9550513974955570480696532803200) ec53842_526_1_1411 ec53842_526_1_1804 (ec53842_526_1_8096 s p)

@[reducible] noncomputable def ec53842_526_1_8164 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1304) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1304 (ec53842_526_1_6678 s) (ec53842_526_1_8041 s p)

@[reducible] noncomputable def ec53842_526_1_8168 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_1563) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) ec53842_526_1_1563 (ec53842_526_1_7103 s p) (ec53842_526_1_7982 s p)

@[reducible] noncomputable def ec53842_526_1_8170 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_1262) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) ec53842_526_1_1262 (ec53842_526_1_6797 p) (ec53842_526_1_8043 s p)

@[reducible] noncomputable def ec53842_526_1_8177 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594152550500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1571) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1571 (ec53842_526_1_6726 s) (ec53842_526_1_8078 s)

@[reducible] noncomputable def ec53842_526_1_8179 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1621) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1621 (ec53842_526_1_6726 s) (ec53842_526_1_8062 s)

@[reducible] noncomputable def ec53842_526_1_8180 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1586) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1586 (ec53842_526_1_6611 s) (ec53842_526_1_8091 s p)

@[reducible] noncomputable def ec53842_526_1_8181 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1530) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1530 (ec53842_526_1_6726 s) (ec53842_526_1_8089 s p)

@[reducible] noncomputable def ec53842_526_1_8184 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1542) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1542 (ec53842_526_1_6726 s) (ec53842_526_1_8082 s b inst)

@[reducible] noncomputable def ec53842_526_1_8185 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_1410) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) ec53842_526_1_1410 (ec53842_526_1_6720 s) (ec53842_526_1_8088 s)

@[reducible] noncomputable def ec53842_526_1_8186 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1537) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) ec53842_526_1_1537 (ec53842_526_1_6523 s) (ec53842_526_1_8099 s p)

@[reducible] noncomputable def ec53842_526_1_8188 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1686) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1686 (ec53842_526_1_6726 s) (ec53842_526_1_8092 s b inst)

@[reducible] noncomputable def ec53842_526_1_8189 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1476) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) ec53842_526_1_1476 (ec53842_526_1_6523 s) (ec53842_526_1_8129 s p)

@[reducible] noncomputable def ec53842_526_1_8190 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1661) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_6829 s (ec53842_526_1_8101 s p B)

@[reducible] noncomputable def ec53842_526_1_8194 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1748) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_1748 (ec53842_526_1_6647 s) (ec53842_526_1_8102 s b inst)

@[reducible] noncomputable def ec53842_526_1_8196 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1654) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1654 (ec53842_526_1_6593 s) (ec53842_526_1_8128 s p)

@[reducible] noncomputable def ec53842_526_1_8199 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1802) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1802 (ec53842_526_1_6544 s) (ec53842_526_1_8149 s)

@[reducible] noncomputable def ec53842_526_1_8200 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s)

@[reducible] noncomputable def ec53842_526_1_8201 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1745) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1745 (ec53842_526_1_6747 s) (ec53842_526_1_8093 s)

@[reducible] noncomputable def ec53842_526_1_8206 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_1545) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) ec53842_526_1_1545 (ec53842_526_1_6679 s) (ec53842_526_1_8139 s p)

@[reducible] noncomputable def ec53842_526_1_8208 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1186) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1186 (ec53842_526_1_6726 s) (ec53842_526_1_8135 s p B)

@[reducible] noncomputable def ec53842_526_1_8209 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1798) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_1798 (ec53842_526_1_6687 s) (ec53842_526_1_8114 s B)

@[reducible] noncomputable def ec53842_526_1_8214 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1594) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1594 (ec53842_526_1_6510 s) (ec53842_526_1_8154 s B)

@[reducible] noncomputable def ec53842_526_1_8216 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7673841750725358078882689837321420900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1652) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1652 (ec53842_526_1_6726 s) (ec53842_526_1_8123 s)

@[reducible] noncomputable def ec53842_526_1_8220 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1535) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9550513974955570480696532803200) ec53842_526_1_1535 (ec53842_526_1_6523 s) (ec53842_526_1_8162 s p)

@[reducible] noncomputable def ec53842_526_1_8221 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1810) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1810 (ec53842_526_1_6588 s) (ec53842_526_1_8152 s)

@[reducible] noncomputable def ec53842_526_1_8222 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1659) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) ec53842_526_1_1659 (ec53842_526_1_6726 s) (ec53842_526_1_8143 s)

@[reducible] noncomputable def ec53842_526_1_8223 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1390) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1390 (ec53842_526_1_6523 s) (ec53842_526_1_8164 s p)

@[reducible] noncomputable def ec53842_526_1_8224 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1582) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1582 (ec53842_526_1_6647 s) (ec53842_526_1_8153 s p)

@[reducible] noncomputable def ec53842_526_1_8225 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1552) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1552 (ec53842_526_1_6790 s) (ec53842_526_1_8144 s b inst)

@[reducible] noncomputable def ec53842_526_1_8226 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1872) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_1872 (ec53842_526_1_6753 s) (ec53842_526_1_8147 s B)

@[reducible] noncomputable def ec53842_526_1_8228 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1761) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_6504 B (ec53842_526_1_8190 s p B)

@[reducible] noncomputable def ec53842_526_1_8229 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_1470) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) ec53842_526_1_1470 (ec53842_526_1_6522 s) (ec53842_526_1_8170 s p)

@[reducible] noncomputable def ec53842_526_1_8230 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1303) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1303 (ec53842_526_1_6779 s) (ec53842_526_1_8145 s B)

@[reducible] noncomputable def ec53842_526_1_8234 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1790 (ec53842_526_1_8216 s)

@[reducible] noncomputable def ec53842_526_1_8243 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_1574) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) ec53842_526_1_1574 (ec53842_526_1_6522 s) (ec53842_526_1_8185 s)

@[reducible] noncomputable def ec53842_526_1_8248 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_1630) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) ec53842_526_1_1630 (ec53842_526_1_6762 p) (ec53842_526_1_8168 s p)

@[reducible] noncomputable def ec53842_526_1_8249 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1907) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2100 (ec53842_526_1_7130 s p) (ec53842_526_1_8142 s p B)

@[reducible] noncomputable def ec53842_526_1_8250 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1695) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1695 (ec53842_526_1_6554 p) (ec53842_526_1_8181 s p)

@[reducible] noncomputable def ec53842_526_1_8253 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1676) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) ec53842_526_1_1676 (ec53842_526_1_6726 s) (ec53842_526_1_8186 s p)

@[reducible] noncomputable def ec53842_526_1_8254 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1683) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1683 (ec53842_526_1_6717 s) (ec53842_526_1_8184 s b inst)

@[reducible] noncomputable def ec53842_526_1_8255 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1617) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1617 (ec53842_526_1_6523 s) (ec53842_526_1_8214 s B)

@[reducible] noncomputable def ec53842_526_1_8256 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1529) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) ec53842_526_1_1529 (ec53842_526_1_6726 s) (ec53842_526_1_8189 s p)

@[reducible] noncomputable def ec53842_526_1_8258 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1422) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1422 (ec53842_526_1_7539 s B) (ec53842_526_1_8012 s B)

@[reducible] noncomputable def ec53842_526_1_8260 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)

@[reducible] noncomputable def ec53842_526_1_8264 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1413) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1413 (ec53842_526_1_6445 B) (ec53842_526_1_8230 s B)

@[reducible] noncomputable def ec53842_526_1_8267 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)

@[reducible] noncomputable def ec53842_526_1_8268 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1775) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1775 (ec53842_526_1_7007 s B) (ec53842_526_1_8179 s)

@[reducible] noncomputable def ec53842_526_1_8269 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1780) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1780 (ec53842_526_1_6822 s) (ec53842_526_1_8188 s b inst)

@[reducible] noncomputable def ec53842_526_1_8270 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2034) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2034 (ec53842_526_1_6537 s) (ec53842_526_1_8226 s B)

@[reducible] noncomputable def ec53842_526_1_8280 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1913) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_1913 (ec53842_526_1_6753 s) (ec53842_526_1_8201 s)

@[reducible] noncomputable def ec53842_526_1_8282 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1907) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2100 (ec53842_526_1_6649 s) (ec53842_526_1_8228 s p B)

@[reducible] noncomputable def ec53842_526_1_8284 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_1914) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_1914 (ec53842_526_1_6680 s B) (ec53842_526_1_8209 s B)

@[reducible] noncomputable def ec53842_526_1_8287 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1627) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1627 (ec53842_526_1_6480 s) (ec53842_526_1_8224 s p)

@[reducible] noncomputable def ec53842_526_1_8292 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)

@[reducible] noncomputable def ec53842_526_1_8293 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1664) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1664 (ec53842_526_1_6523 s) (ec53842_526_1_8225 s b inst)

@[reducible] noncomputable def ec53842_526_1_8294 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1568) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1568 (ec53842_526_1_6726 s) (ec53842_526_1_8223 s p)

@[reducible] noncomputable def ec53842_526_1_8297 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_1928) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_1928 (ec53842_526_1_6866 s) (ec53842_526_1_8194 s b inst)

@[reducible] noncomputable def ec53842_526_1_8300 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2090) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_6584 s (ec53842_526_1_8249 s p B)

@[reducible] noncomputable def ec53842_526_1_8303 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_1633) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) ec53842_526_1_1633 (ec53842_526_1_6762 p) (ec53842_526_1_8206 s p)

@[reducible] noncomputable def ec53842_526_1_8316 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1692) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9550513974955570480696532803200) ec53842_526_1_1692 (ec53842_526_1_6726 s) (ec53842_526_1_8220 s p)

@[reducible] noncomputable def ec53842_526_1_8317 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_1567) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) ec53842_526_1_1567 (ec53842_526_1_6647 s) (ec53842_526_1_8229 s p)

@[reducible] noncomputable def ec53842_526_1_8321 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147138140822320538567311360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1727) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147138140822320538567311360) ec53842_526_1_1727 (ec53842_526_1_6814 s) (ec53842_526_1_8222 s)

@[reducible] noncomputable def ec53842_526_1_8322 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1353) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1353 (ec53842_526_1_6946 s B) (ec53842_526_1_8208 s p B)

@[reducible] noncomputable def ec53842_526_1_8325 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_1614) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) ec53842_526_1_1614 (ec53842_526_1_6647 s) (ec53842_526_1_8243 s)

@[reducible] noncomputable def ec53842_526_1_8332 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1880) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_1880 ec53842_526_1_180 (ec53842_526_1_8268 s B)

@[reducible] noncomputable def ec53842_526_1_8334 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p)

@[reducible] noncomputable def ec53842_526_1_8335 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9550513974955570480696532803200) ec53842_526_1_1813 (ec53842_526_1_8316 s p)

@[reducible] noncomputable def ec53842_526_1_8351 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2090) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_6584 s (ec53842_526_1_8282 s p B)

@[reducible] noncomputable def ec53842_526_1_8367 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s)

@[reducible] noncomputable def ec53842_526_1_8368 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1532) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1532 (ec53842_526_1_6502 s) (ec53842_526_1_8264 s B)

@[reducible] noncomputable def ec53842_526_1_8369 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1309) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1309 (ec53842_526_1_7494 s p B) (ec53842_526_1_8127 s p B)

@[reducible] noncomputable def ec53842_526_1_8370 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_2118) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) ec53842_526_1_2118 (ec53842_526_1_6510 s) (ec53842_526_1_8284 s B)

@[reducible] noncomputable def ec53842_526_1_8371 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1663) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1663 (ec53842_526_1_7347 s p) (ec53842_526_1_8180 s p)

@[reducible] noncomputable def ec53842_526_1_8379 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1783) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1783 (ec53842_526_1_6726 s) (ec53842_526_1_8255 s B)

@[reducible] noncomputable def ec53842_526_1_8386 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s)

@[reducible] noncomputable def ec53842_526_1_8390 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2077) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2077 (ec53842_526_1_6607 s) (ec53842_526_1_8280 s)

@[reducible] noncomputable def ec53842_526_1_8391 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1939) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_1939 (ec53842_526_1_6600 s) (ec53842_526_1_8269 s b inst)

@[reducible] noncomputable def ec53842_526_1_8393 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1593) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) ec53842_526_1_1593 (ec53842_526_1_7481 s B) (ec53842_526_1_8157 s B)

@[reducible] noncomputable def ec53842_526_1_8395 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2175) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_6804 s (ec53842_526_1_8300 s p B)

@[reducible] noncomputable def ec53842_526_1_8403 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1531) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1531 (ec53842_526_1_6754 s) (ec53842_526_1_8258 s B)

@[reducible] noncomputable def ec53842_526_1_8408 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2482 (ec53842_526_1_8395 s p B)

@[reducible] noncomputable def ec53842_526_1_8413 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1751) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1751 (ec53842_526_1_6675 s) (ec53842_526_1_8287 s p)

@[reducible] noncomputable def ec53842_526_1_8415 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2194) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2194 (ec53842_526_1_6717 s) (ec53842_526_1_8270 s B)

@[reducible] noncomputable def ec53842_526_1_8416 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1734) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1734 (ec53842_526_1_6726 s) (ec53842_526_1_8293 s b inst)

@[reducible] noncomputable def ec53842_526_1_8419 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1954) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_1954 (ec53842_526_1_7347 s p) (ec53842_526_1_8199 s)

@[reducible] noncomputable def ec53842_526_1_8421 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)

@[reducible] noncomputable def ec53842_526_1_8428 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)

@[reducible] noncomputable def ec53842_526_1_8443 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1744) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1744 (ec53842_526_1_7103 s p) (ec53842_526_1_8250 s p)

@[reducible] noncomputable def ec53842_526_1_8448 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_1624) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) ec53842_526_1_1624 (ec53842_526_1_6698 s) (ec53842_526_1_8317 s p)

@[reducible] noncomputable def ec53842_526_1_8458 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B)

@[reducible] noncomputable def ec53842_526_1_8459 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2184) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2184 ec53842_526_1_563 (ec53842_526_1_8390 s)

@[reducible] noncomputable def ec53842_526_1_8466 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2175) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_6804 s (ec53842_526_1_8351 s p B)

@[reducible] noncomputable def ec53842_526_1_8467 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1968) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_1968 (ec53842_526_1_7347 s p) (ec53842_526_1_8221 s)

@[reducible] noncomputable def ec53842_526_1_8470 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2482 (ec53842_526_1_8466 s p B)

@[reducible] noncomputable def ec53842_526_1_8473 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1449) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1449 (ec53842_526_1_6760 s) (ec53842_526_1_8322 s p B)

@[reducible] noncomputable def ec53842_526_1_8476 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1643) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) ec53842_526_1_1643 (ec53842_526_1_7103 s p) (ec53842_526_1_8256 s p)

@[reducible] noncomputable def ec53842_526_1_8488 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1491) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1491 (ec53842_526_1_6523 s) (ec53842_526_1_8369 s p B)

@[reducible] noncomputable def ec53842_526_1_8489 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2064) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_2064 (ec53842_526_1_6931 s) (ec53842_526_1_8297 s b inst)

@[reducible] noncomputable def ec53842_526_1_8492 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1665) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1665 (ec53842_526_1_7024 s B) (ec53842_526_1_8294 s p)

@[reducible] noncomputable def ec53842_526_1_8502 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p)

@[reducible] noncomputable def ec53842_526_1_8505 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1884 (ec53842_526_1_8443 s p)

@[reducible] noncomputable def ec53842_526_1_8527 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1647) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1647 (ec53842_526_1_6680 s B) (ec53842_526_1_8368 s B)

@[reducible] noncomputable def ec53842_526_1_8531 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s)

@[reducible] noncomputable def ec53842_526_1_8548 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1626) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) ec53842_526_1_1626 (ec53842_526_1_6791 s) (ec53842_526_1_8393 s B)

@[reducible] noncomputable def ec53842_526_1_8549 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1543) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1543 (ec53842_526_1_6445 B) (ec53842_526_1_8473 s p B)

@[reducible] noncomputable def ec53842_526_1_8551 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1940) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1940 (ec53842_526_1_6946 s B) (ec53842_526_1_8416 s b inst)

@[reducible] noncomputable def ec53842_526_1_8552 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1740) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1740 (ec53842_526_1_7627 s p) (ec53842_526_1_8196 s p)

@[reducible] noncomputable def ec53842_526_1_8554 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1595) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1595 (ec53842_526_1_6726 s) (ec53842_526_1_8488 s p B)

@[reducible] noncomputable def ec53842_526_1_8555 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1801) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1801 (ec53842_526_1_6510 s) (ec53842_526_1_8527 s B)

@[reducible] noncomputable def ec53842_526_1_8558 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2204) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_2204 (ec53842_526_1_6794 s) (ec53842_526_1_8489 s b inst)

@[reducible] noncomputable def ec53842_526_1_8560 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086856004400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1777) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086856004400) ec53842_526_1_1777 (ec53842_526_1_6762 p) (ec53842_526_1_8476 s p)

@[reducible] noncomputable def ec53842_526_1_8562 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2006) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2006 (ec53842_526_1_7352 s B) (ec53842_526_1_8332 s B)

@[reducible] noncomputable def ec53842_526_1_8563 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1908) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1908 (ec53842_526_1_7091 s) (ec53842_526_1_8413 s p)

@[reducible] noncomputable def ec53842_526_1_8564 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1754) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1754 (ec53842_526_1_6802 s B) (ec53842_526_1_8492 s p B)

@[reducible] noncomputable def ec53842_526_1_8570 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p)

@[reducible] noncomputable def ec53842_526_1_8572 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1816) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1816 (ec53842_526_1_7346 s p) (ec53842_526_1_8371 s p)

@[reducible] noncomputable def ec53842_526_1_8581 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1628) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1628 (ec53842_526_1_6608 s B) (ec53842_526_1_8549 s p B)

@[reducible] noncomputable def ec53842_526_1_8584 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1636) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1636 (ec53842_526_1_7352 s B) (ec53842_526_1_8403 s B)

@[reducible] noncomputable def ec53842_526_1_8585 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2036) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2036 (ec53842_526_1_7346 s p) (ec53842_526_1_8419 s p)

@[reducible] noncomputable def ec53842_526_1_8586 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2025) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2025 (ec53842_526_1_6482 s) (ec53842_526_1_8563 s p)

@[reducible] noncomputable def ec53842_526_1_8587 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2042) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2042 (ec53842_526_1_6760 s) (ec53842_526_1_8551 s B b inst)

@[reducible] noncomputable def ec53842_526_1_8588 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1964) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1964 (ec53842_526_1_6650 s) (ec53842_526_1_8555 s B)

@[reducible] noncomputable def ec53842_526_1_8589 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2015) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2015 (ec53842_526_1_7346 s p) (ec53842_526_1_8467 s p)

@[reducible] noncomputable def ec53842_526_1_8592 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1667) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1667 (ec53842_526_1_6946 s B) (ec53842_526_1_8554 s p B)

@[reducible] noncomputable def ec53842_526_1_8596 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

@[reducible] noncomputable def ec53842_526_1_8609 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1923) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_1923 (ec53842_526_1_7080 s p) (ec53842_526_1_8552 s p)

@[reducible] noncomputable def ec53842_526_1_8610 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1992) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_1992 (ec53842_526_1_6946 s B) (ec53842_526_1_8564 s p B)

@[reducible] noncomputable def ec53842_526_1_8612 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2244) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2244 (ec53842_526_1_6929 s) (ec53842_526_1_8562 s B)

@[reducible] noncomputable def ec53842_526_1_8614 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1807) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) ec53842_526_1_1807 (ec53842_526_1_7287 s B) (ec53842_526_1_8548 s B)

@[reducible] noncomputable def ec53842_526_1_8616 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2203) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2203 (ec53842_526_1_6445 B) (ec53842_526_1_8587 s B b inst)

@[reducible] noncomputable def ec53842_526_1_8617 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2414) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_2414 (ec53842_526_1_7170 s b inst) (ec53842_526_1_8558 s b inst)

@[reducible] noncomputable def ec53842_526_1_8618 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1755) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1755 (ec53842_526_1_6779 s) (ec53842_526_1_8584 s B)

@[reducible] noncomputable def ec53842_526_1_8619 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1910) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1910 (ec53842_526_1_6932 s) (ec53842_526_1_8572 s p)

@[reducible] noncomputable def ec53842_526_1_8621 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2242) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2242 (ec53842_526_1_6753 s) (ec53842_526_1_8585 s p)

@[reducible] noncomputable def ec53842_526_1_8624 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2009) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2009 (ec53842_526_1_7662 s p b inst) (ec53842_526_1_8391 s b inst)

@[reducible] noncomputable def ec53842_526_1_8625 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2161) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2161 (ec53842_526_1_6931 s) (ec53842_526_1_8586 s p)

@[reducible] noncomputable def ec53842_526_1_8626 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1742) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1742 (ec53842_526_1_6760 s) (ec53842_526_1_8592 s p B)

@[reducible] noncomputable def ec53842_526_1_8627 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1935) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) ec53842_526_1_1935 (ec53842_526_1_6479 s) (ec53842_526_1_8614 s B)

@[reducible] noncomputable def ec53842_526_1_8628 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2193) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2193 (ec53842_526_1_6932 s) (ec53842_526_1_8589 s p)

@[reducible] noncomputable def ec53842_526_1_8629 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1893) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_1893 (ec53842_526_1_6445 B) (ec53842_526_1_8618 s B)

@[reducible] noncomputable def ec53842_526_1_8630 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2099) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2099 (ec53842_526_1_6760 s) (ec53842_526_1_8610 s p B)

@[reducible] noncomputable def ec53842_526_1_8631 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1759) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1759 (ec53842_526_1_7266 s p) (ec53842_526_1_8581 s p B)

@[reducible] noncomputable def ec53842_526_1_8633 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

@[reducible] noncomputable def ec53842_526_1_8640 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2373) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2373 (ec53842_526_1_6946 s B) (ec53842_526_1_8612 s B)

@[reducible] noncomputable def ec53842_526_1_8648 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2039) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2039 (ec53842_526_1_6789 s) (ec53842_526_1_8619 s p)

@[reducible] noncomputable def ec53842_526_1_8649 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2493) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_2493 (ec53842_526_1_6806 b inst) (ec53842_526_1_8617 s b inst)

@[reducible] noncomputable def ec53842_526_1_8650 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1901) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_1901 (ec53842_526_1_6445 B) (ec53842_526_1_8626 s p B)

@[reducible] noncomputable def ec53842_526_1_8652 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2358) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2358 (ec53842_526_1_6932 s) (ec53842_526_1_8621 s p)

@[reducible] noncomputable def ec53842_526_1_8653 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2178) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2178 (ec53842_526_1_6445 B) (ec53842_526_1_8630 s p B)

@[reducible] noncomputable def ec53842_526_1_8655 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2336) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2336 (ec53842_526_1_7165 s b inst) (ec53842_526_1_8616 s B b inst)

@[reducible] noncomputable def ec53842_526_1_8656 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1976) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1976 (ec53842_526_1_6537 s) (ec53842_526_1_8631 s p B)

@[reducible] noncomputable def ec53842_526_1_8659 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2349) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2349 (ec53842_526_1_6753 s) (ec53842_526_1_8628 s p)

@[reducible] noncomputable def ec53842_526_1_8660 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2007) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2007 (ec53842_526_1_6775 s) (ec53842_526_1_8629 s B)

@[reducible] noncomputable def ec53842_526_1_8661 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2027) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2027 (ec53842_526_1_7353 s p) (ec53842_526_1_8609 s p)

@[reducible] noncomputable def ec53842_526_1_8662 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2594) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_2594 (ec53842_526_1_6707 s) (ec53842_526_1_8649 s b inst)

@[reducible] noncomputable def ec53842_526_1_8663 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2083) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2083 (ec53842_526_1_6608 s B) (ec53842_526_1_8650 s p B)

@[reducible] noncomputable def ec53842_526_1_8665 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2026) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2026 (ec53842_526_1_6486 s B) (ec53842_526_1_8656 s p B)

@[reducible] noncomputable def ec53842_526_1_8667 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2248) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2248 (ec53842_526_1_7251 s b inst) (ec53842_526_1_8624 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8668 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2552) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2552 (ec53842_526_1_6930 s B) (ec53842_526_1_8640 s B)

@[reducible] noncomputable def ec53842_526_1_8669 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2173) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2173 (ec53842_526_1_6922 s p) (ec53842_526_1_8648 s p)

@[reducible] noncomputable def ec53842_526_1_8670 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2487) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2487 (ec53842_526_1_6536 s) (ec53842_526_1_8659 s p)

@[reducible] noncomputable def ec53842_526_1_8672 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2224) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2224 (ec53842_526_1_6498 s) (ec53842_526_1_8660 s B)

@[reducible] noncomputable def ec53842_526_1_8673 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2467) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2467 (ec53842_526_1_6789 s) (ec53842_526_1_8652 s p)

@[reducible] noncomputable def ec53842_526_1_8674 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2388) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2388 (ec53842_526_1_7341 s p) (ec53842_526_1_8625 s p)

@[reducible] noncomputable def ec53842_526_1_8675 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2216) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2216 (ec53842_526_1_6544 s) (ec53842_526_1_8661 s p)

@[reducible] noncomputable def ec53842_526_1_8676 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2732) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_2732 (ec53842_526_1_6469 s) (ec53842_526_1_8662 s b inst)

@[reducible] noncomputable def ec53842_526_1_8681 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2177) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2177 (ec53842_526_1_6717 s) (ec53842_526_1_8665 s p B)

@[reducible] noncomputable def ec53842_526_1_8682 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2507) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2507 (ec53842_526_1_7209 s b inst) (ec53842_526_1_8655 s B b inst)

@[reducible] noncomputable def ec53842_526_1_8683 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2584) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2584 (ec53842_526_1_6779 s) (ec53842_526_1_8668 s B)

@[reducible] noncomputable def ec53842_526_1_8684 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2650) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2650 (ec53842_526_1_6789 s) (ec53842_526_1_8670 s p)

@[reducible] noncomputable def ec53842_526_1_8685 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2862) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_2862 (ec53842_526_1_6480 s) (ec53842_526_1_8676 s b inst)

@[reducible] noncomputable def ec53842_526_1_8686 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)

@[reducible] noncomputable def ec53842_526_1_8688 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2376) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2376 (ec53842_526_1_7346 s p) (ec53842_526_1_8653 s p B)

@[reducible] noncomputable def ec53842_526_1_8701 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2633) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2633 (ec53842_526_1_6922 s p) (ec53842_526_1_8673 s p)

@[reducible] noncomputable def ec53842_526_1_8702 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2325) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2325 (ec53842_526_1_6929 s) (ec53842_526_1_8672 s B)

@[reducible] noncomputable def ec53842_526_1_8703 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2315) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2315 (ec53842_526_1_6956 s p) (ec53842_526_1_8675 s p)

@[reducible] noncomputable def ec53842_526_1_8704 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2729) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2729 (ec53842_526_1_6445 B) (ec53842_526_1_8683 s B)

@[reducible] noncomputable def ec53842_526_1_8705 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2625) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2625 (ec53842_526_1_6537 s) (ec53842_526_1_8682 s B b inst)

@[reducible] noncomputable def ec53842_526_1_8707 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2167) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2167 (ec53842_526_1_7266 s p) (ec53842_526_1_8663 s p B)

@[reducible] noncomputable def ec53842_526_1_8708 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2748) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2748 (ec53842_526_1_6679 s) (ec53842_526_1_8684 s p)

@[reducible] noncomputable def ec53842_526_1_8709 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2292) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2292 (ec53842_526_1_7353 s p) (ec53842_526_1_8667 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8711 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2985) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) ec53842_526_1_2985 (ec53842_526_1_6675 s) (ec53842_526_1_8685 s b inst)

@[reducible] noncomputable def ec53842_526_1_8712 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2477) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2477 (ec53842_526_1_6497 s) (ec53842_526_1_8703 s p)

@[reducible] noncomputable def ec53842_526_1_8713 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2344) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2344 (ec53842_526_1_7372 s p) (ec53842_526_1_8669 s p)

@[reducible] noncomputable def ec53842_526_1_8714 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2542) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2542 (ec53842_526_1_7350 s p) (ec53842_526_1_8674 s p)

@[reducible] noncomputable def ec53842_526_1_8715 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2342) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2342 (ec53842_526_1_6537 s) (ec53842_526_1_8707 s p B)

@[reducible] noncomputable def ec53842_526_1_8717 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2503) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2503 (ec53842_526_1_6956 s p) (ec53842_526_1_8688 s p B)

@[reducible] noncomputable def ec53842_526_1_8718 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

@[reducible] noncomputable def ec53842_526_1_8738 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2857) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2857 (ec53842_526_1_6772 s) (ec53842_526_1_8704 s B)

@[reducible] noncomputable def ec53842_526_1_8739 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2506) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2506 (ec53842_526_1_6946 s B) (ec53842_526_1_8702 s B)

@[reducible] noncomputable def ec53842_526_1_8740 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2786) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2786 (ec53842_526_1_6772 s) (ec53842_526_1_8705 s B b inst)

@[reducible] noncomputable def ec53842_526_1_8741 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2505) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2505 (ec53842_526_1_6536 s) (ec53842_526_1_8709 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8742 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2517) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2517 (ec53842_526_1_6486 s B) (ec53842_526_1_8715 s p B)

@[reducible] noncomputable def ec53842_526_1_8744 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2895) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2895 (ec53842_526_1_6922 s p) (ec53842_526_1_8708 s p)

@[reducible] noncomputable def ec53842_526_1_8746 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2767) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2767 (ec53842_526_1_7266 s p) (ec53842_526_1_8701 s p)

@[reducible] noncomputable def ec53842_526_1_8747 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2655) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2655 (ec53842_526_1_6502 s) (ec53842_526_1_8739 s B)

@[reducible] noncomputable def ec53842_526_1_8750 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2599) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2599 (ec53842_526_1_6916 s) (ec53842_526_1_8714 s p)

@[reducible] noncomputable def ec53842_526_1_8751 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2525) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2525 (ec53842_526_1_6987 s p) (ec53842_526_1_8713 s p)

@[reducible] noncomputable def ec53842_526_1_8752 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2605) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2605 (ec53842_526_1_6932 s) (ec53842_526_1_8717 s p B)

@[reducible] noncomputable def ec53842_526_1_8753 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2995) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2995 (ec53842_526_1_6760 s) (ec53842_526_1_8738 s B)

@[reducible] noncomputable def ec53842_526_1_8754 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2596 (ec53842_526_1_8751 s p)

@[reducible] noncomputable def ec53842_526_1_8761 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2869) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2869 (ec53842_526_1_6952 s) (ec53842_526_1_8740 s B b inst)

@[reducible] noncomputable def ec53842_526_1_8769 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2644) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2644 (ec53842_526_1_6717 s) (ec53842_526_1_8742 s p B)

@[reducible] noncomputable def ec53842_526_1_8772 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2712) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2712 (ec53842_526_1_6496 s) (ec53842_526_1_8747 s B)

@[reducible] noncomputable def ec53842_526_1_8775 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2639) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2639 (ec53842_526_1_7266 s p) (ec53842_526_1_8712 s p)

@[reducible] noncomputable def ec53842_526_1_8776 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2597) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2597 (ec53842_526_1_7132 s b inst) (ec53842_526_1_8741 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8777 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2701) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2701 (ec53842_526_1_6537 s) (ec53842_526_1_8752 s p B)

@[reducible] noncomputable def ec53842_526_1_8778 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3066) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3066 (ec53842_526_1_6502 s) (ec53842_526_1_8753 s B)

@[reducible] noncomputable def ec53842_526_1_8782 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2764) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2764 (ec53842_526_1_6794 s) (ec53842_526_1_8750 s p)

@[reducible] noncomputable def ec53842_526_1_8784 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2828) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2828 (ec53842_526_1_6987 s p) (ec53842_526_1_8746 s p)

@[reducible] noncomputable def ec53842_526_1_8785 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2721) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2721 (ec53842_526_1_6483 s) (ec53842_526_1_8775 s p)

@[reducible] noncomputable def ec53842_526_1_8786 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3015) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3015 (ec53842_526_1_6728 s) (ec53842_526_1_8761 s B b inst)

@[reducible] noncomputable def ec53842_526_1_8788 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2719) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2719 (ec53842_526_1_6497 s) (ec53842_526_1_8776 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8791 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2993 (ec53842_526_1_8784 s p)

@[reducible] noncomputable def ec53842_526_1_8796 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3169) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3169 (ec53842_526_1_6537 s) (ec53842_526_1_8778 s B)

@[reducible] noncomputable def ec53842_526_1_8806 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2889) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2889 (ec53842_526_1_6772 s) (ec53842_526_1_8772 s B)

@[reducible] noncomputable def ec53842_526_1_8809 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)

@[reducible] noncomputable def ec53842_526_1_8811 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2964) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2964 (ec53842_526_1_7266 s p) (ec53842_526_1_8744 s p)

@[reducible] noncomputable def ec53842_526_1_8816 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2863) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2863 (ec53842_526_1_6717 s) (ec53842_526_1_8777 s p B)

@[reducible] noncomputable def ec53842_526_1_8828 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)

@[reducible] noncomputable def ec53842_526_1_8844 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B)

@[reducible] noncomputable def ec53842_526_1_8859 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2763) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2763 (ec53842_526_1_7346 s p) (ec53842_526_1_8769 s p B)

@[reducible] noncomputable def ec53842_526_1_8860 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2868) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2868 (ec53842_526_1_6922 s p) (ec53842_526_1_8785 s p)

@[reducible] noncomputable def ec53842_526_1_8861 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2939) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2939 (ec53842_526_1_6760 s) (ec53842_526_1_8806 s B)

@[reducible] noncomputable def ec53842_526_1_8863 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3116) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3116 (ec53842_526_1_6987 s p) (ec53842_526_1_8811 s p)

@[reducible] noncomputable def ec53842_526_1_8864 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2970) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2970 ec53842_526_1_1804 (ec53842_526_1_8860 s p)

@[reducible] noncomputable def ec53842_526_1_8865 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2878) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2878 (ec53842_526_1_7281 s p) (ec53842_526_1_8782 s p)

@[reducible] noncomputable def ec53842_526_1_8871 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p)

@[reducible] noncomputable def ec53842_526_1_8875 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3130) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3130 (ec53842_526_1_6537 s) (ec53842_526_1_8861 s B)

@[reducible] noncomputable def ec53842_526_1_8877 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)

@[reducible] noncomputable def ec53842_526_1_8893 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2865) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2865 (ec53842_526_1_7266 s p) (ec53842_526_1_8788 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8900 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2837) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2837 (ec53842_526_1_6932 s) (ec53842_526_1_8859 s p B)

@[reducible] noncomputable def ec53842_526_1_8902 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3198) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3198 (ec53842_526_1_6728 s) (ec53842_526_1_8875 s B)

@[reducible] noncomputable def ec53842_526_1_8903 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3022) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3022 (ec53842_526_1_6679 s) (ec53842_526_1_8893 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8910 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3126) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3126 (ec53842_526_1_7346 s p) (ec53842_526_1_8864 s p)

@[reducible] noncomputable def ec53842_526_1_8911 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2942) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2942 (ec53842_526_1_6922 s p) (ec53842_526_1_8900 s p B)

@[reducible] noncomputable def ec53842_526_1_8912 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3310) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3310 (ec53842_526_1_6721 s) (ec53842_526_1_8902 s B)

@[reducible] noncomputable def ec53842_526_1_8913 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3092) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3092 (ec53842_526_1_6885 b inst) (ec53842_526_1_8903 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8917 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3237) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3237 (ec53842_526_1_6932 s) (ec53842_526_1_8910 s p)

@[reducible] noncomputable def ec53842_526_1_8918 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3426) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3426 (ec53842_526_1_6862 s) (ec53842_526_1_8912 s B)

@[reducible] noncomputable def ec53842_526_1_8919 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3062) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3062 (ec53842_526_1_6987 s p) (ec53842_526_1_8911 s p B)

@[reducible] noncomputable def ec53842_526_1_8920 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3483) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3483 ec53842_526_1_1804 (ec53842_526_1_8918 s B)

@[reducible] noncomputable def ec53842_526_1_8925 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3303) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3303 (ec53842_526_1_6659 s) (ec53842_526_1_8917 s p)

@[reducible] noncomputable def ec53842_526_1_8926 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3167) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3167 (ec53842_526_1_6659 s) (ec53842_526_1_8919 s p B)

@[reducible] noncomputable def ec53842_526_1_8931 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3208) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3208 (ec53842_526_1_7347 s p) (ec53842_526_1_8913 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8932 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3588) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3588 (ec53842_526_1_6634 s) (ec53842_526_1_8920 s B)

@[reducible] noncomputable def ec53842_526_1_8933 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3417) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3417 (ec53842_526_1_6678 s) (ec53842_526_1_8925 s p)

@[reducible] noncomputable def ec53842_526_1_8934 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3321) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3321 (ec53842_526_1_6678 s) (ec53842_526_1_8926 s p B)

@[reducible] noncomputable def ec53842_526_1_8935 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3281) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3281 (ec53842_526_1_6483 s) (ec53842_526_1_8931 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8938 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3620) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3620 (ec53842_526_1_6790 s) (ec53842_526_1_8932 s B)

@[reducible] noncomputable def ec53842_526_1_8941 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)

@[reducible] noncomputable def ec53842_526_1_8947 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3398) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3398 (ec53842_526_1_6569 b inst) (ec53842_526_1_8935 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8959 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3497) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3497 (ec53842_526_1_6868 s) (ec53842_526_1_8933 s p)

@[reducible] noncomputable def ec53842_526_1_8967 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3453) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3453 (ec53842_526_1_6753 s) (ec53842_526_1_8947 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8969 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3548) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3548 (ec53842_526_1_6687 s) (ec53842_526_1_8959 s p)

@[reducible] noncomputable def ec53842_526_1_8971 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3414) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3414 (ec53842_526_1_7347 s p) (ec53842_526_1_8934 s p B)

@[reducible] noncomputable def ec53842_526_1_8979 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)

@[reducible] noncomputable def ec53842_526_1_8995 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)

@[reducible] noncomputable def ec53842_526_1_9012 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3539) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3539 (ec53842_526_1_7156 s b inst) (ec53842_526_1_8967 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9021 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3653) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3653 (ec53842_526_1_6803 b inst) (ec53842_526_1_9012 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9033 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3700) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3700 (ec53842_526_1_7172 s b inst) (ec53842_526_1_9021 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9035 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3855) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3855 ec53842_526_1_1804 (ec53842_526_1_9033 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9039 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3901) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3901 (ec53842_526_1_6789 s) (ec53842_526_1_9035 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9048 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3954) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3954 (ec53842_526_1_7346 s p) (ec53842_526_1_9039 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9056 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4048) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4048 (ec53842_526_1_6932 s) (ec53842_526_1_9048 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9059 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4084) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4084 (ec53842_526_1_6646 b inst) (ec53842_526_1_9056 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9062 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4154) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4154 (ec53842_526_1_6728 s) (ec53842_526_1_9059 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9064 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4214) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4214 (ec53842_526_1_6721 s) (ec53842_526_1_9062 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9073 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4288) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4288 (ec53842_526_1_6922 s p) (ec53842_526_1_9064 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9080 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4340) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4340 (ec53842_526_1_6987 s p) (ec53842_526_1_9073 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9081 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4383) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4383 ec53842_526_1_364 (ec53842_526_1_9080 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9084 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)

@[reducible] noncomputable def ec53842_526_1_10051 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_110) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7466 s B

@[reducible] noncomputable def ec53842_526_1_10052 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7119 s B

@[reducible] noncomputable def ec53842_526_1_10057 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_830) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7939 s B

@[reducible] noncomputable def ec53842_526_1_10059 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_703) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7852 s B

@[reducible] noncomputable def ec53842_526_1_10061 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_455) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7696 s B

@[reducible] noncomputable def ec53842_526_1_10065 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8033 s B

@[reducible] noncomputable def ec53842_526_1_10068 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_203) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7560 s B

@[reducible] noncomputable def ec53842_526_1_10886 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1300) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8039 s B

@[reducible] noncomputable def ec53842_526_1_10957 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1501) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8157 s B

@[reducible] noncomputable def ec53842_526_1_11024 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7511 s B

@[reducible] noncomputable def ec53842_526_1_11030 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1532) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8368 s B

@[reducible] noncomputable def ec53842_526_1_11033 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_110) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7606 s B

@[reducible] noncomputable def ec53842_526_1_11036 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8049 s B

@[reducible] noncomputable def ec53842_526_1_11054 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_110) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11033 s B

@[reducible] noncomputable def ec53842_526_1_11058 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11024 s B

@[reducible] noncomputable def ec53842_526_1_11069 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1532) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11030 s B

@[reducible] noncomputable def ec53842_526_1_11078 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11036 s B

@[reducible] noncomputable def ec53842_526_1_11125 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1075) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7990 s p

@[reducible] noncomputable def ec53842_526_1_11141 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1394) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8091 s p

@[reducible] noncomputable def ec53842_526_1_11147 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1586) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8180 s p

@[reducible] noncomputable def ec53842_526_1_11162 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8505 s p

@[reducible] noncomputable def ec53842_526_1_11165 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_443) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7694 s p

@[reducible] noncomputable def ec53842_526_1_11167 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2173) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8669 s p

@[reducible] noncomputable def ec53842_526_1_11179 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1751) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8413 s p

@[reducible] noncomputable def ec53842_526_1_11192 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7099 s B

@[reducible] noncomputable def ec53842_526_1_11194 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7578 s B

@[reducible] noncomputable def ec53842_526_1_11195 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7460 s B

@[reducible] noncomputable def ec53842_526_1_11207 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1734) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8416 s b inst

@[reducible] noncomputable def ec53842_526_1_11226 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2042) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8587 s B b inst

@[reducible] noncomputable def ec53842_526_1_11246 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1332) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7993 s p

@[reducible] noncomputable def ec53842_526_1_11327 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7321 s p

@[reducible] noncomputable def ec53842_526_1_11337 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_243) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_7611 s p B

@[reducible] noncomputable def ec53842_526_1_11341 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1186) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8208 s p B

@[reducible] noncomputable def ec53842_526_1_11363 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_11327 s p

@[reducible] noncomputable def ec53842_526_1_11375 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_243) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11337 s p B

@[reducible] noncomputable def ec53842_526_1_11380 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1186) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11341 s p B

@[reducible] noncomputable def ec53842_526_1_11404 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_801) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7721 s p

namespace Engine

@[reducible] noncomputable def ec53842_1252_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_16 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_89 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_97 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_101 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_122 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_136 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_141 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_182 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_201 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_212 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_225 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850008) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_293 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_346 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_30

@[reducible] noncomputable def ec53842_1252_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_241

@[reducible] noncomputable def ec53842_1252_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_163

@[reducible] noncomputable def ec53842_1252_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_318

@[reducible] noncomputable def ec53842_1252_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85

@[reducible] noncomputable def ec53842_1252_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_150

@[reducible] noncomputable def ec53842_1252_1_388 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) ec53842_1252_1_314 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec53842_1252_1_314) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec53842_1252_1_314

@[reducible] noncomputable def ec53842_1252_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_279

@[reducible] noncomputable def ec53842_1252_1_397 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_144) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) ec53842_1252_1_144

@[reducible] noncomputable def ec53842_1252_1_400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_262

@[reducible] noncomputable def ec53842_1252_1_404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec53842_1252_1_231

@[reducible] noncomputable def ec53842_1252_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_315

@[reducible] noncomputable def ec53842_1252_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_77

@[reducible] noncomputable def ec53842_1252_1_417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) ec53842_1252_1_196

@[reducible] noncomputable def ec53842_1252_1_421 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_77) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_77

@[reducible] noncomputable def ec53842_1252_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850008) ec53842_1252_1_228

@[reducible] noncomputable def ec53842_1252_1_425 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) ec53842_1252_1_285 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_285) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11968365614184828830239969700) ec53842_1252_1_285

@[reducible] noncomputable def ec53842_1252_1_427 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_195 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_195) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_195

@[reducible] noncomputable def ec53842_1252_1_433 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) ec53842_1252_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec53842_1252_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) ec53842_1252_1_40

@[reducible] noncomputable def ec53842_1252_1_434 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_262 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_262) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) ec53842_1252_1_262

@[reducible] noncomputable def ec53842_1252_1_435 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec53842_1252_1_85

@[reducible] noncomputable def ec53842_1252_1_440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_1252_1_120

@[reducible] noncomputable def ec53842_1252_1_443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) ec53842_1252_1_167

@[reducible] noncomputable def ec53842_1252_1_445 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec53842_1252_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_163) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec53842_1252_1_163

@[reducible] noncomputable def ec53842_1252_1_447 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850008) ec53842_1252_1_228 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850008) ec53842_1252_1_228) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850008) ec53842_1252_1_228

@[reducible] noncomputable def ec53842_1252_1_451 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) ec53842_1252_1_241 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_241) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) ec53842_1252_1_241

@[reducible] noncomputable def ec53842_1252_1_454 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_318 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_318) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_318

@[reducible] noncomputable def ec53842_1252_1_461 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_90) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) ec53842_1252_1_90

@[reducible] noncomputable def ec53842_1252_1_464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69

@[reducible] noncomputable def ec53842_1252_1_468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_159

@[reducible] noncomputable def ec53842_1252_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_90

@[reducible] noncomputable def ec53842_1252_1_473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_285

@[reducible] noncomputable def ec53842_1252_1_475 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_316 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_316) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_316

@[reducible] noncomputable def ec53842_1252_1_491 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec53842_1252_1_231 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec53842_1252_1_231) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec53842_1252_1_231

@[reducible] noncomputable def ec53842_1252_1_492 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec53842_1252_1_40

@[reducible] noncomputable def ec53842_1252_1_493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_144

@[reducible] noncomputable def ec53842_1252_1_500 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_119

@[reducible] noncomputable def ec53842_1252_1_504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_195

@[reducible] noncomputable def ec53842_1252_1_509 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_150) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_1252_1_150

@[reducible] noncomputable def ec53842_1252_1_510 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec53842_1252_1_217 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_1252_1_217) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec53842_1252_1_217

@[reducible] noncomputable def ec53842_1252_1_511 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec53842_1252_1_69

@[reducible] noncomputable def ec53842_1252_1_519 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62

@[reducible] noncomputable def ec53842_1252_1_523 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec53842_1252_1_159 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_159) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec53842_1252_1_159

@[reducible] noncomputable def ec53842_1252_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec53842_1252_1_314

@[reducible] noncomputable def ec53842_1252_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_177

@[reducible] noncomputable def ec53842_1252_1_531 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_1252_1_120) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec53842_1252_1_120

@[reducible] noncomputable def ec53842_1252_1_539 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec53842_1252_1_62

@[reducible] noncomputable def ec53842_1252_1_546 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_315 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_315) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec53842_1252_1_315

@[reducible] noncomputable def ec53842_1252_1_549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_1252_1_217

@[reducible] noncomputable def ec53842_1252_1_553 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53842_1252_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132

@[reducible] noncomputable def ec53842_1252_1_554 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_316

@[reducible] noncomputable def ec53842_1252_1_555 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_279 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_279) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_279

@[reducible] noncomputable def ec53842_1252_1_556 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_119) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) ec53842_1252_1_119

@[reducible] noncomputable def ec53842_1252_1_632 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_500

@[reducible] noncomputable def ec53842_1252_1_639 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850008) ec53842_1252_1_422 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850008) ec53842_1252_1_422

@[reducible] noncomputable def ec53842_1252_1_640 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) ec53842_1252_1_524 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_1252_1_524

@[reducible] noncomputable def ec53842_1252_1_646 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_440 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440

@[reducible] noncomputable def ec53842_1252_1_647 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464

@[reducible] noncomputable def ec53842_1252_1_649 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_406 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_406) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec53842_1252_1_406

@[reducible] noncomputable def ec53842_1252_1_650 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_400 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_400) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) ec53842_1252_1_400

@[reducible] noncomputable def ec53842_1252_1_654 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_470 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_470) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) ec53842_1252_1_470

@[reducible] noncomputable def ec53842_1252_1_660 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_504 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_504) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_504

@[reducible] noncomputable def ec53842_1252_1_670 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_493 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_493) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) ec53842_1252_1_493

@[reducible] noncomputable def ec53842_1252_1_677 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_554 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_554) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_554

@[reducible] noncomputable def ec53842_1252_1_681 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_395

@[reducible] noncomputable def ec53842_1252_1_684 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec53842_1252_1_519

@[reducible] noncomputable def ec53842_1252_1_694 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_473

@[reducible] noncomputable def ec53842_1252_1_698 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_493

@[reducible] noncomputable def ec53842_1252_1_707 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_416 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_416) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_416

@[reducible] noncomputable def ec53842_1252_1_708 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346

@[reducible] noncomputable def ec53842_1252_1_715 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_406

@[reducible] noncomputable def ec53842_1252_1_716 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) ec53842_1252_1_353 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_353) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) ec53842_1252_1_353

@[reducible] noncomputable def ec53842_1252_1_717 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_1252_1_549

@[reducible] noncomputable def ec53842_1252_1_721 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_500 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_500) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) ec53842_1252_1_500

@[reducible] noncomputable def ec53842_1252_1_726 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) ec53842_1252_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) ec53842_1252_1_417) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2319450368) ec53842_1252_1_417

@[reducible] noncomputable def ec53842_1252_1_728 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_364) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_364

@[reducible] noncomputable def ec53842_1252_1_731 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_468

@[reducible] noncomputable def ec53842_1252_1_744 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519

@[reducible] noncomputable def ec53842_1252_1_745 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_470

@[reducible] noncomputable def ec53842_1252_1_754 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec53842_1252_1_356 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_356) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec53842_1252_1_356

@[reducible] noncomputable def ec53842_1252_1_766 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_387 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_387) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_1252_1_387

@[reducible] noncomputable def ec53842_1252_1_768 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_554

@[reducible] noncomputable def ec53842_1252_1_769 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_387

@[reducible] noncomputable def ec53842_1252_1_770 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_353

@[reducible] noncomputable def ec53842_1252_1_771 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519

@[reducible] noncomputable def ec53842_1252_1_773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378

@[reducible] noncomputable def ec53842_1252_1_780 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) ec53842_1252_1_417

@[reducible] noncomputable def ec53842_1252_1_786 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec53842_1252_1_404 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec53842_1252_1_404) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec53842_1252_1_404

@[reducible] noncomputable def ec53842_1252_1_791 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec53842_1252_1_346

@[reducible] noncomputable def ec53842_1252_1_802 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec53842_1252_1_404

@[reducible] noncomputable def ec53842_1252_1_807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_529

@[reducible] noncomputable def ec53842_1252_1_810 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_504

@[reducible] noncomputable def ec53842_1252_1_814 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec53842_1252_1_492

@[reducible] noncomputable def ec53842_1252_1_818 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) ec53842_1252_1_443

@[reducible] noncomputable def ec53842_1252_1_820 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec53842_1252_1_549 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_1252_1_549) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec53842_1252_1_549

@[reducible] noncomputable def ec53842_1252_1_823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_356

@[reducible] noncomputable def ec53842_1252_1_824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_400

@[reducible] noncomputable def ec53842_1252_1_841 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_464 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec53842_1252_1_464

@[reducible] noncomputable def ec53842_1252_1_846 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_364

@[reducible] noncomputable def ec53842_1252_1_852 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec53842_1252_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_468) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec53842_1252_1_468

@[reducible] noncomputable def ec53842_1252_1_1000 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_818

@[reducible] noncomputable def ec53842_1252_1_1003 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_715 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_715) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec53842_1252_1_715

@[reducible] noncomputable def ec53842_1252_1_1026 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) ec53842_1252_1_770 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec53842_1252_1_770

@[reducible] noncomputable def ec53842_1252_1_1033 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_731

@[reducible] noncomputable def ec53842_1252_1_1035 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (C : Nat) ↦ ec53842_1252_1_225 (ec53842_1252_1_338 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_1066 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_698

@[reducible] noncomputable def ec53842_1252_1_1077 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_632

@[reducible] noncomputable def ec53842_1252_1_1078 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) ec53842_1252_1_814 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4718596) ec53842_1252_1_814

@[reducible] noncomputable def ec53842_1252_1_1088 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_632) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) ec53842_1252_1_632

@[reducible] noncomputable def ec53842_1252_1_1091 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_846

@[reducible] noncomputable def ec53842_1252_1_1092 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec53842_1252_1_717 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec53842_1252_1_717

@[reducible] noncomputable def ec53842_1252_1_1108 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_846 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_846) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_846

@[reducible] noncomputable def ec53842_1252_1_1110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_694

@[reducible] noncomputable def ec53842_1252_1_1118 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec53842_1252_1_731 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_731) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec53842_1252_1_731

@[reducible] noncomputable def ec53842_1252_1_1123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_715

@[reducible] noncomputable def ec53842_1252_1_1125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_810

@[reducible] noncomputable def ec53842_1252_1_1143 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_647) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec53842_1252_1_647

@[reducible] noncomputable def ec53842_1252_1_1152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708

@[reducible] noncomputable def ec53842_1252_1_1169 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_681 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_681) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_681

@[reducible] noncomputable def ec53842_1252_1_1174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec53842_1252_1_802 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec53842_1252_1_802

@[reducible] noncomputable def ec53842_1252_1_1195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744

@[reducible] noncomputable def ec53842_1252_1_1203 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) ec53842_1252_1_694 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_694) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11968365614184828830239969700) ec53842_1252_1_694

@[reducible] noncomputable def ec53842_1252_1_1211 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (C : Nat) ↦ ec53842_1252_1_293 (ec53842_1252_1_338 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec53842_1252_1_1213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_807

@[reducible] noncomputable def ec53842_1252_1_1215 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_745 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_745) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) ec53842_1252_1_745

@[reducible] noncomputable def ec53842_1252_1_1217 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (C : Nat) ↦ ec53842_1252_1_539 (ec53842_1252_1_338 C)

@[reducible] noncomputable def ec53842_1252_1_1244 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_698 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_698) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) ec53842_1252_1_698

@[reducible] noncomputable def ec53842_1252_1_1252 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec53842_1252_1_823 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_823) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec53842_1252_1_823

@[reducible] noncomputable def ec53842_1252_1_1265 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) ec53842_1252_1_780 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2319450368) ec53842_1252_1_780

@[reducible] noncomputable def ec53842_1252_1_1277 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (c : Nat) ↦ ec53842_1252_1_293 (ec53842_1252_1_344 c) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec53842_1252_1_1285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647

@[reducible] noncomputable def ec53842_1252_1_1299 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_769 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_769) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_1252_1_769

@[reducible] noncomputable def ec53842_1252_1_1306 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768

@[reducible] noncomputable def ec53842_1252_1_1360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  ec53842_1252_1_136 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec53842_1252_1_1365 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 142750238123025875016552055780012))

@[reducible] noncomputable def ec53842_1252_1_1368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018462732) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1080891692628018462732))

@[reducible] noncomputable def ec53842_1252_1_1371 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec53842_1252_1_1373 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817968623628) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70837317968069817968623628))

@[reducible] noncomputable def ec53842_1252_1_1379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1951035452224365405039452209157621699911154500))

@[reducible] noncomputable def ec53842_1252_1_1380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71229147757380897720100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71229147757380897720100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71229147757380897720100) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 71229147757380897720100))

@[reducible] noncomputable def ec53842_1252_1_1381 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1006633444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1006633444) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1006633444) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1006633444))

@[reducible] noncomputable def ec53842_1252_1_1384 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11805826135181582804451328) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11805826135181582804451328) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11805826135181582804451328) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11805826135181582804451328))

@[reducible] noncomputable def ec53842_1252_1_1389 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65970698190848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65970698190848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65970698190848) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 65970698190848))

@[reducible] noncomputable def ec53842_1252_1_1390 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec53842_1252_1_1392 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec53842_1252_1_1394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_315 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_315) :=
  ec53842_1252_1_546 ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_1396 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2901421967075110019452115606000))

@[reducible] noncomputable def ec53842_1252_1_1397 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1125) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1125

@[reducible] noncomputable def ec53842_1252_1_1407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2369494606444673182552559486000))

@[reducible] noncomputable def ec53842_1252_1_1409 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850108) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850108))

@[reducible] noncomputable def ec53842_1252_1_1410 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21778071482940056827133360095977692463108))

@[reducible] noncomputable def ec53842_1252_1_1412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 217780714829400616626524188132486102384640))

@[reducible] noncomputable def ec53842_1252_1_1413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3912))

@[reducible] noncomputable def ec53842_1252_1_1415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852))

@[reducible] noncomputable def ec53842_1252_1_1427 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1091 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1091) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1091

@[reducible] noncomputable def ec53842_1252_1_1430 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391717560324) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4642394470355423590391717560324))

@[reducible] noncomputable def ec53842_1252_1_1434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748758097940004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748758097940004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748758097940004) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2748758097940004))

@[reducible] noncomputable def ec53842_1252_1_1438 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33849922949209616893608014800))

@[reducible] noncomputable def ec53842_1252_1_1440 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49000660836615138741013749567003868790784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49000660836615138741013749567003868790784) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49000660836615138741013749567003868790784))

@[reducible] noncomputable def ec53842_1252_1_1442 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771724000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771724000) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925819614629174771724000))

@[reducible] noncomputable def ec53842_1252_1_1448 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36229129437284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36229129437284) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36229129437284) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36229129437284))

@[reducible] noncomputable def ec53842_1252_1_1449 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147590034234410059578714750996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147590034234410059578714750996) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147590034234410059578714750996) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 190147590034234410059578714750996))

@[reducible] noncomputable def ec53842_1252_1_1451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26596368031521841844977711600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26596368031521841844977711600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26596368031521841844977711600) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26596368031521841844977711600))

@[reducible] noncomputable def ec53842_1252_1_1458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2374304925357441124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925357441124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2374304925357441124) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2374304925357441124))

@[reducible] noncomputable def ec53842_1252_1_1462 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 311537811512089657728718793760513196052))

@[reducible] noncomputable def ec53842_1252_1_1463 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34860391506276308510922768384786472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34860391506276308510922768384786472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34860391506276308510922768384786472) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 34860391506276308510922768384786472))

@[reducible] noncomputable def ec53842_1252_1_1468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 332124457259796103210141292332006181200))

@[reducible] noncomputable def ec53842_1252_1_1473 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3486039150627630854304923914368))

@[reducible] noncomputable def ec53842_1252_1_1476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099298156548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099298156548) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350099298156548))

@[reducible] noncomputable def ec53842_1252_1_1478 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec53842_1252_1_1033 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_1033) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec53842_1252_1_1033

@[reducible] noncomputable def ec53842_1252_1_1479 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066

@[reducible] noncomputable def ec53842_1252_1_1480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144587528025909649302696994808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144587528025909649302696994808) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144587528025909649302696994808) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 144587528025909649302696994808))

@[reducible] noncomputable def ec53842_1252_1_1483 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854305293009280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854305293009280) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3486039150627630854305293009280))

@[reducible] noncomputable def ec53842_1252_1_1487 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316907814353778891874657632272))

@[reducible] noncomputable def ec53842_1252_1_1492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172))

@[reducible] noncomputable def ec53842_1252_1_1494 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572650602508) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 186722937097108572650602508))

@[reducible] noncomputable def ec53842_1252_1_1498 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3600127704648171500445806374896543088))

@[reducible] noncomputable def ec53842_1252_1_1501 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 168363582464))

@[reducible] noncomputable def ec53842_1252_1_1502 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec53842_1252_1_1503 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83369143549551913809252967399098625141191480000))

@[reducible] noncomputable def ec53842_1252_1_1504 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6247538564456075083043115016763868285252403200))

@[reducible] noncomputable def ec53842_1252_1_1506 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1077 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1077) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1077

@[reducible] noncomputable def ec53842_1252_1_1514 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 148))

@[reducible] noncomputable def ec53842_1252_1_1516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086877600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086877600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086877600) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086877600))

@[reducible] noncomputable def ec53842_1252_1_1517 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1773580496000225252146077836982722630556514133200))

@[reducible] noncomputable def ec53842_1252_1_1519 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653336699970331114869681998042718005170274304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653336699970331114869681998042718005170274304) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 653336699970331114869681998042718005170274304))

@[reducible] noncomputable def ec53842_1252_1_1520 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180068468820119157474066472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180068468820119157474066472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180068468820119157474066472) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 380295180068468820119157474066472))

@[reducible] noncomputable def ec53842_1252_1_1526 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103872) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103872) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4642394470355423590391713103872))

@[reducible] noncomputable def ec53842_1252_1_1528 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22817686625591736935594303684628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22817686625591736935594303684628) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22817686625591736935594303684628) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22817686625591736935594303684628))

@[reducible] noncomputable def ec53842_1252_1_1531 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  ec53842_1252_1_141 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec53842_1252_1_1532 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103880) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4642394470355423590391713103880))

@[reducible] noncomputable def ec53842_1252_1_1538 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_539 (ec53842_1252_1_558 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_1542 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

@[reducible] noncomputable def ec53842_1252_1_1547 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) (nat_lit 1)) :=
  ec53842_1252_1_122 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872))

@[reducible] noncomputable def ec53842_1252_1_1549 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426102089553479618244409426084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426102089553479618244409426084) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1426102089553479618244409426084))

@[reducible] noncomputable def ec53842_1252_1_1552 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2374304925246030024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925246030024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2374304925246030024) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2374304925246030024))

@[reducible] noncomputable def ec53842_1252_1_1555 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec53842_1252_1_89 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec53842_1252_1_1562 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347696) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347696) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19342813113834066796347696))

@[reducible] noncomputable def ec53842_1252_1_1566 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572655058948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572655058948) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572655058948) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 186722937097108572655058948))

@[reducible] noncomputable def ec53842_1252_1_1567 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967112) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967112) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24474148811192214834459761967112))

@[reducible] noncomputable def ec53842_1252_1_1570 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_1213 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1213) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_1213

@[reducible] noncomputable def ec53842_1252_1_1571 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4718596))

@[reducible] noncomputable def ec53842_1252_1_1577 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 517201444892498625819050619845012173948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 517201444892498625819050619845012173948) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 517201444892498625819050619845012173948))

@[reducible] noncomputable def ec53842_1252_1_1579 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630412) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630412) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694630412))

@[reducible] noncomputable def ec53842_1252_1_1589 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))

@[reducible] noncomputable def ec53842_1252_1_1591 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14458752802590964930269699481200))

@[reducible] noncomputable def ec53842_1252_1_1594 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2176066475306332514589087402000))

@[reducible] noncomputable def ec53842_1252_1_1597 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116307449626109512305959039778160291577876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116307449626109512305959039778160291577876) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116307449626109512305959039778160291577876))

@[reducible] noncomputable def ec53842_1252_1_1598 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40))

@[reducible] noncomputable def ec53842_1252_1_1601 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544))

@[reducible] noncomputable def ec53842_1252_1_1604 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11968365614184828830239969700) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11968365614184828830239969700))

@[reducible] noncomputable def ec53842_1252_1_1611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1267650598173055508220557280457523300))

@[reducible] noncomputable def ec53842_1252_1_1612 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17430195753138154255461384170110996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17430195753138154255461384170110996) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17430195753138154255461384170110996) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17430195753138154255461384170110996))

@[reducible] noncomputable def ec53842_1252_1_1614 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) ec53842_1252_1_1110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_1110) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11968365614184828830239969700) ec53842_1252_1_1110

@[reducible] noncomputable def ec53842_1252_1_1617 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_293 (ec53842_1252_1_558 ι ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_ModCyc
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-- The cyclotomic character of the absolute Galois group, finite level. -/
def modCyc (n : ℕ) : GQ →* (ZMod n)ˣ :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    (modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity).comp
      (MulSemiringAction.toRingAut GQ qbar)

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DSL
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

instance instFiniteSigned (n : ℕ) : Finite (Signed n) := (Codec.signed n).finite_dom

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
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DiskSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_GrammarZipper
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-! ### Factorization of numerical values -/

namespace Window

variable {k : I → ℕ} (w : ∀ i, Window b (k i))

namespace Boundary

variable {φ : Stubs k → Stubs k} {l : ℕ}

def get (y : Boundary φ l) (i : I) (s : Fin (k i)) := y.msg ⟨i,s⟩

def code (φ : Stubs k → Stubs k) (l : ℕ) :
    Boundary φ l ↪ (Stubs k → Socket (Fin (2^l))) where
  toFun y s := (⟨_,(y.small s).1⟩,⟨_,(y.small s).2⟩)
  inj' := by
    intro y z h
    exact Boundary.ext <| funext fun s => congrArg
      (fun p : Socket (Fin (2^l)) => (p.1.val,p.2.val)) (congrFun h s)

instance instFintypeOfFinite [Finite I] : Fintype (Boundary φ l) := by
  letI : Finite (Boundary φ l) := Finite.of_injective _ (code φ l).injective
  exact Fintype.ofFinite _

end Boundary

open Classical

end Window

/-! ### Terminal and cost statistics on assemblies -/

/-! ### Counting soups and tuples of soups -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

abbrev Query (s : Scale) := Fin (tape s) × Bool
abbrev Token (s : Scale) := Index s × Query s

def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt

/-! ## Checking the knitting, on padded colors -/

/-! ## Combining local checks -/

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseBOutput
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {s : Scale}

/-! ### The soup -/

/-! ### Validity of an aggregate -/

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

abbrev w (s : Scale) := s.B 30000
abbrev budget (s : Scale) := s.B (10^600)

/-! ### Gate fees -/

/-! ### Local checks -/

/-! ### Exterior charges -/

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorProgress
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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
structure Led (G : Map V) (n p : V → I) : Prop where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v

theorem Led.base (G : Map V) (n : V → I) (hn : Function.Injective n) : Led G n n := by
  refine ⟨fun i x y => ?_, fun _ => ⟨_, rfl, rfl⟩⟩
  have : x = y := Subtype.ext (hn (x.property.trans y.property.symm))
  subst y
  exact .refl _

theorem flood {G : Map V} {s t : V → Prop}
    (hs : (G.induce s).Preconn) (h : ∀ v, s v → t v)
    {x y : Subtype t} (hx : s x) (hy : s y) : (G.induce t).Reach x y := by
  let f : Subtype s → Subtype t := fun v => ⟨v, h _ v.property⟩
  refine (hs ⟨x, hx⟩ ⟨y, hy⟩).map f ?_
  intro d
  by_cases ha : s (G.flip (d.1.val, d.2)).1
  · rw [G.induce_flip_of_pos s d ha]
    have hr := (G.induce t).reach_flip (f d.1, d.2)
    rw [G.induce_flip_of_pos t (f d.1, d.2) (h _ ha)] at hr
    exact hr
  · rw [G.induce_flip_of_neg s d ha]

variable [DecidableEq I] [Fintype V]

def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0

variable {G : Map V} {n p : V → I}

theorem wt_symm (G : Map V) (p : V → I) (i j) : wt G p i j = wt G p j i :=
  Fintype.sum_equiv G.involutive.toPerm _ _ fun d => by
    change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
    rw [G.flip_flip]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2, h.2.1.symm, h.1⟩, fun h => ⟨h.2.2, h.2.1.symm, h.1⟩⟩

theorem dart_of_pos {i j} (h : 0 < wt G p i j) :
    ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  by_contra hn
  have : wt G p i j = 0 := sum_eq_zero fun d _ => ite_eq_right (not_exists.mp hn d)
  omega

variable [Fintype I]

def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j

def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i

/-- Predicate isolating the sufficient properties of a round. -/
structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → load G p Q i < (1024 * Q) * wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → (1024 * Q) * wt G p i j ≤ load G p Q i

variable {f : I → I} {Q : ℕ}

theorem Step.dart (h : Step G p Q f) {i} (hi : f i ≠ i) :
    ∃ d, p d.1 = i ∧ i ≠ f i ∧ p (G.flip d).1 = f i := by
  refine dart_of_pos (Nat.pos_of_ne_zero fun e => ?_)
  simpa [e] using h.heavy i hi

theorem hist (G : Map V) (p : V → I) (i) (P : I → Prop) [DecidablePred P] :
    ∑ j, (if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v, t)).1 ∧ P (p (G.flip (v, t)).1) then 1 else 0
      else 0 := by
  simp only [wt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  by_cases hv : p v = i
  · rw [ite_eq_left hv]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter, sum_eq_single_of_mem (p (G.flip (v, t)).1) (mem_univ _)]
    · by_cases h : P (p (G.flip (v, t)).1)
      · simp only [↓reduceIte, hv, true_and, and_true, h]
      · simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  · simp [hv]

theorem degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
        ∑ t : Port, if p v ≠ p (G.flip (v, t)).1 then 1 else 0
      else 0 := by
  simpa +contextual [degree] using hist G p i (fun _ => True)

theorem degree_le (G : Map V) (p : V → I) (i) :
    degree G p i ≤ 4 * vol p i := by
  rw [degree_eq, vol, mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · conv_rhs => rw [mul_one, show (4:ℕ) = ∑ _ : Port, (1 : ℕ) by simp [Port]]
    exact sum_le_sum (fun t _ => by split <;> omega)
  · simp

theorem sum_degree (G : Map V) (p : V → I) :
    ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Map.cross, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, Fintype.sum_prod_type]

theorem sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q * G.cross p + Nat.card V := by
  simp only [load]
  rw [sum_add_distrib, ←mul_sum, sum_degree]
  congr 1
  simp only [vol]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]

theorem load_singleton (G : Map V) (n : V → I) (hn : Function.Injective n) (Q : ℕ) (i) :
    load G n Q i ≤ Q * 4 + 1 := by
  have vol1 : vol n i ≤ 1 := by
    rw [vol_card]
    have : Subsingleton {v // n v = i} :=
      ⟨fun x y => Subtype.ext (hn (x.2.trans y.2.symm))⟩
    exact (Nat.card_eq_fintype_card (α := {v // n v = i})).le.trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  have deg := degree_le G n i
  exact Nat.add_le_add (Nat.mul_le_mul_left Q (by omega)) vol1

theorem degree_coarsen (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq]
  symm
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]
  split
  · next e =>
      refine sum_congr rfl fun t _ => ?_
      by_cases h : p v = p (G.flip (v, t)).1
      · simp [h]
      · simp [h, e, ne_comm]
  · rfl

theorem load_coarsen_le (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  simp only [load]
  rw [← sum_filter, sum_add_distrib, ← mul_sum]
  apply Nat.add_le_add

  · rw [degree_coarsen, ← sum_filter]
    exact Nat.mul_le_mul_left Q (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by split <;> omega)
  · simp only [vol]
    conv_rhs => rw [sum_comm]
    simp

theorem Step.load_le (h : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 1025 * load G p Q i := calc
  _ ≤ _ := load_coarsen_le ..
  _ ≤ ∑ j, ((if j = i then load G p Q j else 0) + 1024 * Q * wt G p i j) := by
    refine sum_le_sum fun j _ => ?_
    by_cases ej : f j = i
    · rw [ite_eq_left ej]
      split
      · exact Nat.le_add_right ..
      · rw [wt_symm, zero_add, ←ej]
        exact (h.heavy j (by rwa [ej, ne_comm])).le
    · rw [ite_eq_right ej]
      exact Nat.zero_le _
  _ ≤ _ := by
    rw [sum_add_distrib, ←mul_sum, sum_ite_eq' univ]
    simp only [mem_univ, ↓reduceIte]
    rw [mul_assoc, ←degree]
    unfold load
    omega

theorem Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
  let a (ij : I × I) := if f ij.1 = ij.1 ∧ f ij.2 = ij.2 then
    1024 * Q * wt G p ij.1 ij.2 else 0
  let b := load G p Q
  have ha (ij) : a ij ≤ m := by
    dsimp [a]
    split
    · next e => exact (h.light ij.1 ij.2 e.1 e.2).trans (hm ij.1)
    · omega
  rw [show (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) =
      ∑ ij, a ij from (Fintype.sum_prod_type a).symm, layer m _ ha]

  have hb (t) : (univ.filter fun ij => t < a ij).card ≤
      200 * ((univ.filter fun i => t < b i).card + k) := by
    refine (card_le_card ?_).trans (hs p hp _)
    rintro ⟨i, j⟩ hij
    have hij := (mem_filter.mp hij).2
    dsimp [a] at hij
    split at hij
    · next e =>
        obtain ⟨d, hi, ne, hj⟩ := dart_of_pos (Nat.pos_of_ne_zero (fun hx => by
          simp [hx] at hij) : 0 < wt G p i j)
        have hi' := lt_of_lt_of_le hij (h.light i j e.1 e.2)
        rw [wt_symm] at hij
        have hj' := lt_of_lt_of_le hij (h.light j i e.2 e.1)
        exact (G.mem_arcs ..).mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩,
            mem_filter.mpr ⟨mem_univ _, hj'⟩, ne, d, hi, hj⟩
    · omega
  rw [←sum_load, layer m b hm]
  simpa only [←mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s := range m) (fun t _ => hb t)

theorem cross_coarsen (G : Map V) (p : V → I) (f : I → I) :
    G.cross (fun v => f (p v)) =
      ∑ i, ∑ j, if f j ≠ f i then wt G p i j else 0 := by
  rw [←sum_degree]
  simp_rw [degree_coarsen]
  rw [sum_comm]
  simp

theorem Step.cross_le (h : Step G p Q f) :
    G.cross (fun v => f (p v)) + (∑ i, wt G p i (f i)) ≤ G.cross p := by
  rw [cross_coarsen, ←sum_add_distrib, ←sum_degree G p]
  refine sum_le_sum fun i _ => ?_
  rw [show wt G p i (f i) = ∑ j, if j = f i then wt G p i j else 0 by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = f i
  · simp [e, h.idem]
  · rw [ite_eq_right e, add_zero]
    split <;> omega

theorem Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    let N := Nat.card V
    let x := Q * G.cross p
    let y := Q * G.cross (fun v => f (p v))
    x + 4096 * y ≤ 4096 * x + N + m * k := by
  let c (i j) := if f i = i ∧ f j = j then Q * wt G p i j else 0
  let s (i j) := if f i = i then 0 else Q * wt G p i j
  have pt (i j) : Q * wt G p i j ≤ c i j + s i j + s j i := by
    dsimp [c, s]
    rw [wt_symm G p j]
    by_cases hi : f i = i
    · by_cases hj : f j = j <;> simp [hi, hj]
    · rw [ite_eq_right hi]
      omega
  have full : Q * G.cross p ≤
      (∑ i, ∑ j, c i j) + (∑ i, ∑ j, s i j) + ∑ i, ∑ j, s i j := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_degree]
    simp only [degree, mul_sum, ←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
  have leaf : ∑ i, ∑ j, s i j ≤ 1024 * (Q * ∑ i, wt G p i (f i)) := by
    rw [←mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f i = i
    · simp [s, hi]
    · simp only [s, ite_eq_right hi, ←mul_sum]
      exact le_trans (Nat.le_add_right _ _) (h.heavy i hi).le

  have center : 1024 * (∑ i, ∑ j, c i j) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
    simpa only [mul_sum, c, mul_ite, mul_zero, mul_assoc] using h.centers hp hm hs
  have rem := Nat.mul_le_mul_left Q h.cross_le
  rw [mul_add] at rem
  dsimp only
  omega

/-! ## Iterating -/

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

/-- Distance and uphill port. -/
abbrev Label (M : ℕ) := Fin M × Port

def depth (c : Label M) : ℕ := c.1.val

def Test (e : Env (Label M)) (root : Bool) : Prop :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)

def Valid (G : Map V) (root : V → Bool) (p : V → Label M) :=
  ∀ v, Test (G.env p v) (root v)

variable {G : Map V} {root : V → Bool} {p : V → Label M}

inductive Path (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil (x : V) : root x = true → Path G root x 0
  | step {x y : V} {n : ℕ} : G.Adj x y → Path G root y n → Path G root x (n+1)

theorem Valid.root_iff (h : Valid G root p) (v : V) : root v = true ↔ depth (p v) = 0 := by
  refine ⟨fun e => ((h v).2.1 e).1, fun e => ?_⟩
  cases hr : root v
  · have he := ((h v).2.2 hr).1
    simp [e] at he
  · rfl

theorem Valid.path (h : Valid G root p) (v : V) : Path G root v (depth (p v)) := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    cases e : root v
    · have step : depth (p v) = depth (p (G.flip (v, (p v).2)).1) + 1 := ((h v).2.2 e).1
      rw [step]
      exact .step (G.adj_flip (v, (p v).2)) (ih _ (Nat.lt_of_succ_le step.symm.le))
    · rw [(h.root_iff v).mp e]
      exact .nil _ e

theorem Path.reached {v : V} {n : ℕ} (hp : Path G root v n) :
    ∃ x, root x = true ∧ G.Reach v x := by
  induction hp with
  | nil x e => exact ⟨x, e, .refl _⟩
  | step a _ ih =>
    obtain ⟨x, e, hx⟩ := ih
    exact ⟨x, e, a.reach.trans hx⟩

theorem Valid.depth_le (h : Valid G root p) {v : V} {n : ℕ} (hp : Path G root v n) :
    depth (p v) ≤ n := by
  induction hp with
  | nil x e => exact ((h.root_iff x).mp e).le
  | step a _ ih =>
    obtain ⟨i, rfl⟩ := a
    exact le_trans ((h _).1 i) (Nat.succ_le_succ ih)

theorem Valid.le (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p ≤ q := by
  have d (x) := h.depth_le (hq.path x)
  intro v
  refine ⟨d v, ?_⟩
  cases e : root v
  · apply ((h v).2.2 e).2
    simp only [Map.env_self, Map.env_nbr]
    rw [le_antisymm (d _) (hq.depth_le (h.path _)), le_antisymm (d _) (hq.depth_le (h.path _))]
    exact ((hq v).2.2 e).1
  · exact le_of_eq (((h v).2.1 e).2.trans ((hq v).2.1 e).2.symm)

theorem Valid.unique (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p = q := le_antisymm (h.le hq) (hq.le h)

/-- Uphill along port `i`. -/
abbrev sends (p : Label M) (i : Port) := depth p ≠ 0 ∧ i = p.2

def child (G : Map V) (p : V → Label M) (v : V) (i : Port) :=
  sends (p (G.flip (v, i)).1) (G.flip (v, i)).2

instance instDecidableChild {v : V} {i : Port} : Decidable (child G p v i) := by unfold child; infer_instance

theorem child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]

theorem Valid.send_lt (h : Valid G root p) (d : Dart V) (hs : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  rcases d with ⟨v, i⟩
  change sends (p v) i at hs
  obtain ⟨hn, rfl : i = _⟩ := hs
  exact Nat.lt_of_succ_le (((h v).2.2 (Bool.eq_false_iff.mpr (mt (h.root_iff v).mp hn))).1.symm.le)

theorem Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (hc : child G p v i) :
    depth (p v) < depth (p (G.flip (v, i)).1) := by
  simpa using h.send_lt (G.flip (v, i)) hc

/-- Induct from root(s) toward leaves. -/
theorem Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v, i)).1) (v : V) :
    P v := by

  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    · exact base v hr
    let d := (v, (p v).2)
    have hs : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr hr, rfl⟩
    simpa using step (G.flip d).1 (G.flip d).2 ((child_flip ..).mpr hs) (ih _ (h.send_lt d hs))

def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  if child G p v i then s (G.flip (v, i)).1 else 0

def Totals (G : Map V) (p : V → Label M) (wt s : V → ℕ) : Prop :=
  ∀ v, s v = wt v + ∑ i, subpay G p s v i

variable {s wt : V → ℕ}

theorem totals (h : Valid G root p) (wt : V → ℕ) :
    ∃! s, Totals G p wt s := by
  apply triangular (measure (fun v => M - depth (p v))).wf
    (fun f v => wt v + ∑ i, subpay G p f v i)
  intro v a b hab
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold subpay
  split
  · next hc =>
      have lt := h.child_lt v i hc
      have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
      apply hab
      change M - depth _ < M - depth _
      omega
  · rfl

theorem Totals.root_val [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (r : V) (er : root r = true) :
    s r = ∑ v, wt v := by
  classical
  have eq : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = r
      · subst v
        simp [sends, (hp.root_iff r).mp er]
      · have hd : depth (p v) ≠ 0 := fun h => hv (hr.unique ((hp.root_iff v).mpr h) er)
        simp [sends, hd, hv]
  have full : ∑ v, s v = _ := Finset.sum_congr rfl (fun v _ => ht v)
  rw [Finset.sum_add_distrib, eq] at full
  refine Nat.add_right_cancel (m := ∑ v, if v = r then 0 else s v) ?_
  rw [←full]
  conv_lhs => lhs; rw [show s r = ∑ v, if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => by split <;> simp)

theorem Totals.child_le (ht : Totals G p wt s) (v : V) (i : Port) (hc : child G p v i) :
    s (G.flip (v, i)).1 ≤ s v := by
  have single : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ht v]
  rw [subpay, ite_eq_left hc] at single
  exact single.trans (Nat.le_add_left ..)

theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (v : V) : s v ≤ ∑ u, wt u :=
  hp.topDown (P := fun v => s v ≤ ∑ u, wt u)
    (fun v e => (ht.root_val hp hr v e).le)
    (fun v i hc ih => (ht.child_le v i hc).trans ih) v

/-! ## Names by intervals -/

def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  1 + ∑ j, if j < i then subpay G p s v j else 0

def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) : Prop :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i

theorem prefix_exists (hp : Valid G root p) (s : V → ℕ) :
    ∃ n, Prefix G root p s n := by
  let up (v) := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) (v) := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure (fun v => depth (p v))).wf Φ (by
    intro v a b hab
    dsimp only [Φ]
    split
    · rfl
    · next hr => rw [hab _ (hp.send_lt (v, (p v).2) ⟨mt (hp.root_iff v).mpr hr, rfl⟩)]
  )
  refine ⟨n, fun v => ⟨fun e => (hn v).trans (ite_eq_left e), fun i hc => ?_⟩⟩
  have hr : ¬root (G.flip (v, i)).1 = true := mt (hp.root_iff _).mp hc.1
  have he : up (G.flip (v, i)).1 = (v, i) := by
    simp [up, ← hc.2]
  exact hn _ |>.trans (by simp [Φ, hr, he])

variable {n : V → ℕ}

theorem Prefix.unique (hn : Prefix G root p s n) (hp : Valid G root p)
    {n' : V → ℕ} (hn' : Prefix G root p s n') : n = n' := by
  funext v
  refine hp.topDown (P := fun v => n v = n' v)
    (fun v e => by rw [(hn v).1 e, (hn' v).1 e])
    (fun v i hc ih => by rw [(hn v).2 i hc, (hn' v).2 i hc, ih]) v

theorem four (a : ℕ) (f : Port → ℕ) (x : ℕ)
    (lo : a < x) (hi : x < a + (1 + ∑ j, f j)) :
    ∃ i : Port, (let b := a + (1 + ∑ j, if j < i then f j else 0)
      b ≤ x ∧ x < b + f i) := by
  by_contra hn
  have h (i) := not_exists.mp hn i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four] at hi h0 h1 h2 h3
  simp +decide only [↓reduceIte] at h0 h1 h2 h3
  omega

theorem Prefix.window (hn : Prefix G root p s n) (ht : Totals G p (fun _ => 1) s)
    (x) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    · exact ⟨v, e⟩
    rw [ht v] at hi
    obtain ⟨i, lo', hi'⟩ := four (n v) (subpay G p s v) x h hi
    change n v + start G p s v i ≤ x at lo'
    change x < n v + start G p s v i + subpay G p s v i at hi'
    have hc : child G p v i := by
      by_contra hc
      rw [subpay, ite_eq_right hc] at hi'
      omega
    rw [←(hn v).2 i hc] at lo' hi'
    rw [subpay, ite_eq_left hc] at hi'
    refine ih _ ?_ lo' hi'
    change x - n _ < x - n v
    rw [(hn v).2 i hc, start]
    omega

theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := (hn r).1 er
  have upper : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.root_val hp hr r er

  choose f hf using fun i : Fin (Nat.card V) =>
    hn.window ht i.val r (by simp [lower]) (by simpa [lower, upper] using i.isLt)
  have inj : Injective f :=
    fun i j e => Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have sur : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i, rfl⟩ := sur v
    obtain ⟨j, rfl⟩ := sur w
    rw [hf, hf] at e
    rw [Fin.ext e]
  · intro v
    obtain ⟨i, rfl⟩ := sur v
    rw [hf]
    exact i.isLt

/-! ## Packaging the local certificates -/

abbrev Row (M t u : ℕ) := Label M × Fin (t+1) × Fin u

theorem row_card (M t u X : ℕ) (hX : 2 ≤ X) (h : M ≤ X)
    (ht : t + 1 ≤ X^2) (hu : u ≤ X^2) :
    Nat.card (Row M t u) ≤ X^10 := by
  simp only [Row, Label, Port, Nat.card_prod, Nat.card_fin]
  have b : 4 ≤ X^2 := Nat.pow_le_pow_left hX 2
  calc
    _ ≤ X * X^2 * (X^2 * X^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul h b) (Nat.mul_le_mul ht hu)
    _ = X^7 := by simp only [← pow_add]; rw [show X * X^2 = X^(2+1) by rw [pow_succ X 2, mul_comm], ←pow_add]
    _ ≤ X^10 := Nat.pow_le_pow_right (by omega) (by decide)

variable {t u : ℕ}

def read (e : Env (Row M t u)) (i : Port) : ℕ :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0

def Check (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = w + ∑ i, read e i

def CountCheck (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Check e r w ∧
  (r = true → e.self.2.2.val = e.self.2.1.val) ∧
  ∀ i, e.self.2.2 = (e.nbr i).1.2.2

def NameCheck (e : Env (Row M t u)) (r : Bool) : Prop :=
  Check e r 1 ∧
  (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then read e j else 0)

theorem checked (c : V → Row M t u)
    (h : ∀ v, Check (G.env c v) (root v) (wt v)) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) wt (fun v => (c v).2.1.val) :=
  ⟨fun v => (h v).1, fun v => (h v).2⟩

theorem checkedPrefix (c : V → Row M t u)
    (h : ∀ v, NameCheck (G.env c v) (root v)) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  fun v => (h v).2

end Parent
end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorBlock
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling block rules with aggregates to local tests

At a given connected partition, we wish to assign a header to each block
uniquely determined by equations involving certain totals in the block. A
vertex's contribution may depend on block names and headers at itself and
neighbors.

We compile the system into local constraints on auxiliary vertex-level
labels. Replicate headers on blocks, and use sum certificates via the
leaders in the induced maps of the blocks.

Even absent blocks have equations in the semantics; this doesn't entail
cost as there the aggregates are zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function Finset

namespace Block

variable {M : ℕ} {V A : Type}

/-- Restrict to one's block: ignore external edges (replace by stubs). -/
def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩

theorem masked (G : Map V) (p : V → Fin M) (L : V → A)
    (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v, L v)) x) =
      (G.induce (p · = i)).env (fun v => L v.val) x := by
  refine Env.ext rfl ?_
  funext t
  simp only [mask, Map.env_self, Map.env_nbr, x.property]
  split
  · next h => rw [G.induce_flip_of_pos (p · = i) (x, t) h]
  · next h => rw [G.induce_flip_of_neg (p · = i) (x, t) h]

variable {G : Map V} {n p : V → Fin M}

theorem fiberRoot (hn : Injective n) (hp : Led G n p)
    (i) (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp only [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  exact ⟨⟨y, hy.trans x.property⟩, hy'.trans x.property,
    fun _ h => Subtype.ext (hn (h.trans (hy'.trans x.property).symm))⟩

section aggregate
variable {B : ℕ} (S : SumScheme M B)

def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (a : V → S.alphabet) : Prop :=
  ∀ v, S.test (mask (G.env (fun v => (p v, a v)) v)) (decide (n v = p v)) (w v)

def onFiber (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (b : {v // p v = i} → S.alphabet) : Prop :=
  ∀ x, S.test ((G.induce (p · = i)).env b x) (decide (n x = p x)) (w x)

theorem checks_iff (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a) :
    Checks S G n p w a ↔ ∀ i, onFiber S G n p w i (fun v => a v.val) := by
  simp_rw [onFiber, ← masked]
  exact ⟨fun h _ v => h v, fun h v => h (p v) ⟨v, rfl⟩⟩

variable [Fintype V]

theorem chk (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have each (i) : ∃! b, onFiber S G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim, fun x => isEmptyElim x, fun _ _ => Subsingleton.elim ..⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact S.valid _ _
        (by simpa using Nat.card_le_card_of_injective (fun y : {v // p v = i} => n y) (hn.comp Subtype.val_injective))
        (fiberRoot hn hp i x) (hp.part i) _ (fun y => hw y)
  choose b hb uniq using each
  let a v := b (p v) ⟨v, rfl⟩
  simp_rw [checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext fun v => congrFun (uniq _ _ (h (p v))) ⟨v, rfl⟩⟩
  have : (fun x => a x.val) = b i := by
    funext x
    rcases x with ⟨v, rfl⟩
    rfl
  rw [this]
  exact hb i

theorem total (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) {a} (ha : Checks S G n p w a) (v) :
    S.total (a v) = ∑ u, if p u = p v then w u else 0 := by
  let x : {u // p u = p v} := ⟨v, rfl⟩
  refine (S.sound _ _ (fiberRoot hn hp _ x) (fun y => w y)
    (fun y => a y) ((checks_iff ..).mp ha (p v)) x).trans ?_
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm

end aggregate

/-- A system of equations for the headers. -/
structure System (M B : ℕ) (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop

variable {B : ℕ} {St : Type} (S : SumScheme M B) (R : System M B A St)

def pay (G : Map V) (p : V → Fin M) (a : V → A) (s : St) (v : V) : ℕ :=
  R.weight (G.env (fun u => (p u, a u)) v) s

def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (s : St) : ℕ :=
  ∑ v, if p v = i then pay R G p a s v else 0

def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A) : Prop :=
  ∀ i, R.check i (h i) (tot R G p (h ∘ p) i)

abbrev Label (A St : Type) := A × (St → S.alphabet)

def Test (e : Env (Fin M × Fin M × Label S A St)) : Prop :=
  let head := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  (∀ s, S.test (mask (e.map fun r => (r.2.1, r.2.2.2 s)))
    (decide (e.self.1 = head.self.1)) (R.weight head s)) ∧
  R.check head.self.1 head.self.2 (fun s => S.total (e.self.2.2.2 s))

def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A St) : Prop :=
  ∀ v, Test S R (G.env (fun u => (n u, p u, c u)) v)

variable {S R} {c : V → Label S A St}

theorem Valid.agree (hc : Valid S R G n p c) (hp : Led G n p)
    (x y : V) (eq : p x = p y) :
    (c x).1 = (c y).1 := by
  apply (hp.part (p y) ⟨x, eq⟩ ⟨y, rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases e : p (G.flip (d.1.val, d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d e]
    exact (hc d.1).1 d.2 (e.trans d.1.property.symm)
  · rw [G.induce_flip_of_neg _ d e]

theorem Valid.chk (hc : Valid S R G n p c) (s) :
    Checks S G n p (pay R G p (fun v => (c v).1) s) (fun v => (c v).2 s) :=
  fun v => (hc v).2.1 s

variable [Fintype V]

theorem Valid.solution (hc : Valid S R G n p c)
    (hn : Injective n) (hp : Led G n p) (exists_sol : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  classical
  obtain ⟨h₀, h₀ok⟩ := exists_sol
  let h (i) := if e : ∃ v, p v = i then (c e.choose).1 else h₀ i
  have eq (v) : (c v).1 = h (p v) := by
    have e : ∃ u, p u = p v := ⟨v, rfl⟩
    rw [show h _ = _ from dite_eq_left e]
    exact hc.agree hp v _ e.choose_spec.symm
  have eq' : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h, fun i => ?_, eq'⟩
  by_cases e : ∃ v, p v = i
  · obtain ⟨v, rfl⟩ := e
    rw [← eq v, ← eq']
    have totals : (fun s => S.total ((c v).2 s)) = tot R G p (fun v => (c v).1) (p v) :=
      funext fun s => total S hn hp _ (hc.chk s) v
    rw [← totals]
    exact (hc v).2.2
  · have totals : tot R G p (h ∘ p) i = tot R G p (h₀ ∘ p) i := by
      funext s
      simp [tot, not_exists.mp e]
    rw [totals, show h i = _ from dite_eq_right e]
    exact h₀ok i

variable (S)

theorem compile (hn : Injective n) (hp : Led G n p)
    (ok : ∃! h, Solution R G p h) :
    ∃! c, Valid S R G n p c := by
  obtain ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using fun s =>
    chk S hn hp (pay R G p (h ∘ p) s) (fun _ => R.bound ..)
  let c v := (h (p v), fun s => payCert s v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, fun s => pass s v, ?_⟩, ?_⟩
  · have totals : (fun s => S.total (payCert s v)) = tot R G p (h ∘ p) (p v) :=
      funext fun s => total S hn hp _ (pass s) v
    exact totals.symm ▸ hh (p v)
  · intro d hd
    obtain ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
    obtain rfl := ok.unique hh hh'
    funext v
    refine Prod.ext (congrFun eq v) (funext fun s => ?_)
    exact congrFun (uniq s _ (eq ▸ hd.chk s)) v

end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)

def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i

def Ok (f : Fin M → Fin M) (i j : Fin M) : Prop :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j

def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i (targets G p i k)) (f i)

theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let q := targets G p
  let P f i k := Ok G p Q f i (q i k)
  let F f i := (pick i (q i) (P f i)).exists.choose
  have hF f i : Pick i (q i) (P f i) (F f i) := (pick ..).exists.choose_spec

  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F ?_
    intro i f g h
    refine (pick i (q i) (P f i)).unique (hF f i) ?_
    have : P f i = P g i := funext fun k => by
      dsimp [P, Ok]
      refine propext (and_congr_right fun e => ?_)
      rw [h _ e]
    rw [this]
    exact hF g i
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · rw [hf i]
    exact hF f i
  · exact (pick ..).unique (hg i) (hF g i)

theorem targeted (i j)
    (h : load G p Q i < 1024 * Q * wt G p i j) :
    ∃ k, j = targets G p i k := by
  apply heavy_quantile
  change degree G p i < _
  apply lt_of_not_ge
  intro le
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans (Nat.le_add_right ..)

variable {G p Q} {f : Fin M → Fin M}

theorem Rule.ok (h : Rule G p Q f) (i) (hi : f i ≠ i) :
    Ok G p Q f i (f i) := by
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  · exact (hi e).elim
  · rwa [e]

theorem Rule.no (h : Rule G p Q f) (i j) (hi : f i = i) :
    ¬Ok G p Q f i j := by
  intro ok
  obtain ⟨k, rfl⟩ := targeted G p Q i j ok.2.2
  rcases h i with ⟨no, _⟩ | ⟨l, ok', e, _⟩
  · exact no k ok
  · rw [e.symm.trans hi] at ok'
    have := ok'.1
    unfold Before at this
    omega

theorem Rule.light (h : Rule G p Q f) (i j) (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) (load G p Q i)) :
    1024 * Q * wt G p i j ≤ load G p Q i :=
  le_of_not_gt (fun gt => h.no i j hi ⟨first, hj, gt⟩)

theorem Rule.step (h : Rule G p Q f) : Step G p Q f where
  idem i := by
    by_cases e : f i = i
    · rw [e, e]
    · exact (h.ok i e).2.1
  heavy i e := (h.ok i e).2.2
  light i j hi hj := by
    by_cases he : i = j
    · simp [wt, he]
    by_cases first : Before j i (load G p Q j) (load G p Q i)
    · exact h.light i j hi hj first
    · rw [wt_symm]
      unfold Before at first
      exact (h.light j i hj hi (by unfold Before; omega)).trans (by omega)

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

open Classical in
def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0

def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some s =>
      conv_rhs => rw [show 4 = ∑ _t : Port, (1:ℕ) by simp [Port]]
      exact sum_le_sum fun t _ => by split <;> omega
  check := Check Q

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

abbrev total := Block.tot (system M Q) G p (h ∘ p)

theorem totalVol (i) : total G p Q h i none = vol p i := rfl

open Classical in
theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl

theorem totalDeg (i) : total G p Q h i (some none) = degree G p i := by
  simp [census, counts, degree]

theorem totalLess (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  classical
  rw [census, below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl

theorem totalMass (i k) :
    total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census, sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [ite_eq_left]; rfl
  · exact fun _ _ e => by rw [ite_eq_right]; exact e

theorem totalElig (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  classical
  intro j
  rw [census, sum_eq_single_of_mem j (mem_univ _)]
  · apply if_congr
    · exact and_iff_right rfl
    · rfl
    · rfl
  · intro _ _ hj
    rw [ite_eq_right]; exact fun e => hj e.1

theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, totalDeg, totalLess, totalMass, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, degree, hit_iff, ←funext_iff]
  refine and_congr_right fun ht => ?_
  have ht (i) : targetsOf (h i) = targets G p i := congrFun ht i
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  have ok (i k) : loadOf Q (h i) < 1024 * Q * total G p Q h i (some (eligible k)) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
    rw [totalElig, ht, hl, hl, Ok, ← and_assoc]
    split
    · next h => exact (and_iff_right h).symm
    · next h => simp [h]
  simp only [ok, ht]
  rfl

theorem solved {n : V → Fin M} (hn : Injective n) :
    ∃! a, Block.Solution (system M Q) G p a := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    targets G p i)
  simp_rw [solution_iff]
  refine ⟨a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩, ?_⟩
  rintro b ⟨v, d, t, r⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))

/-! ## Local certificate -/

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

abbrev port := Codec.fin 4

structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)

/-- Codec for sum labels. -/
abbrev label (M : ℕ) := (Codec.fin M).prod port

abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))

/-! ## Tree checks -/

/-! ## Header stats and checks -/

/-! ## Iteration -/

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_Game
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Single-gate arithmetic sensor interface

Finite, explicit, game-like variant of P1 §S. A game consists of a `defeated`
predicate on gates (of arbitrary finite sizes) satisfying some closure rules.
The sensor principle is the existence of such a predicate capturing cheap cell sums
yet incompatible with approximating a target.

This formulation avoids global recursion and any need to enumerate all branches or
manage angular limits. A game handles data at every place. Transfer can be invoked
on the fly; stop gauges are just another free move.

* The gate coefficients range over characteristic-zero fields.
* `defeated t r M`: think of `t ∈ [0,1]` as transfer budget **already spent**,
  and `r` an absolute rank tolerance. Larger `t, r` make this a stronger proposition.
* `step` is the paid move; to defeat an algebraic gate it suffices to come close
  (at enough embeddings, possibly to different precisions) to gates at those places
  known defeated.
* Heights and precisions use **natural logs**.
* Sizes of raw ports, norms of gauges, number of possible continuations and algebraic degrees
  don't enter the cost.

There is deliberately no rule about individual prices, asymptotic ensembles or powers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open MatrixApprox Arith Arith.Emb

class SensorPrinciple : Prop where
  defender (s : Target) : s.Valid → Nonempty (Defender s)

end OAI.NumberTheory.Transcendence.Tensor.Sensor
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

/-- Sensor, also without the catalyst bound. -/
class SensorStrong : Prop where
  defender (s : Target) : s.Admissible → Nonempty (Defender s)

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end


