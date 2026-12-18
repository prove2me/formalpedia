-- Prove2me | Definitions.hex_b1.hex_67.Def_OAIQ852BL001
-- name    : OAIQ852BL001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T01:39:41.194386+00:00
-- url     : https://prove2.me/theorems/b16728a9-fb76-5a0c-9eac-29d2bf94931c
-- title:
--   Definitions bundle OAIQ852BL001 of the split of OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math) at commit d8a83e9, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1574 declarations of OpenAI's Lean: 1334 definitions, 45 inductive types or structures, 25 instances and 170 theorems. The definitions and types are `OAI.NumberTheory.Beal.BoseDist.cdf`, `OAI.NumberTheory.Beal.BoseDist.zoom`, `OAI.NumberTheory.Beal.BoseSlice.Slice`, `OAI.NumberTheory.Beal.BoseSlice.degree`, `OAI.NumberTheory.Beal.Calibration.Act`, `OAI.NumberTheory.Beal.Calibration.Act.Vol`, `OAI.NumberTheory.Beal.Calibration.Act.Vol.pred`, `OAI.NumberTheory.Beal.Calibration.Act.idle`, `OAI.NumberTheory.Beal.Calibration.Act.idleVol`, `OAI.NumberTheory.Beal.Calibration.Act.logScale`, `OAI.NumberTheory.Beal.Calibration.Act.xOnly`, `OAI.NumberTheory.Beal.Calibration.Coord`, `OAI.NumberTheory.Beal.Calibration.GS.Orth`, `OAI.NumberTheory.Beal.Calibration.GS.Orth.len`, `OAI.NumberTheory.Beal.Calibration.GS.back`, `OAI.NumberTheory.Beal.Calibration.GS.corr`, `OAI.NumberTheory.Beal.Calibration.GS.emb`, `OAI.NumberTheory.Beal.Calibration.GS.front`, `OAI.NumberTheory.Beal.Calibration.GS.gram`, `OAI.NumberTheory.Beal.Calibration.GS.lengths`, `OAI.NumberTheory.Beal.Calibration.GS.liftedL`, `OAI.NumberTheory.Beal.Calibration.GS.liftedRank`, `OAI.NumberTheory.Beal.Calibration.GS.seg`, `OAI.NumberTheory.Beal.Calibration.GS.toll`, `OAI.NumberTheory.Beal.Calibration.GS.vol`, `OAI.NumberTheory.Beal.Calibration.Letter`, `OAI.NumberTheory.Beal.Calibration.Sweep.PrimeOK`, `OAI.NumberTheory.Beal.Calibration.SweepData.Noise`, `OAI.NumberTheory.Beal.Calibration.SweepData.Noise.vec`, `OAI.NumberTheory.Beal.Calibration.Taper.ramp`, `OAI.NumberTheory.Beal.Calibration.Tree.freq`, `OAI.NumberTheory.Beal.Calibration.Tree.inc`, `OAI.NumberTheory.Beal.Calibration.Tree.mgf`, `OAI.NumberTheory.Beal.Calibration.Tree.shift`, `OAI.NumberTheory.Beal.Calibration.XCoord`, `OAI.NumberTheory.Beal.Cyclic.Bridge.Framed`, `OAI.NumberTheory.Beal.Cyclic.Bridge.ht`, `OAI.NumberTheory.Beal.Cyclic.Bridge.size`, `OAI.NumberTheory.Beal.Cyclic.DegreeSix`, `OAI.NumberTheory.Beal.Cyclic.DegreeSix.At` and 1339 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory, in whole or in part: `Beal_Bose`, `Beal_Bose_Cost`, `Beal_Bose_SeedBasic`, `Beal_Bose_Slice`, `Beal_Calibration_Move`, `Beal_Calibration_MoveBounds`, `Beal_Calibration_MoveCosts`, `Beal_Calibration_SweepPrime`, `Beal_Calibration_SweepProtocol`, `Beal_Calibration_TaperDefinitions`, `Beal_Calibration_TaperRamp`, `Beal_Calibration_TaperThermal`, `Beal_Calibration_TreeDefinitions`, `Beal_Calibration_TreeMove`, `Beal_Cyclic_BridgeCyclicFrame`, `Beal_Cyclic_BridgeFrame`, `Beal_Cyclic_BridgeMetric`, `Beal_Cyclic_Cover`, `Beal_Cyclic_DegreeSix`, `Beal_Cyclic_DegreeSixBound`, `Beal_Cyclic_DegreeTwelve`, `Beal_Cyclic_DegreeTwelveBound`, `Beal_Cyclic_DegreeTwelveLocal`, `Beal_Cyclic_Directions`, `Beal_Cyclic_FiberGlobal`, `Beal_Cyclic_FiberLocal`, `Beal_Cyclic_Global`, `Beal_Cyclic_Local`, `Beal_Cyclic_LocalBridge`, `Beal_Cyclic_LocalRoot`, `Beal_Cyclic_LocalWitness`, `Beal_Cyclic_PrimeSum`, `Beal_Cyclic_RationalBounds`, `Beal_Degree_DegreeBound`, `Beal_Degree_Determinant`, `Beal_Degree_ExposedDeterminant`, `Beal_Degree_Gain`, `Beal_Degree_Segre`, `Beal_Degree_SingularValues`, `Beal_Degree_Span`, `Beal_Edwards_Bounds`, `Beal_Edwards_Descent`, `Beal_Edwards_Form`, `Beal_Edwards_Klein`, `Beal_Edwards_Search`, `Beal_Edwards_Sound`, `Beal_Edwards_Spec`, `Beal_Gauss_PriceAt`, `Beal_IntegerDifference`, `Beal_Jets`, `Beal_Packet`, `Beal_Pair_Sieve`, `Beal_PrimeEstimate_ErrorTerm`, `Beal_PrimitiveSum`, `Beal_ProbeCalculus_ReadProduct`, `Beal_ProbeCalculus_ReadTapBounds`, `Beal_Rate`, `Beal_Residue`, `Beal_SectorTap_Box`, `Beal_SectorTap_Casting`, `Beal_Spectral`, `Beal_SpectralBound_PrimeErrors`, `Beal_Weighted`, `Transcendence_Arith_Place_Defs`, `Transcendence_Arith_Place_FixedEmbedding`, `Transcendence_Arith_Place_Padic`, `Transcendence_Arith_Place_Value`, `Transcendence_MatrixApprox_Defs`, `Transcendence_MatrixApprox_PiKronecker`, `Transcendence_Schanuel_TensorPrice_Square`, `Transcendence_Shared_PolyAction_Basic`, `Transcendence_Shared_PolyAction_Defs`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ852BL005`, `OAIQ852BL006`, `OAIQ852BL007`, `OAIQ852BL008` and `OAIQ852BL009`; the statements `OAI.NumberTheory.Beal.Cyclic.DegreeSix.local_estimate_q852`, `OAI.NumberTheory.Beal.Cyclic.Fiber.valid_three_q852`, `OAI.NumberTheory.Beal.Cyclic.degreeSix_of_global_q852`, `OAI.NumberTheory.Beal.Cyclic.degreeTwelve_of_global_q852`, `OAI.NumberTheory.Beal.Cyclic.rationalBounds_q852`, `OAI.NumberTheory.Beal.Edwards.Good.almost_q852`, `OAI_NumberTheory_Beal_Edwards_Good_center`, `OAI_NumberTheory_Beal_Edwards_Good_center_q852`, `OAI.NumberTheory.Beal.Edwards.Good.flip_q852`, `OAI_NumberTheory_Beal_Edwards_Good_obstruct`, `OAI_NumberTheory_Beal_Edwards_Good_obstruct_q852`, `OAI_NumberTheory_Beal_Edwards_exclude345`, `OAI_NumberTheory_Beal_Edwards_exists_good`, `OAI.NumberTheory.Beal.Edwards.exists_good_q852`, `OAI.NumberTheory.Beal.Edwards.jacobian_q852`, `OAI_NumberTheory_Beal_Edwards_recoverY`, `OAI.NumberTheory.Beal.Edwards.recoverY_q852`, `OAI_NumberTheory_Beal_Edwards_recoverZ`, `OAI.NumberTheory.Beal.Edwards.recoverZ_q852`, `OAI_NumberTheory_Beal_Edwards_scale_polar`, `OAI.NumberTheory.Beal.Edwards.scale_polar_q852`, `OAI.NumberTheory.Beal.Edwards.shear_polar_q852`, `OAI.NumberTheory.Beal.Edwards.transvectant_q852`, `OAI_NumberTheory_Beal_Klein_IsMap_M`, `OAI_NumberTheory_Beal_Klein_IsMap_adj`, `OAI_NumberTheory_Beal_Klein_IsMap_cross`, `OAI_NumberTheory_Beal_Klein_IsMap_g3`, `OAI_NumberTheory_Beal_Klein_IsMap_h`, `OAI_NumberTheory_Beal_Klein_IsMap_mat_dot`, `OAI_NumberTheory_Beal_Klein_IsMap_mulVec`, `OAI_NumberTheory_Beal_Klein_IsMap_partials`, `OAI_NumberTheory_Beal_Klein_IsMap_q`, `OAI_NumberTheory_Beal_Klein_IsMap_vec_add`, `OAI_NumberTheory_Beal_Klein_IsMap_vec_scale`, `OAI_NumberTheory_Beal_Klein_Mat_adj_mul`, `OAI_NumberTheory_Beal_Klein_Mat_adj_mul_self`, `OAI_NumberTheory_Beal_Klein_Mat_adj_scale`, `OAI_NumberTheory_Beal_Klein_Mat_adj_transpose`, `OAI_NumberTheory_Beal_Klein_Mat_det_mul`, `OAI_NumberTheory_Beal_Klein_Mat_det_of_vol`, `OAI_NumberTheory_Beal_Klein_Mat_det_scale`, `OAI_NumberTheory_Beal_Klein_Mat_dot_mulVec`, `OAI_NumberTheory_Beal_Klein_Mat_map_transpose`, `OAI_NumberTheory_Beal_Klein_Mat_mulVec_cross`, `OAI_NumberTheory_Beal_Klein_Mat_mul_adj_self`, `OAI_NumberTheory_Beal_Klein_Mat_mul_scale`, `OAI_NumberTheory_Beal_Klein_Mat_scale_mul`, `OAI_NumberTheory_Beal_Klein_Mat_scale_mulVec`, `OAI_NumberTheory_Beal_Klein_Mat_scale_scale`, `OAI_NumberTheory_Beal_Klein_Mat_transpose_scale`, `OAI_NumberTheory_Beal_Klein_Phys_changeModel`, `OAI_NumberTheory_Beal_Klein_Phys_eval_model`, `OAI_NumberTheory_Beal_Klein_Phys_hom`, `OAI_NumberTheory_Beal_Klein_Vec_cross_scale`, `OAI_NumberTheory_Beal_Klein_Vec_dot_scale`, `OAI_NumberTheory_Beal_Klein_Vec_scale_cross`, `OAI_NumberTheory_Beal_Klein_Vec_scale_dot`, `OAI_NumberTheory_Beal_Klein_Vec_scale_scale`, `OAI_NumberTheory_Beal_Klein_finite347`, `OAI_NumberTheory_Beal_Pair_exclude`, `OAI.NumberTheory.Beal.PrimitiveSum.bac_q852` and `OAI.NumberTheory.Beal.PrimitiveSum.cab_q852`; the proofs of `OAI.NumberTheory.Beal.Cyclic.Fiber.valid_three_q852`, `OAI.NumberTheory.Beal.Cyclic.degreeSix_of_global_q852`, `OAI_NumberTheory_Beal_Klein_IsMap_M`, `OAI_NumberTheory_Beal_Klein_IsMap_adj`, `OAI_NumberTheory_Beal_Klein_IsMap_cross`, `OAI_NumberTheory_Beal_Klein_IsMap_g3`, `OAI_NumberTheory_Beal_Klein_IsMap_h`, `OAI_NumberTheory_Beal_Klein_IsMap_mat_dot`, `OAI_NumberTheory_Beal_Klein_IsMap_mulVec`, `OAI_NumberTheory_Beal_Klein_IsMap_partials`, `OAI_NumberTheory_Beal_Klein_IsMap_q`, `OAI_NumberTheory_Beal_Klein_IsMap_vec_add`, `OAI_NumberTheory_Beal_Klein_IsMap_vec_scale`, `OAI_NumberTheory_Beal_Klein_Mat_adj_mul`, `OAI_NumberTheory_Beal_Klein_Mat_adj_mul_self`, `OAI_NumberTheory_Beal_Klein_Mat_adj_scale`, `OAI_NumberTheory_Beal_Klein_Mat_adj_transpose`, `OAI_NumberTheory_Beal_Klein_Mat_det_mul`, `OAI_NumberTheory_Beal_Klein_Mat_det_of_vol`, `OAI_NumberTheory_Beal_Klein_Mat_det_scale`, `OAI_NumberTheory_Beal_Klein_Mat_dot_mulVec`, `OAI_NumberTheory_Beal_Klein_Mat_map_transpose`, `OAI_NumberTheory_Beal_Klein_Mat_mulVec_cross`, `OAI_NumberTheory_Beal_Klein_Mat_mul_adj_self`, `OAI_NumberTheory_Beal_Klein_Mat_mul_scale`, `OAI_NumberTheory_Beal_Klein_Mat_scale_mul`, `OAI_NumberTheory_Beal_Klein_Mat_scale_mulVec`, `OAI_NumberTheory_Beal_Klein_Mat_scale_scale`, `OAI_NumberTheory_Beal_Klein_Mat_transpose_scale`, `OAI_NumberTheory_Beal_Klein_Vec_cross_scale`, `OAI_NumberTheory_Beal_Klein_Vec_dot_scale`, `OAI_NumberTheory_Beal_Klein_Vec_scale_cross`, `OAI_NumberTheory_Beal_Klein_Vec_scale_dot`, `OAI_NumberTheory_Beal_Klein_Vec_scale_scale`, `OAI.NumberTheory.Beal.PrimitiveSum.bac_q852` and `OAI.NumberTheory.Beal.PrimitiveSum.cab_q852`.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory at commit d8a83e9

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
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
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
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
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval

section
-- module Solutions.OAIQ852BL.Beal_Bose_Cost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal
noncomputable section

open Real Filter Topology

/-- Geometric wire cost at distance (or positive part of displacement) `d`.
For score `s>0`. -/
def boseCost (d s : ℝ) : ℝ :=
  -(max d 0) * log (1 - exp (-s / max d 0))

open Finset

end
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

/-- Finite places, represented as prime ideals. Use the abbrev to
enable dot notation. -/
abbrev FinPlace := HeightOneSpectrum (𝓞 K)

/-- A place of a number field. -/
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]

namespace FinPlace

variable (v : FinPlace K)

/-- The rational prime below a prime. -/
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _

lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff

lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]

lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]

lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

abbrev place : Place K := .fin v

/-- Absolute ramification index. -/
def e : ℕ := v.asIdeal.ramificationIdx ℤ

/-- Absolute inertia degree. -/
def f : ℕ := v.asIdeal.inertiaDeg ℤ

def deg : ℕ := v.e * v.f

lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..

lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..

lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos

/-- The Mathlib finite place (alternative absolute value normalization). -/
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v

lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))

/-- The absolute value extending the usual p-adic one. For Mathlib's
normalization `v.mathlib`, take this to the power `v.deg`. -/
def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)

lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'

lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'

/-- Restrict a finite place along a field embedding. -/
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w

omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl

@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm

end FinPlace

/-- A finite place of specified residue characteristic `p`. -/
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}

variable {p : ℕ}

namespace PPlace

def place (v : PPlace K p) : Place K := .fin v.val

def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩

end PPlace

namespace Place

variable (v : Place K)

/-- Normalized to extend the usual absolute values on ℚ. -/
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv

def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg

/-- The place of ℚ below this place (`none` denotes infinity). -/
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime

def IsInf : Prop := v.base = none

def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)

section
variable (w : InfinitePlace K) (z : FinPlace K)

@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl

end

lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean

/-- Restrict along a field embedding. -/
def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)

@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]

@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]

end Place

lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x

namespace Place

variable (v : Place K)

/-- Wrapped completion of K. -/
structure Completion where
  toRaw : AbsoluteValue.Completion v.abv

def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cast of a rational in place completions is defined by composing
with the map from K. This avoids a diamond for the ℚ-algebra instance in
the special case K = ℚ. -/
instance instNormedFieldCompletion : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }

def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

instance instAlgebraCompletion : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }

instance instCharZeroCompletion : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl

instance instCompleteSpaceCompletion : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance

@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)

lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩

lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b

instance instIsUltrametricDistCompletionFin (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
instance instIsUltrametricDistCompletionPlace (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)

section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)

include hf

omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)

/-- Extend a norm-preserving embedding to completion. -/
def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom

lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry

@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)

@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0

end

end Place

namespace PPlace
variable (v : PPlace K p)

@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

/-- Inverse norm of a uniformizer, i.e. the smallest value > 1. -/
def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹

lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))

lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step

lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'

lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]

lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step

/-- Translate a valuation into a normalized absolute value. -/
def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)

lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _

lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h

lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]

@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl

@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]

@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n

lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]

lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]

lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1

lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)

lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]

lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]

lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]

lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)

lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩

end FinPlace

lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top

namespace FinPlace

variable (v : FinPlace K)

lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw

lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))

lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩

lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x

@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl

end FinPlace

namespace PPlace

@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..

lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩

lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective

end PPlace

lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]

instance instSubsingletonPPlaceRat : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩

namespace Place

variable (v : Place K)

@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..

open Filter

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_SeedBasic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open Filter Real
open scoped Topology

namespace Seed

/-- Field size in one slot (`n+1` is extension degree). -/
def q (p : Nat.Primes) (n : ℕ) : ℕ := p.val ^ (n + 1)

variable (p : Nat.Primes) (n : ℕ)

theorem one_lt_q : 1 < q p n :=
  one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero _)

instance instNeZeroNatQ : NeZero (q p n) := ⟨(lt_trans zero_lt_one (one_lt_q p n)).ne'⟩

section Labels
variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
variable {p n}

/-- Primitive root of order `q p n - 1`. -/
def root (p : Nat.Primes) (n : ℕ) : A :=
  haveI : NeZero (q p n - 1) := ⟨(Nat.sub_pos_of_lt (one_lt_q p n)).ne'⟩
  (HasEnoughRootsOfUnity.exists_primitiveRoot A (q p n - 1)).choose

/-- Single slot value, with label `0` duplicating label `1`. -/
def slot (x : Fin (q p n)) : A :=
  root A p n ^ (x.val - 1)

/-- Teich list; restore zero. -/
def teich (x : Fin (q p n)) : A :=
  if x = 0 then 0 else slot A x

end Labels

/-- Prime cutoff. -/
def cutoff (b : ℝ) : ℕ := ⌊√(√b)⌋₊

abbrev Index (b : ℝ) := {p : Nat.Primes // p.val < cutoff b}

scoped instance instFiniteIndex (b : ℝ) : Finite (Index b) :=
  Finite.of_injective (fun x => (⟨x.val.val, x.property⟩ : Fin (cutoff b)))
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg Fin.val h))

end Seed

namespace Seed
variable {b : ℝ}

local instance instFintypeIndex (b : ℝ) : Fintype (Index b) := Fintype.ofFinite _

end Seed
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open Filter
set_option autoImplicit false

variable {ι : Type}
  {u : Ultrafilter ι}
variable {X Y Z : ι → Type}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]

abbrev grid (x : ∀ i, D i → X i) (y : ∀ i, H i → Y i) (i) (z : D i × H i) :=
  (x i z.1, y i z.2)

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadTapBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open Filter
set_option autoImplicit false

variable {ι : Type}
  {u : Ultrafilter ι}
variable {X Y Z : ι → Type}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]

section

variable {X Y : Type}

theorem mean_const [Finite X] [Nonempty X] (c : ℝ) :
    (∑' _ : X, c) / Nat.card X = c := by
  let := Fintype.ofFinite X
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]
  field_simp

theorem kraft_range [Finite X] [Nonempty X] (f : X → Y) (s : Finset Y)
    (hs : (s : Set Y) ⊆ Set.range f) :
    ∑ _y ∈ s, Real.exp (-Real.log (Set.range f).ncard) ≤ 1 := by
  have hp : (0 : ℝ) < (Set.range f).ncard := by
    exact_mod_cast (Set.ncard_pos (Set.finite_range f)).mpr (Set.range_nonempty f)
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg, Real.exp_log hp,
      ← div_eq_mul_inv, div_le_one hp]
  have h := Set.ncard_le_ncard hs (Set.finite_range f)
  rw [Set.ncard_coe_finset] at h
  exact_mod_cast h

end

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open ProbeCalculus Filter MeasureTheory
open scoped ENNReal Topology

namespace Seed

/-- Upper bound on the entropy fee for the bit revealing the duplicate. -/
@[expose] def bitFee (q : ℕ) : ℝ := (Real.log q + 1) / q

end Seed

namespace BoseDist

open scoped Classical

/-- For a convex C¹ function, the Stieltjes function given by its derivative.
We will use this in the height coordinate at score 1. -/
@[expose] def cdf (F : ℝ → ℝ) : StieltjesFunction ℝ :=
  if h : Monotone (deriv F) then h.stieltjesFunction else .const ℝ 0

/-- Change to zoomed frequency, height `x` corresponding to `b / x`. -/
@[expose] def zoom (F : ℝ → ℝ) (b : ℝ) : Measure ℝ :=
  if 0 < b then (cdf F).measure.map (fun x => b / x) else 0

end BoseDist

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Slice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.BoseSlice
open Real Filter Topology

variable {m n : ℕ}

/-- Total degree of a word. -/
def degree (w : Fin n → Fin m) : Fin (n*m+1) :=
  ⟨∑ i, (w i).val, Nat.lt_add_one_of_le (by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => (w i).isLt.le))⟩

/-- Fixed-total-degree slice. -/
abbrev Slice (m n : ℕ) (D : Fin (n*m+1)) :=
  {w : Fin n → Fin m // degree w = D}

end OAI.NumberTheory.Beal.BoseSlice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable (p : ℕ) [Fact p.Prime]

/-- An approximate derivation. -/
structure Jet where
  D : PadicAlgCl p → ℂ_[p]
  add (x y : PadicAlgCl p) : ‖D (x + y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  mul (x y : PadicAlgCl p) : ‖D (x * y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖

/-- The ordinary valuation is bounded below, in units of primes. -/
def VBound {E : Type*} [Norm E] (x : E) (c : ℝ) : Prop := ‖x‖ ≤ (p : ℝ) ^ (-c)

/-- The ordinary valuation equals this value, in units of primes. -/
def VExact {E : Type*} [Norm E] (x : E) (c : ℝ) : Prop := ‖x‖ = (p : ℝ) ^ (-c)

variable {p}

/-- Jet estimates. -/
structure JBound (x : PadicAlgCl p) (c d : ℝ) : Prop where
  val : VBound p x c
  der (j : Jet p) : VBound p (j.D x) d

/-- Jet estimates where ordinary valuation is exact. -/
structure JExact (x : PadicAlgCl p) (c d : ℝ) : Prop where
  val : VExact p x c
  der (j : Jet p) : VBound p (j.D x) d

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Padic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite places, embeddings and completions

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* Normed ℚ_p-algebra and finite dimensionality.
* Local-global correspondence of embeddings.
* `PPlace.finrank` and `PPlace.card_fiber` both giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace PPlace

variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]

/-- Place induced by an embedding to an ultrametric field over ℚ_p. -/
def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose

@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]

variable {p}

lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp

@[simp] lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm

abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ

variable (v : PPlace K p)

lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm

lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm

instance instNormedAlgebraPadicCompletionPlace : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]

variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)

instance instFiniteDimensionalPadicCompletionPlace : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩

lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional

lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)

lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy

lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)

/-- Extend a field embedding to a completion. -/
def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose

@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x

variable (F) in
def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)

/-- A chosen embedding into an algebraic closure of ℚ_p. -/
def embedding : K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val

@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property

@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding

@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_FixedEmbedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Fixed embedding at a finite place, abbreviating `PPlace.embedding`.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Arith

scoped instance instFactPrimeValNat_solutions (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace FinPlace

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

def embedding : K →+* PadicAlgCl v.resPrime.val :=
  PPlace.embedding ⟨v, rfl⟩

@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.abv x :=
  PPlace.norm_embedding (p := v.resPrime.val) ⟨v, rfl⟩ x

end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Spectral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Spectral

open Real NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory
open scoped Matrix Classical BigOperators

/-- A unimodular row basis, weight and slope bounds.
All valuations and weights in log units. -/
structure Flag where
  mat : Matrix (Fin 2) (Fin 2) ℤ
  det : mat.det = 1
  w : ℝ
  c : ℝ
  d : ℝ
  w_nonneg : 0 ≤ w
  c_nonneg : 0 ≤ c
  d_le : d ≤ c

variable {K : Type} [Field K] [NumberField K]

namespace Flag
variable (F : Flag)

abbrev α := F.mat 0
abbrev β := F.mat 1

def cross {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  F.α 0 * z 1 - F.α 1 * z 0

def pivot {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  z 0 * F.β 1 - z 1 * F.β 0

def slope {R : Type*} [Field R] (z : Fin 2 → R) : R :=
  F.cross z / F.pivot z

def FitsLocal {p : ℕ} [Fact p.Prime] (z : Fin 2 → PadicAlgCl p) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (F.slope z) (F.c / log p) (F.d / log p)

def Fits (v : FinPlace K) (z : Fin 2 → K) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (v.embedding (F.slope z))
    (F.c / log v.resPrime.val) (F.d / log v.resPrime.val)

/-- Flag norm penalty determined by the metric `M`. -/
def fee (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  log ‖M.det‖ / 4 + log ‖(a ᵥ* M⁻¹) ⬝ᵥ a‖ / 2

def Null : Prop := F.w = 0 ∧ F.c = 0 ∧ F.d = 0

end Flag

def delta (v : FinPlace K) (z : Fin 2 → K) : ℝ :=
  -log (max (v.abv (z 0)) (v.abv (z 1)))

end OAI.NumberTheory.Beal.Spectral
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Move
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

open Matrix NumberField Real
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration

/-- Positions for graph rows. The two extra rows of L are zero. -/
abbrev XCoord (m : ℕ) := Fin m ⊕ Fin 2
abbrev Coord (m : ℕ) := XCoord m ⊕ Fin 2
abbrev Letter (m : ℕ) := Coord m ⊕ Coord m

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

/-- An action on a single factor. -/
structure Act (K : Type) [Field K] (m : ℕ) where
  mat : Matrix (Letter m) (Letter m) (𝓞 K)
  h : Letter m → ℝ

namespace Act

/-- Z letters are shorter than X letters (w = −2 log D). -/
def logScale (w : ℝ) : Letter m → ℝ := Sum.elim (fun _ => 0) (fun _ => w)

/-- Certificate for GS lengths of the rows after column scaling. -/
structure Vol (a : Act K m) (w : ℝ) where
  len : (K →+* ℂ) → Letter m → ℝ
  lo : (K →+* ℂ) → Matrix (Letter m) (Letter m) ℂ
  rank : Letter m → ℕ
  diag : ∀ σ i, lo σ i i = 1
  tri : ∀ σ i j, lo σ i j ≠ 0 → i = j ∨ rank j < rank i ∧ a.h i ≤ a.h j
  norm_sq : ∀ σ i,
    ∑ j, ‖(lo σ * a.mat.map (fun x => σ x)) i j‖^2 * exp (2 * logScale w j)
      ≤ exp (2 * len σ i)
  total : ∀ σ, ∑ i, len σ i = ∑ j : Letter m, logScale w j

def Vol.pred {a : Act K m} {w : ℝ} (v : a.Vol w) : ℝ :=
  ∑ i, a.h i * ∑ σ, v.len σ i

def idle : Act K m where
  mat := 1
  h _ := 0

def xOnly (M : Matrix (Coord m) (Coord m) (𝓞 K)) (h : Coord m → ℝ) : Act K m where
  mat := .fromBlocks M 0 0 1
  h := Sum.elim h (fun _ => 0)

end Act

open Spectral OAI.NumberTheory.Transcendence.Arith

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_MoveBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

open Filter Module

variable (U t : ℝ)
  (v : FinPlace K)

namespace Act

omit [NumberField K] in
lemma idle_unit : IsUnit (idle : Act K m).mat := isUnit_one

omit [NumberField K] in
lemma xOnly_unit {M : Matrix (Coord m) (Coord m) (𝓞 K)} (hM : IsUnit M) (h : Coord m → ℝ) :
    IsUnit (xOnly M h).mat := by
  rw [isUnit_iff_isUnit_det]
  rw [xOnly]
  dsimp
  rw [det_fromBlocks_zero₂₁,det_one,mul_one,← isUnit_iff_isUnit_det]
  exact hM

def idleVol (w : ℝ) : (idle : Act K m).Vol w where
  len _ := logScale w
  rank _ := 0
  lo _ := 1
  diag _ _ := Matrix.one_apply_eq _
  tri _ i j h := Or.inl (by simpa [Matrix.one_apply] using h)
  norm_sq σ i := by
    rw [idle]
    dsimp
    rw [one_mul, Matrix.map_one _ (by simp) (by simp)]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ h
      simp [Ne.symm h]
  total _ := rfl

end Act

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_MoveCosts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real Module Filter
open Spectral OAI.NumberTheory.Transcendence.Arith
open scoped Topology ComplexOrder BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

namespace GS

/-!
## Orthogonalization with a given order of rows
-/
section Gram

variable {i j : Type*} [Fintype i] [Fintype j]

/-- Row Gram matrix. -/
def gram (A : Matrix i j ℂ) : Matrix i i ℂ :=
  A * Aᴴ

/-- Log covolume (over ℂ). -/
def vol [DecidableEq i] (A : Matrix i j ℂ) : ℝ :=
  log ‖(gram A).det‖ / 2

/-- Eliminate below the diagonal, using rows in order of increasing rank. -/
structure Orth (r : i → ℕ) (A : Matrix i j ℂ) where
  inj : Function.Injective r
  pos : (gram A).PosDef
  L : Matrix i i ℂ
  diag (x : i) : L x x = 1
  tri {x y} : r x < r y → L x y = 0
  off {x y} : x ≠ y → gram (L * A) x y = 0

namespace Orth
variable {r : i → ℕ} {A : Matrix i j ℂ} (O : Orth r A)

/-- Log lengths after elimination. -/
def len (x : i) : ℝ :=
  log ‖gram (O.L * A) x x‖ / 2

end Orth
end Gram

/-!
## Lift lengths on the X alphabet to the full alphabet

The matrix has blocks `[A cA; 0 I]` where `c=0` in pure and negative moves
and `c=1` in the mixed move. We can process the X rows first even if
depths are negative (in that case `c=0`); the Z rows simply need projection
off the X row space. So given an orthogonalization for A, we build a
certificate (`exists_lift`) by block formulas. There is a toll, negligible
as the Z column log-scale w goes to −∞ and zero if `c=0`.
-/
section MoveLift

variable {r : Coord m → ℕ} {A : Matrix (Coord m) (Coord m) ℂ}

section
variable (w c : ℝ)

/-- Log-length increment from replicating a row on Z columns with factor c. -/
def toll : ℝ :=
  log (1 + c ^ 2 * exp (2 * w)) / 2

@[simp] lemma toll_zero : toll w 0 = 0 := by simp [toll]

def corr : ℝ :=
  -(c * exp (2 * w)) / (1 + c ^ 2 * exp (2 * w))

variable (O : Orth r A)

def liftedL : Matrix (Letter m) (Letter m) ℂ :=
  .fromBlocks O.L 0 (corr w c • A⁻¹) 1

def lengths : Letter m → ℝ :=
  Sum.elim (fun i => O.len i + toll w c) (fun _ => w - toll w c)

def liftedRank (r : Coord m → ℕ) : Letter m → ℕ :=
  Sum.elim r (fun _ => Finset.univ.sup r + 1)

end

/-- A rank function with the first block up front. -/
def front : Coord m → ℕ :=
  Sum.elim (fun i => (Fintype.equivFin _ i).val)
    (fun i => Fintype.card (XCoord m) + i.val)

/-- With second block up front. -/
def back : Coord m → ℕ :=
  Sum.elim (fun i => 2 + (Fintype.equivFin _ i).val) (fun i => i.val)

def emb (σ : K →+* ℂ) : 𝓞 K →+* ℂ :=
  σ.comp (algebraMap (𝓞 K) K)

end MoveLift

/-!
## Volumes via graph metric

Cipher rows `C = [I, -L]` and `Y = [0, I]`. The residual `proj` of Y after
eliminating C has Gram matrix inverse to the graph metric Xi. This gives
volume formulas for appending a flag row to C.
-/

/-!
## Costs for pure and mixed moves

Use `Orth.initial` on the relevant prefixes of A: cipher rows
(`head_len`) and cipher-plus-flag rows (`seg_len`).
-/
section MoveForward

variable (v : FinPlace K) (σ : K →+* ℂ)

def seg : XCoord m ⊕ Unit → Coord m := Sum.map id (fun _ => 0)

end MoveForward

/-!
## Negative move

Use the two padded rows to facilitate a unimodular completion. The
initial segment (`sent`) is now the pair `n Y + [B I] C`.
Choose B by archimedean lattice rounding so that this pair approximates
n times the projected rows (`approx_sent`); the identity block is
acceptable because the two padded rows have coefficient zero in the
projection matrix H.
-/

end GS

end OAI.NumberTheory.Beal.Calibration
end
end

section
-- module Solutions.OAIQ852BL.Beal_Packet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField
open scoped Matrix BigOperators

namespace OAI.NumberTheory.Beal

section
variable (K : Type) [Field K] (q : ℕ) (A : Type)

/-- Input signal and alphabet. -/
structure Leaf where
  α : Type
  [fin : Fintype α]
  [ne : Nonempty α]
  sig : α → Fin q → 𝓞 K

attribute [instance] Leaf.fin Leaf.ne

/-- Preliminary matrix and wrap-around scalar determine the gate. -/
structure Stage where
  δ : 𝓞 K
  M : Matrix (Fin q) (Fin q) (𝓞 K)

end

variable {K : Type} [Field K] {q : ℕ} {A : Type}

namespace Leaf
variable [NumberField K] (R : Leaf K q)

/-- Width (Ω in planning). -/
def width : ℝ := Real.log (Fintype.card R.α) / (q * (Module.finrank ℚ K : ℝ))

end Leaf

namespace Stage
variable (S : Stage K q)

/-- Twisted cyclic convolution. -/
def mul (x y : Fin q → 𝓞 K) (k : Fin q) : 𝓞 K :=
  ∑ i, ∑ j,
    if i.val + j.val = k.val then x i * y j
    else if i.val + j.val = k.val + q then S.δ * (x i * y j) else 0

/-- Bilinear gate. -/
def gate (x y : Fin q → 𝓞 K) : Fin q → 𝓞 K :=
  S.mul (S.M *ᵥ x) (S.M *ᵥ y)

/-- Size tolerance `c` for this gate and alphabet. -/
structure Tame [NumberField K] (R : Leaf K q) (c : ℝ) : Prop where
  input (σ : K →+* ℂ) (x : R.α) (i : Fin q) :
    ‖σ (R.sig x i)‖ ≤ Real.exp (R.width + c)
  output (σ : K →+* ℂ) (x y : R.α) (i : Fin q) :
    ‖σ (S.gate (R.sig x) (R.sig y) i)‖ ≤ Real.exp (2 * R.width + c)
end Stage

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Rate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal

open Filter
open scoped Topology

noncomputable section

/-- A large integer, together with its powers (opaque to protect large exponents). -/
structure Rate where
  /-- Integer parameter. Prefer `s.r 1` (real) or `s.n 1` (natural). -/
  base : ℕ
  one_lt_base : 1 < base
  log_big : 10^30 ≤ Real.log base
  /-- Real powers. -/
  r : ℤ → ℝ
  r_eq (k) : r k = (base : ℝ) ^ k
  /-- Natural powers. -/
  n : ℕ → ℕ
  n_eq (k) : n k = base ^ k

namespace Rate

variable (s : Rate)

theorem base_pos : 0 < s.base := lt_trans Nat.zero_lt_one s.one_lt_base
theorem cast_base_pos : (0 : ℝ) < s.base := Nat.cast_pos.2 s.base_pos

theorem r_pos (k) : 0 < s.r k := by rw [r_eq]; exact zpow_pos s.cast_base_pos k

@[simp] theorem r_zero : s.r 0 = 1 := by rw [r_eq, zpow_zero]

@[simp] theorem n_zero : s.n 0 = 1 := by rw [n_eq, pow_zero]

@[simp] theorem cast_n (k) : (s.n k : ℝ) = s.r k := by
  rw [n_eq, r_eq, Nat.cast_pow, zpow_natCast]

theorem injective_base : Function.Injective base := by
  rintro ⟨b, _, _, r, hr, n, hn⟩ ⟨b', _, _, r', hr', n', hn'⟩ h
  change b = b' at h
  subst b'
  obtain rfl : r = r' := funext fun i => (hr i).trans (hr' i).symm
  obtain rfl : n = n' := funext fun i => (hn i).trans (hn' i).symm
  rfl

instance instLinearOrder : LinearOrder Rate := LinearOrder.lift' base injective_base

end Rate

end

end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Residue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField

/-- Ring of integers modulo a rational integer (also defined for `n = 0`). -/
def ModO (K : Type*) [Field K] (n : ℕ) := 𝓞 K ⧸ Ideal.span {(n : 𝓞 K)}
deriving CommRing

variable {K : Type*} [Field K] {n : ℕ}

/-- Reduction modulo a rational integer. -/
def modO (n : ℕ) : 𝓞 K →+* ModO K n := Ideal.Quotient.mk _

theorem modO_surjective : Function.Surjective (modO (K := K) n) := Ideal.Quotient.mk_surjective

theorem modO_eq_zero {x : 𝓞 K} : modO n x = 0 ↔ (n : 𝓞 K) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

@[simp] theorem ModO.cast_self (n : ℕ) : (n : ModO K n) = 0 := by
  rw [← map_natCast (modO n), modO_eq_zero]

namespace ModO

@[simp] theorem smul_self (x : ModO K n) : n • x = 0 := by simp [nsmul_eq_mul]

/-- A homomorphism from the ring of integers into a group killed by `n` descends modulo `n`. -/
def liftAdd {G : Type*} [AddGroup G] (f : 𝓞 K →+ G) (h : ∀ x : G, n • x = 0) :
    ModO K n →+ G :=
  (modO n).toAddMonoidHom.liftOfSurjective modO_surjective ⟨f, by
    intro x hx
    obtain ⟨y, rfl⟩ := modO_eq_zero.mp hx
    rw [← nsmul_eq_mul, AddMonoidHom.mem_ker, map_nsmul, h]⟩

@[simp] theorem liftAdd_modO {G : Type*} [AddGroup G] (f : 𝓞 K →+ G)
    (h : ∀ x : G, n • x = 0) (x : 𝓞 K) :
    liftAdd f h (modO n x) = f x :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

/-- A ring homomorphism from the ring of integers to a ring where `n = 0` descends modulo `n`. -/
def lift {R : Type*} [Ring R] (f : 𝓞 K →+* R) (h : (n : R) = 0) :
    ModO K n →+* R :=
  Ideal.Quotient.lift _ f fun _ hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, h, zero_mul]

@[simp] theorem lift_modO {R : Type*} [Ring R] (f : 𝓞 K →+* R)
    (h : (n : R) = 0) (x : 𝓞 K) :
    lift f h (modO n x) = f x := Eq.refl _

variable {ι : Type*} [Finite ι]

def coords (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) : ModO K n →+ (ι → ZMod n) :=
  liftAdd (AddMonoidHom.pi fun i => (Int.castAddHom _).comp (b.coord i).toAddMonoidHom)
    (fun _ => funext fun _ => by simp [nsmul_eq_mul])

theorem coords_modO (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) (x : 𝓞 K) (i : ι) :
    coords b n (modO n x) i = b.equivFun x i := by
  rw [coords, liftAdd_modO]
  rfl

/-- Coordinate decomposition of `ModO`. -/
def equiv (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) : ModO K n ≃+ (ι → ZMod n) :=
  AddEquiv.ofBijective (coords b n) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x h
      obtain ⟨x, rfl⟩ := modO_surjective x
      have hd (i : ι) : (n : ℤ) ∣ b.equivFun x i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by rw [← coords_modO, h]; rfl)
      choose y hy using hd
      rw [modO_eq_zero]
      refine ⟨b.equivFun.symm y, b.equivFun.injective ?_⟩
      rw [← nsmul_eq_mul, map_nsmul, b.equivFun.apply_symm_apply]
      exact funext fun i => by simp [hy]
    · intro z
      refine ⟨modO n (b.equivFun.symm fun i => ZMod.cast (z i)), ?_⟩
      funext i
      rw [coords_modO, b.equivFun.apply_symm_apply, ZMod.intCast_zmod_cast])

@[simp] theorem equiv_modO (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) (x : 𝓞 K) (i : ι) :
    equiv b n (modO n x) i = b.equivFun x i :=
  coords_modO ..

instance instFiniteOfNumberFieldOfNeZeroNat [NumberField K] [NeZero n] : Finite (ModO K n) :=
  Finite.of_equiv _ (equiv (RingOfIntegers.basis K) n).symm.toEquiv

/-- Explicit representatives in an integral basis (mainly used for positive `n`). -/
def rep (b : Module.Basis ι ℤ (𝓞 K)) (x : ModO K n) : 𝓞 K :=
  b.equivFun.symm fun i => ZMod.cast (equiv b n x i)

@[simp] theorem modO_rep (b : Module.Basis ι ℤ (𝓞 K)) (x : ModO K n) :
    modO n (rep b x) = x :=
  (equiv b n).injective (funext fun i => by
    rw [equiv_modO, rep, b.equivFun.apply_symm_apply, ZMod.intCast_zmod_cast])

end ModO
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepPrime
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

open OAI.NumberTheory.Transcendence.Arith Filter

namespace Sweep

/-- Desired properties of a sweep place. -/
structure PrimeOK (g : Rate) (v : FinPlace K) : Prop where
  large : exp (2 * g.r 70000) ≤ v.resPrime.val
  small : ∀ (σ : K →+* ℂ) (z : ModO K (v.resPrime.val ^ 2)),
    ‖σ (ModO.rep (RingOfIntegers.basis K) z)‖ ≤ exp (g.r 490000)

end Sweep
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepProtocol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

/-- Alphabet of noise symbols. -/
structure Noise (K : Type) [Field K] where
  α : Type
  [fin : Finite α]
  [ne : Nonempty α]
  play : α → 𝓞 K

attribute [instance] Noise.fin Noise.ne

variable [Fintype A]
  (n : Noise K)

def Noise.vec (i : Fin q) (z : Fin q × A → n.α) (a : A) : 𝓞 K :=
  n.play (z (i, a))

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TaperDefinitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal.Calibration
open Spectral NumberField Filter
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K]

-- q852 port: named copy of Lean's auxiliary `Taper._proof_5` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.Taper.q852aux_5 :
    @CharZero.{0} Real
      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real
        (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `Taper._proof_4` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.Taper.q852aux_4 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

end OAI.NumberTheory.Beal.Calibration
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TaperRamp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

variable {q : ℕ}

/-- Depth to try to reach for a leaf. -/
def ramp (H : ℝ) (i : Fin q) : ℝ := H - H / q * i.val

-- q852 port: named copy of Lean's auxiliary `top₁._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.Taper.top₁.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `waste._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.Taper.waste.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

end OAI.NumberTheory.Beal.Calibration.Taper
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Box
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Real NumberField

variable {K J S : Type}

def interval (r : ℝ) : Set ℤ := Set.Icc (-⌊exp r⌋) ⌊exp r⌋

/-- Centered integral box indexed by `J × S`, row log-radii `r`. -/
def Box (S : Type) (r : J → ℝ) :=
  ∀ k : J × S, interval (r k.1)

instance instNonemptyBox (r : J → ℝ) : Nonempty (Box S r) :=
  ⟨fun _ => ⟨0, by constructor <;> simpa using Int.floor_nonneg.mpr (exp_pos _).le⟩⟩

instance instFiniteBox [Finite J] [Finite S] (r : J → ℝ) : Finite (Box S r) := by
  unfold Box interval
  infer_instance

variable [Field K] [Finite S] {r : J → ℝ}

/-- Decode each row of a box in an integral basis. -/
def Box.val (b : Module.Basis S ℤ (𝓞 K)) (x : Box S r) (j : J) : 𝓞 K :=
  b.equivFun.symm fun i => x (j, i)

theorem Box.val_injective (b : Module.Basis S ℤ (𝓞 K)) :
    Function.Injective (Box.val (r := r) b) := by
  intro x y h
  funext ⟨j, i⟩
  exact Subtype.ext (congrFun (b.equivFun.symm.injective (congrFun h j)) i)

theorem Box.val_bound (b : Module.Basis S ℤ (𝓞 K)) (x : Box S r) (j : J) (i : S) :
    |(b.equivFun (x.val b j) i : ℝ)| ≤ exp (r j) := by
  rw [val, b.equivFun.apply_symm_apply, ← Int.cast_abs]
  exact Int.le_floor.mp (abs_le.mpr (x (j,i)).property)

theorem card_Icc {a b : ℤ} (h : a ≤ b) :
    (Nat.card (Set.Icc a b) : ℝ) = b - (a : ℝ) + 1 := by
  rw [← Finset.coe_Icc, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    show (b : ℝ) - a + 1 = b + 1 - (a : ℝ) by ring]
  exact_mod_cast Int.card_Icc_of_le a b (by omega)

theorem card_interval (r : ℝ) :
    (Nat.card (interval r) : ℝ) = 2 * ⌊exp r⌋ + 1 := by
  have h := Int.floor_nonneg.mpr (exp_pos r).le
  rw [interval, card_Icc (by omega), Int.cast_neg]
  ring

omit [Finite S] in
theorem log_card_Box [Fintype J] [Fintype S] (r : J → ℝ) :
    log (Nat.card (Box S r)) = ∑ k : J × S, log (2 * ⌊exp (r k.1)⌋ + 1 : ℝ) := by
  rw [Box, Nat.card_pi, Nat.cast_prod]
  simp_rw [card_interval]
  rw [Real.log_prod]
  intro k _
  have h := Int.floor_nonneg.mpr (exp_pos (r k.1)).le
  positivity

theorem log_card_Box_le [Finite J] {R : ℝ} (hR : 0 ≤ R) (hr : ∀ j, r j ≤ R) :
    log (Nat.card (Box S r)) ≤ Nat.card (J × S) * (R + 2) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite S
  rw [log_card_Box, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := Int.floor_nonneg.mpr (exp_pos (r k.1)).le
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h' := (Int.floor_le (exp (r k.1))).trans (exp_le_exp.mpr (hr k.1))
  nlinarith [one_le_exp_iff.mpr hR, Real.add_one_le_exp (2:ℝ)]

variable {X : Type} [Finite X] [Nonempty X]

theorem log_range_le {Y : Type} [Fintype J] (f : X → Y)
    (c : Y → J → ℤ) (hc : Function.Injective c)
    (lo hi : J → ℝ) (h : ∀ x j, (c (f x) j : ℝ) ∈ Set.Icc (lo j) (hi j)) :
    log (Set.range f).ncard ≤ ∑ j, log (hi j - lo j + 1) := by
  let s (j : J) := Set.Icc ⌈lo j⌉ ⌊hi j⌋
  have hm (x : X) (j) : c (f x) j ∈ s j :=
    ⟨Int.ceil_le.mpr (h x j).1, Int.le_floor.mpr (h x j).2⟩
  let g (y : Set.range f) (j) : s j := ⟨c y j, by obtain ⟨_, x, rfl⟩ := y; exact hm x j⟩
  have hg : Function.Injective g := fun _ _ he =>
    Subtype.ext (hc (funext fun j => congrArg Subtype.val (congrFun he j)))
  rw [← Nat.card_coe_set_eq]
  refine (Real.log_le_log (by exact_mod_cast Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective g hg))).trans ?_
  have hn (j) : (s j).Nonempty := ⟨_, hm (Classical.arbitrary X) j⟩
  have hp (j) : 0 < (Nat.card (s j) : ℝ) := by
    have : Nonempty (s j) := (hn j).to_subtype
    exact_mod_cast Nat.card_pos
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod (fun j _ => (hp j).ne')]
  refine Finset.sum_le_sum fun j _ => Real.log_le_log (hp j) ?_
  rw [card_Icc (Set.nonempty_Icc.mp (hn j))]
  linarith [Int.le_ceil (lo j), Int.floor_le (hi j)]

theorem log_le_log_add {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y + y * δ) :
    log x ≤ log y + δ := by
  rw [← sub_le_iff_le_add', ← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith

theorem log_widen {r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) :
    log (2 * (exp r + exp (r+ℓ)) + 1) ≤
      log (2 * ⌊exp (r+ℓ)⌋ + 1 : ℝ) + 4 * exp (-ℓ) := by
  have h₁ := one_le_exp_iff.mpr hr
  have h₂ := one_le_exp_iff.mpr (add_nonneg hr hℓ)
  have hf := Int.lt_floor_add_one (exp (r+ℓ))
  have hy : exp (r+ℓ) ≤ 2 * ⌊exp (r+ℓ)⌋ + 1 := by linarith
  refine log_le_log_add (by positivity) (lt_of_lt_of_le (exp_pos _) hy) ?_
  have h₃ := mul_le_mul_of_nonneg_right hy (exp_pos (-ℓ)).le
  rw [← exp_add, add_neg_cancel_right] at h₃
  linarith

theorem log_range_sub [Finite J] (b : Module.Basis S ℤ (𝓞 K)) (f : X → J → 𝓞 K)
    (hr : ∀ j, 0 ≤ r j)
    (h : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j))
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    log (Set.range (fun z : X × Box S (fun j => r j + ℓ) =>
      f z.1 - z.2.val b)).ncard ≤
      log (Nat.card (Box S (fun j => r j + ℓ))) + Nat.card (J × S) * (4 * exp (-ℓ)) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite S
  let c (y : J → 𝓞 K) (k : J × S) := b.equivFun (y k.1) k.2
  have hc : Function.Injective c := fun _ _ he => funext fun j =>
    b.equivFun.injective (funext fun i => congrFun he (j,i))
  let hi (k : J × S) := exp (r k.1) + exp (r k.1 + ℓ)
  refine (log_range_le _ c hc (fun k => -hi k) hi ?_).trans ?_
  · rintro ⟨x,y⟩ ⟨j,i⟩
    simp only [hi, c, Pi.sub_apply, map_sub, Int.cast_sub]
    exact abs_le.mp ((abs_sub _ _).trans (add_le_add (h x j i) (y.val_bound b j i)))
  · rw [log_card_Box, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sub_neg_eq_add, ← two_mul]
    exact log_widen (hr _) hℓ

open Filter

theorem eventually_injOn_modO [NumberField K] {s : Set (𝓞 K)} (hs : s.Finite) :
    ∀ᶠ m : ℕ in atTop, Set.InjOn (modO m) s := by
  let b := NumberField.RingOfIntegers.basis K
  refine hs.eventually_all.mpr fun x _ => hs.eventually_all.mpr fun y _ => ?_
  have hh : ∀ᶠ m : ℕ in atTop, ∀ i, (b.equivFun (x-y) i).natAbs < m :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  filter_upwards [hh] with m hm hxy
  have hz : modO m (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [← sub_eq_zero]
  refine b.equivFun.injective ?_
  rw [map_zero]
  funext i
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (m : ℤ)) _ (by simpa using hm i)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ModO.equiv_modO, hz]
  simp

omit [Nonempty X] in
theorem exists_bound (b : Module.Basis S ℤ (𝓞 K)) (f : X → 𝓞 K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ exp R := by
  obtain ⟨R, hR⟩ := Finite.exists_le
    (fun p : X × S => |(b.equivFun (f p.1) p.2 : ℝ)|)
  refine ⟨max R 0, le_max_right _ _, fun x i => (hR (x,i)).trans ?_⟩
  linarith [le_max_left R 0, Real.add_one_le_exp (max R 0)]

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Casting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Filter NumberField Real

/-- Single-cut fee. `n` counts integer coordinates, `H` is depth,
`D` bounds sector length, `R` bounds initial log-radius, `ℓ` is slack. -/
@[expose] def fee (n H D R ℓ : ℝ) : ℝ :=
  H * n * (R + 14 + 4*D) * exp (-ℓ/4)

theorem fee_tendsto (n H D R : ℝ) :
    Tendsto (fee n H D R) atTop (nhds 0) := by
  have ht : Tendsto (fun ℓ : ℝ => -ℓ/4) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const (by norm_num)
  unfold fee
  simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (H*n*(R+14+4*D))

theorem absorb {D R ℓ : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) :
    (4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹ ≤
      (R + 14 + 4*D) * exp (-ℓ/4) := by
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_assoc, ← exp_add,
    show -ℓ/4 + ℓ/2 = ℓ/4 by ring]
  have hv := Real.add_one_le_exp (ℓ/4)
  have hw : 1 ≤ exp (ℓ/4) := one_le_exp_iff.mpr (by positivity)
  nlinarith

theorem fee_bound {n H D R ℓ w v x y : ℝ}
    (hn : 0 ≤ n) (hH : 0 ≤ H) (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hw : 0 ≤ w) (hy : 0 ≤ y)
    (hu : w ≤ H * (1 + exp (ℓ/2) * D))
    (hv : w ≤ v + H * (exp (ℓ/2))⁻¹)
    (hb : y ≤ n * (R+2*ℓ+2))
    (hx : x ≤ y + n * (4 * exp (-ℓ))) :
    w*x - v*y ≤ fee n H D R ℓ := by
  have hs : 1 ≤ exp (ℓ/2) := one_le_exp_iff.mpr (by positivity)
  have hu' : w ≤ H * (exp (ℓ/2) * (1+D)) :=
    hu.trans (mul_le_mul_of_nonneg_left (by linarith) hH)
  calc
    _ = w * (x-y) + (w-v)*y := by ring
    _ ≤ (H * (exp (ℓ/2) * (1+D))) * (n * (4 * exp (-ℓ)))
        + (H * (exp (ℓ/2))⁻¹) * (n * (R+2*ℓ+2)) := by
      refine add_le_add ?_ (mul_le_mul ((sub_le_iff_le_add').mpr hv) hb hy (by positivity))
      rw [mul_comm w, mul_comm (H * _)]
      exact mul_le_mul ((sub_le_iff_le_add').mpr hx) hu' hw (by positivity)
    _ = H*n * ((4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹) := by
      have he : exp (ℓ/2) * exp (-ℓ) = (exp (ℓ/2))⁻¹ := by
        rw [← exp_add, ← exp_neg]
        congr 1
        ring
      rw [← he]
      ring
    _ ≤ H*n * ((R + 14 + 4*D) * exp (-ℓ/4)) :=
      mul_le_mul_of_nonneg_left (absorb hD hR hℓ) (by positivity)
    _ = _ := by rw [fee, mul_assoc (H*n)]

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TaperThermal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus
open scoped BigOperators

variable {q : ℕ}
  {A : Type}
  [Fintype A]
  {v : FinPlace K}
  {H : ℝ}

-- q852 port: named copy of Lean's auxiliary `gain._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.Taper.gain.q852aux_2 :
    @CharZero.{0} Real
      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real
        (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `gain._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.Taper.gain.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

end OAI.NumberTheory.Beal.Calibration.Taper
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TreeMove
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-letter frames

How to turn an action with its volume certificate (`Act.Vol`) into
a frame, with optional markers. See `TreeFrame.lean` for context.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K]

open Spectral Filter
variable {m : ℕ}

/-- Width increment: X packets expand twice, Z packets once. -/
def inc : Letter m → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)

/-- Corresponding increment of output scale. -/
def shift (D : ℕ) (i : Letter m) : ℝ := 2 * (inc i * log D)

end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TreeDefinitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K]

open Spectral

variable {D : ℕ}
  {g : Rate}
  {ε : ℝ}

variable {A J : Type}

/-- Band multiplier at a level. -/
def freq (g : Rate) (l : ℕ) : ℝ :=
  exp ((g.r 10000 - l) * g.r 50000)

def mgf (g : Rate) [Fintype A] (h : A → ℝ) : ℝ :=
  𝔼 i, exp (g.r (-5200) * ((𝔼 j, h j) - h i))

/-! Selection target, without parent-node data. -/

end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Cover
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

scoped instance instFactPrimeValNat_solutions (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

inductive Shape
  | square
  | hex
  deriving DecidableEq

namespace Shape

def n : Shape → ℕ
  | .square => 2
  | .hex => 3

def e : Shape → ℕ
  | .square => 0
  | .hex => 1

/-- The cyclotomic identity α² + e α + 1 = 0. -/
def Root (s : Shape) {K : Type*} [Field K] (w : K) : Prop :=
  w^2 + (s.e : K) * w + 1 = 0

def row (s : Shape) {K : Type*} [Field K] (w z : K) : Fin 2 → K :=
  ![1 - z, w - (-w - s.e)*z]

def delta (s : Shape) : ℝ :=
  Real.log (Real.sqrt (4 - (s.e : ℝ)^2))

/-- Log norm of flag. Shorter if z^n=1, longer if z^n=-1. -/
def weightLog : Shape → (short : Bool) → ℝ
  | .square, true => 0
  | .square, false => Real.log 2 / 2
  | .hex, true => Real.log (4/3) / 4
  | .hex, false => Real.log 12 / 4

end Shape

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

/-- Value of discriminating integer n. -/
def wild (s : Shape) (p : ℕ) : ℝ := if p = s.n then 1 else 0

/-- Value of determinant. -/
def vd (s : Shape) (p : ℕ) : ℝ :=
  match s with
  | .square => s.wild p
  | .hex => s.wild p / 2

/-- Value of content of a flag row (cyclic matrix at flag root). -/
def vf (s : Shape) (p : ℕ) (short : Bool) : ℝ :=
  if short then s.vd p else if s = .square then s.vd p / 2 else 0

/-- Depth in flag coordinates. -/
def depth (s : Shape) (p : ℕ) (short : Bool) (m : ℝ) : ℝ :=
  m - s.wild p + s.vd p - 2 * s.vf p short

/-- Active sign: short flags near +1. -/
def ε {R : Type*} [One R] [Neg R] (short : Bool) : R :=
  if short then 1 else -1

/-- Weight estimate per unit in jet parameters c,d. -/
def score (q σ c d : ℝ) : ℝ :=
  2 * (exp (-σ / 2) * sqrt q * sqrt (d * (2*c - d)) - c) / (q - 1)

/-- Local estimates available in cyclic height inequality. -/
inductive Local (s : Shape) (p : Nat.Primes) (q : ℝ) (x : PadicAlgCl p.val) (gain : ℝ) : Prop where
  | inactive {m D : ℝ} (h : JExact x m (m - D)) (hD : 0 ≤ D)
      (hg : gain ≤ min (-s.vd p.val)
        (s.vd p.val - s.wild p.val - D + |m|/s.n))
  | active (short : Bool) {m : ℝ} (c d : ℝ)
      (h : JBound (x - ε short) m (m - 1))
      (hm : s.vd p.val < m - s.wild p.val)
      (hc : c ≤ s.depth p.val short m)
      (hd : d ≤ s.depth p.val short m - 1)
      (hd0 : 0 ≤ d)
      (hdc : d ≤ c)
      (hg : gain ≤ 2 * s.vf p.val short + score q (s.weightLog short) c d)
  | light (short : Bool) {m : ℝ}
      (h : JBound (x - ε short) m (m - 1))
      (hm : s.vd p.val < m - s.wild p.val)
      (hg : gain ≤ 2 * s.vf p.val short + min 0 (s.depth p.val short m - 1))

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_LocalBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Spectral

def Shape.penalty (s : Shape) (F : Flag) : ℝ :=
  let a : ℝ := F.α 0
  let b : ℝ := F.α 1
  (log (a^2 + s.e * a * b + b^2) + log 2 - s.delta) / 2

/-- Height correction at a finite place. -/
def Shape.corr (s : Shape) {p : ℕ} [Fact p.Prime] (w z : PadicAlgCl p) : ℝ :=
  log (max 1 ‖z‖) - log (max ‖s.row w z 0‖ ‖s.row w z 1‖)

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_BridgeMetric
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral
open scoped ComplexConjugate Matrix

variable (s : Shape)

/-- Unscaled discriminant length. -/
def D : ℝ := sqrt (4 - (s.e : ℝ)^2)

/-- Squared norm of a complex row. -/
def Q (y : Fin 2 → ℂ) : ℝ :=
  ((s.D * ‖y 0‖)^2 + ‖2 * y 1 + s.e * y 0‖^2) / (2 * s.D)

/-- The target graph matrix after normalization to determinant one. -/
def target : Matrix (Fin 2) (Fin 2) ℂ :=
  ((s.D : ℂ)⁻¹) • !![2, -(s.e : ℂ); -(s.e : ℂ), 2]

open Filter Topology

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Weighted
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
A small API for bookkeeping sums over finite places; product formula in
this notation. Wraps `OAI.NumberTheory.Transcendence.Arith.Place.Product`.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Weighted

open Function Filter Topology Real OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

variable {K : Type*} [Field K] [NumberField K]

/-- Weighted `finsum` over finite places. -/
def wsum (f : FinPlace K → ℝ) : ℝ :=
  ∑ᶠ v, v.place.weight * f v

end OAI.NumberTheory.Beal.Weighted
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_BridgeFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators

variable {K : Type} [Field K] [NumberField K]

variable (s : Shape)

def size (σ : K →+* ℂ) (y : Fin 2 → K) : ℝ :=
  s.Q (fun i ↦ σ (y i))

/-- Double logarithmic height with chosen metric. -/
def ht (y : Fin 2 → K) : ℝ :=
  (𝔼 σ : K →+* ℂ, log (size s σ y)) - 2 * wsum (fun v ↦ delta v y)

/-- A row included, together with all conjugates up to scale, in a
family of rows forming a tight frame in each complex embedding. -/
def Framed (y : Fin 2 → K) (L : ℝ) : Prop :=
  0 < L ∧ ∃ (ι : Type) (_ : Fintype ι) (z : ι → Fin 2 → K),
    (∃ i, y = z i) ∧
    (∀ i, z i 0 ≠ 0) ∧
    (∀ τ : Gal(K/ℚ), ∃ i, τ (y 1 / y 0) = z i 1 / z i 0) ∧
    ∀ (σ : K →+* ℂ) r t,
      ∑ i, conj (σ (z i r)) * σ (z i t) / (size s σ (z i) : ℂ) =
        L * s.target r t

end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Global
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

abbrev Qbar := AlgebraicClosure ℚ

def primeSum (g : Nat.Primes → ℝ) : ℝ :=
  ∑ᶠ p : Nat.Primes, g p * log p.val

/-- Budget, ex δ and frame size. Uses numerical upper bound
−2γ − 2 log (2π) < −4.83. -/
def budget (q : ℝ) : ℝ :=
  2 * log q + 2 * (q / (q-1) * log q - log (q-1)) - 4.83

abbrev LocalPred :=
  Shape → (p : Nat.Primes) → ℝ → PadicAlgCl p.val → ℝ → Prop

def inverseStable (w : Qbar) (R : Finset Qbar) : Prop :=
  ∀ t ∈ R, ∀ σ : Qbar →+* Qbar,
    (σ w = w → σ t ∈ R) ∧ (σ w ≠ w → (σ t)⁻¹ ∈ R)

def padVal {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) : ℝ :=
  -log ‖x‖ / log p

def Shape.padMin (s : Shape) {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) : ℝ :=
  2 / s.n * min (padVal a) (padVal b)

def Global (Local : LocalPred) : Prop :=
  ∀ (s : Shape) (w : Qbar) (R : Finset Qbar)
    {ι : Type} [Fintype ι] [Nonempty ι]
    (a b : ι → Qbar) (q A : ℝ) (g cap : Nat.Primes → ℝ),
    s.Root w →
    inverseStable w R →
    (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) →
    (∀ i, a i / b i ∈ R) →
    1 < q →
    g.HasFiniteSupport → cap.HasFiniteSupport →
    (∀ i (σ : Qbar →+* ℂ),
      log (‖σ (a i)‖ ^ ((2:ℝ)/s.n) + ‖σ (b i)‖ ^ ((2:ℝ)/s.n)) ≤ A) →
    (∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ,
        (∀ i, Local s p q (σ (a i) / σ (b i)) (d i) ∧
          s.padMin (σ (a i)) (σ (b i)) ≤ cap p) ∧
        Fintype.card ι * g p ≤
          ∑ i, (d i + s.padMin (σ (a i)) (σ (b i)))) →

    9 + primeSum cap ≤ A →
    primeSum g ≤
      A + s.delta + max 0 (log ((s.n : ℝ) * R.card / 2) + budget q)

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_BridgeCyclicFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators

variable {K : Type} [Field K] [NumberField K]

lemma qbar_algClosure [Algebra ℚ Qbar] : IsAlgClosure ℚ Qbar := by
  convert! AlgebraicClosure.instIsAlgClosure ℚ using 1
  all_goals try with_reducible_and_instances rfl
  exact Subsingleton.elim ..

lemma qbar_alg [Algebra ℚ Qbar] : Algebra.IsAlgebraic ℚ Qbar :=
  qbar_algClosure.isAlgebraic

attribute [local instance] qbar_alg

end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimitiveSum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shared interface for estimates on primitive sums -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real

structure PrimitiveSum (a b c : ℕ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  ab : a.Coprime b
  bc : b.Coprime c
  ac : a.Coprime c
  eqn : a = b+c ∨ b = a+c ∨ c = a+b

def Full (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → k ≤ n.factorization p

def logHt (a b c : ℕ) : ℝ := log (max a (max b c) : ℕ)

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_DegreeSix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

inductive ShortWeight : ℕ → ℝ → Prop where
  | four : ShortWeight 4 0.22362
  | five : ShortWeight 5 0.25609
  | seven : ShortWeight 7 0.28297
  | eleven : ShortWeight 11 0.29906

inductive LongWeight : ℕ → ℝ → Prop where
  | four : LongWeight 4 0.08986
  | five : LongWeight 5 0.11453
  | seven : LongWeight 7 0.13496
  | eleven : LongWeight 11 0.14718

structure DegreeSix : Prop where
  bound {A J C a b : ℕ} {i j : ℝ} :
    PrimitiveSum A J C → ShortWeight a i → LongWeight b j →
    Full a A → Full b J → Full 3 C →
    i * log A + j * log J ≤ max (logHt A J C / 3) 10 + 2.333

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_PrimeSum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Convenience lemmas for prime sums and valuations. -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Function

structure HasPrimeSum (f : Nat.Primes → ℝ) (x : ℝ) : Prop where
  fin : f.HasFiniteSupport
  eq : primeSum f = x

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_DegreeSixBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Shape Real

namespace DegreeSix

variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}

/-! ## Constants -/

def w (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0
def cap (p : Nat.Primes) := 2 / 3 * w p

/-- Rates allowable for multiplicity at least M. -/
def Rate (s : Bool) (M i : ℝ) : Prop :=
  4 ≤ M ∧ 2*i ≤ 1 - 2/M ∧ 2*i ≤ score 4 (hex.weightLog s) 1 (1 - 2/M)

/-- Gain including common-factor correction. -/
def At (p : Nat.Primes) (r t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p 4 (r/t) (g - hex.vd p.val - hex.padMin r t) ∧ hex.padMin r t ≤ cap p

/-! ## Active primes -/

variable {s : Bool} {m M : ℝ}

/-! ## Inactive primes -/

/-! ## Local calculations -/

variable {x y : PadicAlgCl p.val} {X Y : ℤ}

/-- Simultaneous coarse (integral) and fine (multiplicity) bounds on a square root. -/
structure Input (p : Nat.Primes) (x : PadicAlgCl p.val) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  jet : JExact x (m/2) (max 0 (m/2 - 1) - w p)

/-! ## Archimedean estimate -/

/-! ## Envelope -/

end DegreeSix

open DegreeSix

end OAI.NumberTheory.Beal.Cyclic
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_DegreeTwelve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

structure DegreeTwelve : Prop where
  bound {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    60 ≤ logHt T N Q →
    0.2001 * log T ≤ 4.39 + log (sqrt N + sqrt Q) / 3
  lt {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    max N Q ≤ 2*T →
    max T (max N Q) < 2^206
  sharp {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    256*N ≤ Q →
    max T (max N Q) < 2^191

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_LocalRoot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

namespace Cyclic.Shape

variable (s : Shape) (p : ℕ)

variable [Fact p.Prime]

/-- Velocity of row coordinate 2. -/
def vel {K : Type*} [Field K] (w : K) : K := w + s.e

/-- Determinant of the rows at 0 and infinity. -/
def det {K : Type*} [Field K] (w : K) : K := w + s.vel w

end Cyclic.Shape
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_DegreeTwelveLocal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

open Real Shape

/-! ## Packet -/

variable {K : Type*} [Field K]

def A (i u v : K) := i * (u + v)
def B (u v : K) := u - v

def rot (i u : K) : Fin 4 → K := ![u, i*u, -u, -(i*u)]

def q : ℝ := 31/8

def e₂ (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0
def e₃ (p : Nat.Primes) : ℝ := if p.val = 3 then 1 else 0

def rate : ℝ := 0.2001
def fee (p : Nat.Primes) := e₂ p + e₃ p / 2
def cap (p : Nat.Primes) := (2/3) * e₂ p

variable {p : Nat.Primes}

/-- A lower bound on local gain including common-factor correction. -/
def Good (p : Nat.Primes) (a b : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p q (a / b) (g - hex.padMin a b) ∧ hex.padMin a b ≤ cap p

def Point (p : Nat.Primes) (i u v : PadicAlgCl p.val) := Good p (A i u v) (B u v)

def Packet (p : Nat.Primes) (i u v : PadicAlgCl p.val) (m : ℝ) : Prop :=
  ∃ g₀ g₁ g₂ g₃,
    Point p i u v g₀ ∧ Point p i (i*u) v g₁ ∧ Point p i (-u) v g₂ ∧ Point p i (-(i*u)) v g₃ ∧
    4 * (rate * m - fee p) ≤ g₀ + g₁ + g₂ + g₃

variable {i u v : PadicAlgCl p.val} {m : ℝ}

/-! ## The marked shell -/

def truncation (p : Nat.Primes) (m : ℝ) :=
  m - 3 * e₂ p - 9/4 * e₃ p

def coef (b : Bool) := score q (hex.weightLog b) 1 (2/3)

def activeGain (p : Nat.Primes) (m : ℝ) (b : Bool) :=
  2 * hex.vf p.val b + truncation p m * coef b + e₂ p / 3

def inactiveGain (p : Nat.Primes) := -fee p + 2/3 * e₂ p

/-! ## The unmarked shell -/

end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_DegreeTwelveBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

open Real Shape

variable {T N Q : ℕ} {X Y : ℤ}

/-! ## Local packet at all primes -/

/-! ## Archimedean estimate -/

def upper (N Q : ℕ) := log 2 + log (sqrt N + sqrt Q) / 3

/-! ## Finite envelope -/

end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_LocalWitness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime]

/-- A spectral flag with only its matrix specified. -/
def bare (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1) : Flag where
  mat := M
  det := hM
  w := 0
  c := 0
  d := 0
  w_nonneg := le_rfl
  c_nonneg := le_rfl
  d_le := le_rfl

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Directions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime]

/-- Square of the content has good jet bounds even at a square long
flag at `p = 2`. -/
structure Content (M : PadicAlgCl p) (r δ : ℝ) : Prop where
  jet : JExact M r (2*r - δ - 1)
  sq : JExact (M^2) (2*r) (2*r - 1)

structure TargetRow (s : Shape) (w x : PadicAlgCl p) (b : Bool)
    (F : Flag) (M : PadicAlgCl p) : Prop where
  pow : x ^ s.n = ε b
  penalty : s.penalty F = s.weightLog b
  left : 1 - x = M * F.α 0
  right : w + s.vel w * x = M * F.α 1
  content : Content M (s.vf p b) (s.vd p)

def HasTarget (s : Shape) (w x : PadicAlgCl p) (b : Bool) : Prop :=
  ∃ F M, s.TargetRow w x b F M

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_FiberLocal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Shape

inductive Fiber
  | three | four | six
deriving DecidableEq

namespace Fiber

def s (F : Fiber) : Shape := if F = four then .square else .hex

def k (F : Fiber) : ℕ := if F = three then 1 else 2

def d (F : Fiber) : ℝ := (F.k : ℝ) * (F.s.n : ℝ)

def q : Fiber → ℝ
  | .three => 15/8
  | .four => 21/8
  | .six => 31/8

/-- Baseline loss. -/
def loss (F : Fiber) (p : ℕ) : ℝ :=
  F.s.vd p + if F = six ∧ p = 2 then 1 else 0

/-- Does the second root also see a short flag? -/
def same (F : Fiber) : Bool := decide (F = three)

def minM (F : Fiber) : ℝ := if F = four then 4 else 3

def cap : Fiber → ℝ
  | .three => 1
  | .four => 5/6
  | .six => 2/3

def unitGain (F : Fiber) (M : ℝ) (short : Bool) : ℝ :=
  score F.q (F.s.weightLog short) 1 ((M-1)/M)

/-- A numeric criterion for (valuation threshold M, gain slope j). -/
structure Valid (F : Fiber) (M j : ℝ) : Prop where
  lower : F.minM ≤ M
  capped : j ≤ F.cap * ((M-1)/M)
  tame : 2 * j ≤ F.unitGain M true + F.unitGain M F.same

/-- The second root is the negative when k=2; duplicated when k=1. -/
def mate {K : Type*} [Neg K] (F : Fiber) (a : K) : K :=
  if F = three then a else -a

section
variable {p : ℕ} [Fact p.Prime]

/-- X has valuation x ≥ 0. Its relative jet loss is at most 1,
and also at most tax + x / d. -/
structure Pays (F : Fiber) (X : PadicAlgCl p) (x tax : ℝ) : Prop where
  nonneg : 0 ≤ x
  one : JExact X x (x - 1)
  rebate : JExact X x (x - (tax + x / F.d))

variable {F : Fiber} {M j : ℝ} {X Y : PadicAlgCl p} {x g : ℝ}

/-- Local input data: gain g, before subtracting baseline loss. -/
inductive Input (F : Fiber) (M j : ℝ) (X Y : PadicAlgCl p) (g : ℝ) : Prop where
  | mk {t x y tax : ℝ}
      (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
      (ht : JExact (X - Y) t (t - 1)) (hm : t = 0 ∨ M ≤ t)
      (nonneg : 0 ≤ tax) (le : g ≤ j * t - tax)

end

/-- The valuation of k. -/
def u (F : Fiber) (p : ℕ) : ℝ :=
  if F = three then 0 else if p = 2 then 1 else 0

/-- Total wild depth loss in the worst branch. -/
def offset (F : Fiber) (p : ℕ) : ℝ :=
  F.u p + F.s.wild p + F.s.vd p

/-- Small table of wild inequalities.
Cost bounds for inactive primes; depth loss bounds and estimate compensating
for the cost of using a smaller test scale at active primes. -/
@[mk_iff]
structure Safe (F : Fiber) (p : ℕ) : Prop where
  u_nonneg : 0 ≤ F.u p
  base : F.s.vd p ≤ F.loss p
  cost : F.s.wild p + F.u p ≤ F.s.vd p + F.loss p
  vf : ∀ b, F.s.vf p b ≤ F.s.vd p
  off0 : 0 ≤ F.offset p
  off1 : F.offset p ≤ F.minM - 1
  compensate : F.cap * F.offset p ≤ F.loss p + F.s.vf p true + F.s.vf p F.same

end Fiber

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_FiberGlobal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber

open Real

variable {F : Fiber} {M j : ℝ}

def totalLoss : Fiber → ℝ
  | .three => log 3 / 2
  | .four => log 2
  | .six => log 3 / 2 + log 2

def expense (F : Fiber) (count : ℕ) : ℝ :=
  F.s.delta + max 0 (log (F.d * count) + budget F.q) + F.totalLoss

variable {ι : Type}

/-- The family of ratios avoids degeneracies and is Galois-stable. -/
structure Family (F : Fiber) (X Y : ι → Qbar) : Prop where
  x : ∀ i, X i ≠ 0
  y : ∀ i, Y i ≠ 0
  xy : ∀ i, X i ≠ Y i
  opp : F = three → ∀ i, X i ≠ -Y i
  map : ∀ (σ : Qbar →+* Qbar) i, ∃ j, σ (X i / Y i) = X j / Y j

variable {X Y : ι → Qbar}

def arch (F : Fiber) (x y : ℂ) : ℝ :=
  log (‖x‖ ^ (2 / F.d) + ‖y‖ ^ (2 / F.d))

end OAI.NumberTheory.Beal.Cyclic.Fiber
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_RationalBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

structure RationalBounds : Prop where
  c4_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 4 T → Full 4 U → Full 4 V →
    max T (max U V) < 2^74
  c6 {T U V : ℕ} :
    PrimitiveSum T U V → Full 3 T → Full 5 U → Full 6 V →
    0.40026 * log T ≤
      log ((U : ℝ) ^ ((1:ℝ)/3) + (V : ℝ) ^ ((1:ℝ)/3)) + 3.002 + log U / 30

  c3_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 7 T → Full 3 U → Full 3 V →
    max U V ≤ 2*T → max T (max U V) < 2^112

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_DegreeBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Real Filter
open scoped Topology BigOperators

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

/-- Extractable degree for Segre bonus. -/
def segreCount {K : ℕ} (k : Bool × Fin K → ℕ) : ℕ :=
  min ((∑ i, k (false,i)) - K) (∑ i, k (true,i))

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_SingularValues
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Real Matrix

variable {K n : Type} [Field K]

variable (v : AbsoluteValue K ℝ)

section log

def sp (x : Kˣ) : ℝ := log (v x)

@[simp] theorem sp_one : sp v 1 = 0 := by simp [sp]

end log

variable [DecidableEq n] [Fintype n]

def lcd (A : GL n K) : ℝ := sp v (GeneralLinearGroup.det A)

@[simp] theorem lcd_one : lcd v (1 : GL n K) = 0 := by simp [lcd]

/-- Left multiplication by this diagonal scales the rows. -/
def dia : (n → Kˣ) →* GL n K where
  toFun d := {
    val := diagonal (fun i => (d i : K))
    inv := diagonal (fun i => ((d i)⁻¹ : Kˣ))
    val_inv := by rw [diagonal_mul_diagonal]; simp
    inv_val := by rw [diagonal_mul_diagonal]; simp }
  map_one' := Units.ext diagonal_one
  map_mul' _ _ := Units.ext (diagonal_mul_diagonal _ _).symm

/-- Bound on all entries of a GL member. -/
def Size (A : GL n K) (b : ℝ) : Prop := ∀ i j, v (A i j) ≤ b

variable {v} {A B : GL n K} {a b : ℝ}

/-- Isometry for the standard sup norm. -/
def Iso (v : AbsoluteValue K ℝ) (A : GL n K) : Prop :=
  Size v A 1 ∧ Size v A⁻¹ 1

/-- Triangular support with strict rank increase on nonzero off-diagonal entries. -/
def Tri (ρ : n → ℕ) (M : Matrix n n K) : Prop :=
  ∀ i j, M i j ≠ 0 → i = j ∨ ρ i < ρ j

/-- Specified singular values: isometries on both sides of a diagonal. -/
def Sing (v : AbsoluteValue K ℝ) (A : GL n K) (d : n → Kˣ) : Prop :=
  ∃ P Q, Iso v P ∧ Iso v Q ∧ A = P * dia d * Q

/-- Specified triangular diagonal after isometry on the right only. -/
def TDiag (v : AbsoluteValue K ℝ) (A : GL n K) (e : n → Kˣ) : Prop :=
  ∃ Q ρ, Iso v Q ∧ Tri ρ (A*Q).val ∧ ∀ i, (A*Q) i i = (e i : K)

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Determinant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Real Matrix

section SAT

variable {J K : Type} [Fintype J] [Field K]
variable {D : J → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

/--
Basic laws required of the function of leg matrices.
`left` is a price upper bound for applying local maps.
`mid` is joint midpoint quasiconvexity for row scalings.
-/
structure MatrixPrice (v : AbsoluteValue K ℝ) (f : (∀ j, GL (D j) K) → ℝ) : Prop where
  left (A B : ∀ j, GL (D j) K) (b : J → ℝ) (hb : ∀ j, Size v (A j) (exp (b j))) :
    f (A*B) ≤ f B + ∑ j, b j
  mid (A : ∀ j, GL (D j) K) (r m : ∀ j, D j → Kˣ)
      (hm : ∀ j i, sp v (m j i) = sp v (r j i) / 2) :
    f (fun j => dia (m j) * A j) ≤
      max (f A) (f (fun j => dia (r j) * A j))

variable {v : AbsoluteValue K ℝ} {f : (∀ j, GL (D j) K) → ℝ}

/-- Quantitative span in dual form: a test on the given matrices controls
the test on every matrix unit. `loss` is a log-price additive loss. -/
def SpanTest {n Γ : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue K ℝ)
    (U : Γ → GL n K) (loss : ℝ) : Prop :=
  ∀ (x : n → n → K) (b : ℝ),
    (∀ g, v (∑ i, ∑ j, x i j * U g i j) ≤ exp b) →
    ∀ i j, v (x i j) ≤ exp (b + loss)

open Filter Topology

end SAT

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_MatrixApprox_Defs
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

variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]

/-- Kronecker product of a finite family of rectangular matrices. -/
def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

theorem piKronecker_apply (A : ∀ i, Matrix (μ i) (ν i) K)
    (x : ∀ i, μ i) (y : ∀ i, ν i) :
    piKronecker A x y = ∏ i, A i (x i) (y i) := rfl

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_MatrixApprox_PiKronecker
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite Kronecker products

Basic API for Kronecker products indexed by a finite type.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix Function

variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}

/-- Kronecker product of vectors. -/
def piKVec [CommMonoid R] (v : ∀ i, μ i → R) (x : ∀ i, μ i) : R :=
  ∏ i, v i (x i)

section
variable [CommMonoid R]

theorem piKVec_apply (v : ∀ i, μ i → R) (x : ∀ i, μ i) :
    piKVec v x = ∏ i, v i (x i) := rfl

end

section
variable [CommMonoidWithZero R]

@[simp] theorem piKVec_one : piKVec (fun _ => 1 : ∀ i, μ i → R) = 1 := by
  funext
  exact Finset.prod_const_one

@[simp] theorem piKronecker_one [∀ i, DecidableEq (μ i)] :
    piKronecker (fun i => (1 : Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]

end

section
variable [CommSemiring R]

variable [DecidableEq ι]

theorem piKVec_dotProduct [∀ i, Fintype (μ i)] (v w : ∀ i, μ i → R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, piKVec_apply]

theorem piKronecker_mul [∀ i, Fintype (ν i)] (A : ∀ i, Matrix (μ i) (ν i) R)
    (B : ∀ i, Matrix (ν i) (κ i) R) :
    piKronecker (fun i => A i * B i) = piKronecker A * piKronecker B := by
  ext x y
  exact (piKVec_dotProduct (fun i => A i (x i)) (fun i j => B i j (y i))).symm

end

/-! ## Tensor coordinates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_PolyAction_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.

This file has definitions and basics of the index `Mon`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ : Type*} {d : ℕ}

open MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- Coefficient matrix of a polynomial substitution on two lists of monomials. -/
def subMat {I J : Type*} (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    (f : τ → MvPolynomial σ R) : Matrix I J R :=
  .of fun i j => coeff (inp j) ((out i).prod fun k n => f k ^ n)

variable [Fintype σ]

/-- Affine map as a row family of polynomials. -/
def affine (M : Matrix τ σ R) (b : τ → R) (i : τ) : MvPolynomial σ R :=
  (∑ j, C (M i j) * X j) + C (b i)

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_PolyAction_Basic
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

section

variable [CommMonoid R] [CommMonoid S]

/-- Value of a monomial. -/
def monoEval (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun i n => x i ^ n)

@[simp] lemma monoEval_zero (x : σ → R) : monoEval 0 x = 1 := by
  simp [monoEval]

@[simp] lemma monoEval_single (i : σ) (n : ℕ) (x : σ → R) :
    monoEval (Finsupp.single i n) x = (x i) ^ n := by
  simp [monoEval]

lemma map_monoEval {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (m : σ →₀ ℕ) (x : σ → R) :
    f (monoEval m x) = monoEval m (fun i => f (x i)) := by
  simp [monoEval, map_finsuppProd]

end

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

lemma monoEval_X (m : σ →₀ ℕ) :
    monoEval m X = monomial m (1 : R) := by
  rw [monomial_eq, map_one, one_mul, monoEval]

lemma bind₁_monomial_eq (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) (c : R) :
    bind₁ f (monomial m c) = C c * monoEval m f :=
  bind₁_monomial f m c

lemma bind₁_monomial_one (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) :
    bind₁ f (monomial m 1) = monoEval m f := by
  rw [bind₁_monomial_eq, map_one, one_mul]

lemma sum_monomial_coeff_on [Fintype I] (idx : I → σ →₀ ℕ)
    (hi : Function.Injective idx) (p : MvPolynomial σ R)
    (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ∑ i, monomial (idx i) (coeff (idx i) p) = p := by
  classical
  ext m
  by_cases hm : m ∈ Set.range idx
  · obtain ⟨i, rfl⟩ := hm
    simp [coeff_sum, coeff_monomial, hi.eq_iff]
  · have hne (i : I) : idx i ≠ m := fun h => hm ⟨i, h⟩
    have hz : coeff m p = 0 := notMem_support_iff.mp fun h => hm (hp _ h)
    simp [coeff_sum, coeff_monomial, hne, hz]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

lemma subMat_apply (i : I) (j : J) :
    subMat out inp f i j = coeff (inp j) (monoEval (out i) f) :=
  rfl

lemma subMat_X [DecidableEq J] (hi : Function.Injective inp) :
    subMat inp inp X = (1 : Matrix J J R) := by
  classical
  ext i j
  simp [subMat_apply, monoEval_X, coeff_monomial, hi.eq_iff, Matrix.one_apply]

/-- Closure condition: the new monomials are supported on the given list of old ones.
For injective indexing, this is enough for the substitution matrix to compose
and act on evaluation vectors. -/
def ClosedOn : Prop :=
  ∀ i, ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp

variable {out inp f}

lemma coeff_bind₁_of_support [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (f : τ → MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (bind₁ f p) = ∑ i, coeff (out i) p * coeff m (monoEval (out i) f) := by
  conv_lhs => rw [← sum_monomial_coeff_on out hi p hp]
  simp_rw [map_sum, coeff_sum, bind₁_monomial_eq, coeff_C_mul]

variable [Fintype J]

lemma subMat_mul_apply_of_support (hi : Function.Injective inp) {i : I}
    (h : ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp)
    (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) (j : K) :
    (subMat out inp f * subMat inp inp' g) i j =
      subMat out inp' (fun k => bind₁ g (f k)) i j := by
  rw [subMat_apply, ← map_monoEval]
  exact (coeff_bind₁_of_support hi h g (inp' j)).symm

lemma subMat_mul_of_closed (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) :
    subMat out inp f * subMat inp inp' g = subMat out inp' (fun k => bind₁ g (f k)) := by
  ext i j
  exact subMat_mul_apply_of_support hi (h i) inp' g j

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma affine_eq :
    affine M b = M.map C *ᵥ X + C ∘ b :=
  rfl

lemma eval₂Hom_affine (φ : R →+* S) (x : σ → S) (i : τ) :
    eval₂Hom φ x (affine M b i) = (M.map φ *ᵥ x + φ ∘ b) i := by
  simp [affine, Matrix.mulVec, dotProduct]

lemma bind₁_affine (g : σ → MvPolynomial υ R) (i : τ) :
    bind₁ g (affine M b i) = (M.map C *ᵥ g) i + C (b i) :=
  eval₂Hom_affine M b C g i

lemma bind₁_affine_affine [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (i : τ) :
    bind₁ (affine N c) (affine M b i) =
      affine (M * N) (M *ᵥ c + b) i := by
  rw [bind₁_affine]
  simp [affine_eq, Matrix.mulVec_add, Matrix.map_mul, RingHom.map_mulVec,
    add_assoc]

@[simp] lemma affine_one [DecidableEq σ] :
    affine (1 : Matrix σ σ R) 0 = X := by
  funext i
  simp [affine, Matrix.one_apply]

@[simp] lemma coeff_zero_affine (i : τ) :
    coeff 0 (affine M b i) = b i := by
  classical
  simp [affine, coeff_sum, coeff_add, coeff_C_mul, coeff_X, coeff_C]

@[simp] lemma coeff_single_affine (i : τ) (j : σ) :
    coeff (Finsupp.single j 1) (affine M b i) = M i j := by
  classical
  have ne : 0 ≠ Finsupp.single j (1 : ℕ) := Ne.symm (by simp)
  simp [affine, coeff_sum, coeff_add, coeff_C_mul, coeff_X, coeff_C, ne,
    (Finsupp.single_left_injective (one_ne_zero (α := ℕ))).eq_iff]

lemma mem_support_affine (i : τ) (m : σ →₀ ℕ) :
    m ∈ (affine M b i).support ↔
      (∃ j, m = Finsupp.single j 1 ∧ M i j ≠ 0) ∨ (m = 0 ∧ b i ≠ 0) := by
  classical
  rw [mem_support_iff]
  change coeff m (affine M b i) ≠ 0 ↔ _
  constructor
  · intro h
    by_cases hz : 0 = m
    · subst m
      rw [coeff_zero_affine] at h
      exact .inr ⟨rfl, h⟩
    by_cases hs : ∃ j, Finsupp.single j 1 = m
    · obtain ⟨j, rfl⟩ := hs
      rw [coeff_single_affine] at h
      exact .inl ⟨j, rfl, h⟩
    push Not at hs
    simp [affine, coeff_sum, coeff_add, coeff_C_mul, coeff_X, coeff_C, hz, hs] at h
  · rintro (⟨j, rfl, hj⟩ | ⟨rfl, hb⟩)
    · rwa [coeff_single_affine]
    · rwa [coeff_zero_affine]

end affine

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

section
-- module Solutions.OAIQ852BL.Beal_Degree_Gain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree
open Real

variable {X I J : Type}
  {n : ℕ}

def net [Fintype I] (s : I → J → ℝ) (g : J → (I → ℕ) → ℝ) (j : J) (k : I → ℕ) : ℝ :=
  (∑ i, (k i:ℝ) * s i j) - g j k

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Span
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Matrix Real

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {I : Type} {n : ℕ} {S : Subring K}

/-- Tuples of isometries with entries in the stage ring.
We don't require the inverse entries to be in the ring. -/
def Mixes (v : AbsoluteValue K ℝ) (S : Subring K) (G : I → GL (Fin n) K) : Prop :=
  ∀ i, Iso v (G i) ∧ ∀ a b, G i a b ∈ S

abbrev Mixers (v : AbsoluteValue K ℝ) (S : Subring K) (I : Type) (n : ℕ) :=
  {G : I → GL (Fin n) K // Mixes v S G}

/-! ## Matrices for hub transitions -/

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_ExposedDeterminant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Filter Topology Real

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {Ω I J : Type} [Fintype I] [Fintype J]

namespace Trial

abbrev rear : Ultrafilter ℝ := Ultrafilter.of atTop

variable [DecidableEq J]

structure Report (I J : Type) where
  n : ℕ
  [nz : NeZero n]
  D : J → I → ℕ

attribute [instance] Report.nz

instance instNonemptyReport : Nonempty (Report I J) := ⟨⟨1,0⟩⟩

variable {T}

def Report.frac (r : Report I J) (b : ℝ) (j : J) (i : I) : ℝ :=
  (r.D j i : ℝ)/r.n/b

end Trial
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Segre
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree.Segre

open Finset Real
open scoped BigOperators

variable {K : ℕ}

abbrev Inputs (K : ℕ) := Bool × Fin K

def sign (i : Inputs K) : ℝ := if i.1 then -1 else 1

def bound (e : ℝ) (x : ℝ × (Inputs K → ℝ)) : ℝ :=
  e/2 * ((∑ i, x.2 i) -
    √((∑ i, sign i * x.2 i)^2 + ∑ i, x.2 i * (x.2 i + x.1)) - 2*K*x.1)

end OAI.NumberTheory.Beal.Degree.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Form
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards

local notation:73 n:74 " ⬝ " x:73 => (n : ℕ) • x

/--
A degree-twelve binary form in a slightly modified polar basis.
Slot i corresponds to the monomial

  (choose(12,i) / w(i)) * u^(12-i) * v^i,

where w(i)=1 except that w(6)=7. This convention gives convenient
integrality properties in our application.
-/
structure Form (R : Type) where
  (a0 : R) (a1 : R) (a2 : R) (a3 : R) (a4 : R) (a5 : R) (a6 : R)
  (a7 : R) (a8 : R) (a9 : R) (a10 : R) (a11 : R) (a12 : R)

inductive Slot where
  | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8 | i9 | i10 | i11 | i12

def Slot.deg : Slot → ℕ
  | .i0 => 0
  | .i1 => 1
  | .i2 => 2
  | .i3 => 3
  | .i4 => 4
  | .i5 => 5
  | .i6 => 6
  | .i7 => 7
  | .i8 => 8
  | .i9 => 9
  | .i10 => 10
  | .i11 => 11
  | .i12 => 12

variable {R S : Type}

namespace Form

def get (v : Form R) : Slot → R
  | .i0 => v.a0
  | .i1 => v.a1
  | .i2 => v.a2
  | .i3 => v.a3
  | .i4 => v.a4
  | .i5 => v.a5
  | .i6 => v.a6
  | .i7 => v.a7
  | .i8 => v.a8
  | .i9 => v.a9
  | .i10 => v.a10
  | .i11 => v.a11
  | .i12 => v.a12

def ofFn (f : Slot → R) : Form R :=
  ⟨f .i0, f .i1, f .i2, f .i3, f .i4, f .i5, f .i6, f .i7, f .i8, f .i9, f .i10, f .i11, f .i12⟩

def map (f : R → S) (v : Form R) : Form S :=
  ⟨f v.a0, f v.a1, f v.a2, f v.a3, f v.a4, f v.a5, f v.a6, f v.a7, f v.a8, f v.a9, f v.a10,
   f v.a11, f v.a12⟩

/-- Swap the two slots of the ambient frame. -/
def swap (v : Form R) : Form R :=
  ⟨v.a12, v.a11, v.a10, v.a9, v.a8, v.a7, v.a6, v.a5, v.a4, v.a3, v.a2, v.a1, v.a0⟩

/-- Scaling the second vector of the frame. -/
def scale [Mul R] [Pow R ℕ] (v : Form R) (a : R) : Form R :=
  ⟨a^0 * v.a0, a^1 * v.a1, a^2 * v.a2, a^3 * v.a3, a^4 * v.a4, a^5 * v.a5, a^6 * v.a6, a^7 * v.a7,
   a^8 * v.a8, a^9 * v.a9, a^10 * v.a10, a^11 * v.a11, a^12 * v.a12⟩

/-- Add a times the first vector of the frame to the second:
slot i is the sum over j ≤ i with coefficient

  (choose(i,j) * w(i) / w(j)) * a^(i-j).
-/
def shear [Add R] [Mul R] [SMul ℕ R] (v : Form R) (a : R) : Form R :=
  ⟨v.a0,
   v.a1 + a * v.a0,
   v.a2 + a * (2 ⬝ v.a1 + a * v.a0),
   v.a3 + a * (3 ⬝ v.a2 + a * (3 ⬝ v.a1 + a * v.a0)),
   v.a4 + a * (4 ⬝ v.a3 + a * (6 ⬝ v.a2 + a * (4 ⬝ v.a1 + a * v.a0))),
   v.a5 + a * (5 ⬝ v.a4 + a * (10 ⬝ v.a3 + a * (10 ⬝ v.a2 + a * (5 ⬝ v.a1 + a * v.a0)))),
   v.a6 + a * (42 ⬝ v.a5 + a * (105 ⬝ v.a4 + a * (140 ⬝ v.a3 + a * (105 ⬝ v.a2 + a * (42 ⬝ v.a1 +
     a * (7 ⬝ v.a0)))))),
   v.a7 + a * (v.a6 + a * (21 ⬝ v.a5 + a * (35 ⬝ v.a4 + a * (35 ⬝ v.a3 + a * (21 ⬝ v.a2 + a * (7 ⬝
     v.a1 + a * v.a0)))))),
   v.a8 + a * (8 ⬝ v.a7 + a * (4 ⬝ v.a6 + a * (56 ⬝ v.a5 + a * (70 ⬝ v.a4 + a * (56 ⬝ v.a3 + a *
     (28 ⬝ v.a2 + a * (8 ⬝ v.a1 + a * v.a0))))))),
   v.a9 + a * (9 ⬝ v.a8 + a * (36 ⬝ v.a7 + a * (12 ⬝ v.a6 + a * (126 ⬝ v.a5 + a * (126 ⬝ v.a4 + a
     * (84 ⬝ v.a3 + a * (36 ⬝ v.a2 + a * (9 ⬝ v.a1 + a * v.a0)))))))),
   v.a10 + a * (10 ⬝ v.a9 + a * (45 ⬝ v.a8 + a * (120 ⬝ v.a7 + a * (30 ⬝ v.a6 + a * (252 ⬝ v.a5 +
     a * (210 ⬝ v.a4 + a * (120 ⬝ v.a3 + a * (45 ⬝ v.a2 + a * (10 ⬝ v.a1 + a * v.a0))))))))),
   v.a11 + a * (11 ⬝ v.a10 + a * (55 ⬝ v.a9 + a * (165 ⬝ v.a8 + a * (330 ⬝ v.a7 + a * (66 ⬝ v.a6 +
     a * (462 ⬝ v.a5 + a * (330 ⬝ v.a4 + a * (165 ⬝ v.a3 + a * (55 ⬝ v.a2 + a * (11 ⬝ v.a1 + a *
     v.a0)))))))))),
   v.a12 + a * (12 ⬝ v.a11 + a * (66 ⬝ v.a10 + a * (220 ⬝ v.a9 + a * (495 ⬝ v.a8 + a * (792 ⬝ v.a7
     + a * (132 ⬝ v.a6 + a * (792 ⬝ v.a5 + a * (495 ⬝ v.a4 + a * (220 ⬝ v.a3 + a * (66 ⬝ v.a2 + a
     * (12 ⬝ v.a1 + a * v.a0)))))))))))⟩

def hor10 [Add R] [Mul R] [Pow R ℕ] [SMul ℕ R] (m : R) (n : ℕ)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : R) : R :=
  m^10 * c0 + n ⬝ (m^9 * c1 + n ⬝ (m^8 * c2 + n ⬝ (m^7 * c3 + n ⬝ (m^6 * c4 + n ⬝ (m^5 * c5 + n ⬝
    (m^4 * c6 + n ⬝ (m^3 * c7 + n ⬝ (m^2 * c8 + n ⬝ (m^1 * c9 + n ⬝ c10)))))))))

/--
Evaluate the binary form and its Hessian (in normalized polar conventions).
Compute by contracting the symmetric 12-tensor with 10 copies of (m,n):
the Hessian is the determinant of the resulting 2-by-2 matrix.
-/
def eval [Add R] [Sub R] [Mul R] [Pow R ℕ] [SMul ℕ R]
    (v : Form R) (m : R) (n : ℕ) : R × R :=
  let a := hor10 m n v.a0 (10 ⬝ v.a1) (45 ⬝ v.a2) (120 ⬝ v.a3) (210 ⬝ v.a4) (252 ⬝ v.a5) (30 ⬝
    v.a6) (120 ⬝ v.a7) (45 ⬝ v.a8) (10 ⬝ v.a9) v.a10
  let b := hor10 m n v.a1 (10 ⬝ v.a2) (45 ⬝ v.a3) (120 ⬝ v.a4) (210 ⬝ v.a5) (36 ⬝ v.a6) (210 ⬝
    v.a7) (120 ⬝ v.a8) (45 ⬝ v.a9) (10 ⬝ v.a10) v.a11
  let c := hor10 m n v.a2 (10 ⬝ v.a3) (45 ⬝ v.a4) (120 ⬝ v.a5) (30 ⬝ v.a6) (252 ⬝ v.a7) (210 ⬝
    v.a8) (120 ⬝ v.a9) (45 ⬝ v.a10) (10 ⬝ v.a11) v.a12
  (m^2 * a + n ⬝ (2 ⬝ (m * b)) + n ⬝ (n ⬝ c), a * c - b^2)

end Form

variable [Zero R] [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ] [SMul ℕ R]

/- Universal charts: the form in the frame (P, rotated normalized gradient at P)
where we take the gradient of either the form Z or its normalized Hessian Y.
These are formulas in the invariants (x,y,z) at P. -/

def chartZ (x y z : R) : Form R :=
  ⟨z,
   0,
   y * z,
   2 ⬝ (x * z),
   -(3 ⬝ (y^2 * z)),
   -(4 ⬝ (x * y * z)),
   35 ⬝ (y^3 * z) + 80 ⬝ z^6,
   6 ⬝ (x * y^2 * z),
   -(7 ⬝ (y^4 * z)) + 128 ⬝ (y * z^6),
   -(8 ⬝ (x * y^3 * z)) + 640 ⬝ (x * z^6),
   9 ⬝ (y^5 * z) - 2016 ⬝ (y^2 * z^6),
   10 ⬝ (x * y^4 * z) - 5120 ⬝ (x * y * z^6),
   -(11 ⬝ (y^6 * z)) + 11264 ⬝ (y^3 * z^6) + 102400 ⬝ z^11⟩

def chartY (x y z : R) : Form R :=
  ⟨z,
   -x,
   -(z^4),
   x * z^3,
   4 ⬝ (y^3 * z^2) + z^7,
   -(12 ⬝ (x * y^3 * z)) - x * z^6,
   -(144 ⬝ y^6) - 196 ⬝ (y^3 * z^5) - 7 ⬝ z^10,
   52 ⬝ (x * y^3 * z^4) + x * z^9,
   -(48 ⬝ (y^6 * z^3)) + 88 ⬝ (y^3 * z^8) + z^13,
   432 ⬝ (x * y^6 * z^2) - 136 ⬝ (x * y^3 * z^7) - x * z^12,
   3456 ⬝ (y^9 * z) + 1232 ⬝ (y^6 * z^6) - 200 ⬝ (y^3 * z^11) - z^16,
   -(20736 ⬝ (x * y^9)) - 3312 ⬝ (x * y^6 * z^5) + 280 ⬝ (x * y^3 * z^10) + x * z^15,
   -(98496 ⬝ (y^9 * z^4)) - 6992 ⬝ (y^6 * z^9) + 380 ⬝ (y^3 * z^14) + z^19⟩

variable [Zero S] [Add S] [Sub S] [Neg S] [Mul S] [Pow S ℕ] [SMul ℕ S]

/-- Preservation of polynomial operations. -/
structure Preserves (f : R → S) : Prop where
  zero : f 0 = 0
  add (x y : R) : f (x+y) = f x + f y
  neg (x : R) : f (-x) = -f x
  sub (x y : R) : f (x-y) = f x - f y
  mul (x y : R) : f (x*y) = f x * f y
  pow (x : R) (k : ℕ) : f (x^k) = f x ^ k
  smul (k : ℕ) (x : R) : f (k ⬝ x) = k ⬝ f x

end OAI.NumberTheory.Beal.Edwards
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Klein
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Icosahedral identities

See Form for context/credits. We use the classical icosahedral binary forms
(Klein), here scaled to allow easy calculations over the reals. We include
explicit polar and transformation formulas.
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards
noncomputable section

@[ext] structure Point where
  u : ℝ
  v : ℝ

def add (P Q : Point) : Point := ⟨P.u + Q.u, P.v + Q.v⟩
def dil (a : ℝ) (P : Point) : Point := ⟨a * P.u, a * P.v⟩
def det (P Q : Point) : ℝ := P.u * Q.v - P.v * Q.u

def Z (P : Point) : ℝ :=
  let u := P.u; let v := P.v;
  -1728 * (u^11 * v + 11*u^6*v^6 - u*v^11)

def Y (P : Point) : ℝ :=
  let u := P.u; let v := P.v;
  -20736 * (u^20 - 228*u^15*v^5 + 494*u^10*v^10 + 228*u^5*v^15 + v^20)

def X (P : Point) : ℝ :=
  let u := P.u; let v := P.v;
  2985984 * (-u^30 - 522*u^25*v^5 + 10005*u^20*v^10 + 10005*u^10*v^20 +
    522*u^5*v^25 - v^30)

/-- (-Z_v, Z_u) / 12 -/
def WZ (P : Point) : Point :=
  let u := P.u; let v := P.v;
  ⟨144 * (u^11 + 66*u^6*v^5 - 11*u*v^10),
   -144 * (11*u^10*v + 66*u^5*v^6 - v^11)⟩

/-- (-Y_v, Y_u) / 20 -/
def WY (P : Point) : Point :=
  let u := P.u; let v := P.v;
  ⟨20736*v^4 * (-57*u^15 + 247*u^10*v^5 + 171*u^5*v^10 + v^15),
   20736*u^4 * (-u^15 + 171*u^10*v^5 - 247*u^5*v^10 - 57*v^15)⟩

/-! ## Polar coefficients of the degree-twelve Klein form

In `Z (u P + v Q)` the coefficient of `u^(12-i) v^i` is the polar
coefficient times `choose(12,i)`, divided by seven when `i = 6`.
This is the basis of `Form`. Swapping `P` and `Q` gives the opposite slot.
-/

/-- Slot 1 of the degree-twelve form `Z` in the polar basis of `Form`. -/
def polarCoeff1 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (11 * a * u^10 * v + 66 * a * u^5 * v^6 - a * v^11 + b * u^11 + 66 * b * u^6 * v^5 - 11 *
    b * u * v^10)

/-- Slot 2 of the degree-twelve form `Z` in the polar basis of `Form`. -/
def polarCoeff2 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (10 * a^2 * u^9 * v + 30 * a^2 * u^4 * v^6 + 2 * a * b * u^10 + 72 * a * b * u^5 * v^5 -
    2 * a * b * v^10 + 30 * b^2 * u^6 * v^4 - 10 * b^2 * u * v^9)

/-- Slot 3 of the degree-twelve form `Z` in the polar basis of `Form`. -/
def polarCoeff3 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (9 * a^3 * u^8 * v + 12 * a^3 * u^3 * v^6 + 3 * a^2 * b * u^9 + 54 * a^2 * b * u^4 * v^5
    + 54 * a * b^2 * u^5 * v^4 - 3 * a * b^2 * v^9 + 12 * b^3 * u^6 * v^3 - 9 * b^3 * u * v^8)

/-- Slot 4 of the degree-twelve form `Z` in the polar basis of `Form`. -/
def polarCoeff4 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (8 * a^4 * u^7 * v + 4 * a^4 * u^2 * v^6 + 4 * a^3 * b * u^8 + 32 * a^3 * b * u^3 * v^5 +
    60 * a^2 * b^2 * u^4 * v^4 + 32 * a * b^3 * u^5 * v^3 - 4 * a * b^3 * v^8 + 4 * b^4 * u^6 *
    v^2 - 8 * b^4 * u * v^7)

/-- Slot 5 of the degree-twelve form `Z` in the polar basis of `Form`. -/
def polarCoeff5 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (7 * a^5 * u^6 * v + a^5 * u * v^6 + 5 * a^4 * b * u^7 + 15 * a^4 * b * u^2 * v^5 + 50 *
    a^3 * b^2 * u^3 * v^4 + 50 * a^2 * b^3 * u^4 * v^3 + 15 * a * b^4 * u^5 * v^2 - 5 * a * b^4 *
    v^7 + b^5 * u^6 * v - 7 * b^5 * u * v^6)

/-- Slot 6 of the degree-twelve form `Z` in the polar basis of `Form`. -/
def polarCoeff6 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (42 * a^6 * u^5 * v + a^6 * v^6 + 42 * a^5 * b * u^6 + 36 * a^5 * b * u * v^5 + 225 * a^4
    * b^2 * u^2 * v^4 + 400 * a^3 * b^3 * u^3 * v^3 + 225 * a^2 * b^4 * u^4 * v^2 + 36 * a * b^5 *
    u^5 * v - 42 * a * b^5 * v^6 + b^6 * u^6 - 42 * b^6 * u * v^5)

def polar (P Q : Point) : Form ℝ :=
  ⟨Z P, polarCoeff1 P Q, polarCoeff2 P Q, polarCoeff3 P Q, polarCoeff4 P Q, polarCoeff5 P Q,
   polarCoeff6 P Q,
   polarCoeff5 Q P, polarCoeff4 Q P, polarCoeff3 Q P, polarCoeff2 Q P, polarCoeff1 Q P, Z Q⟩

variable (P Q : Point)


@[reducible] noncomputable def ec21138_6589_1_0 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff5 Q P

@[reducible] noncomputable def ec21138_6589_1_1 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff1 P Q

@[reducible] noncomputable def ec21138_6589_1_7 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff4 P Q

@[reducible] noncomputable def ec21138_6589_1_9 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff3 P Q

@[reducible] noncomputable def ec21138_6589_1_10 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff6 P Q

@[reducible] noncomputable def ec21138_6589_1_11 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff1 Q P

@[reducible] noncomputable def ec21138_6589_1_12 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff2 P Q

@[reducible] noncomputable def ec21138_6589_1_13 :
    NonAssocSemiring.{0} Real :=
  @Semiring.toNonAssocSemiring.{0} Real Real.semiring

@[reducible] noncomputable def ec21138_6589_1_14 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff3 Q P

@[reducible] noncomputable def ec21138_6589_1_15 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff2 Q P

@[reducible] noncomputable def ec21138_6589_1_16 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff4 Q P

@[reducible] noncomputable def ec21138_6589_1_17 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff5 P Q

@[reducible] noncomputable def ec21138_6589_1_18 :
    OAI.NumberTheory.Beal.Edwards.Point → List.{0} Real → List.{0} Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ @List.cons.{0} Real (OAI.NumberTheory.Beal.Edwards.Point.u P)

@[reducible] noncomputable def ec21138_6589_1_20 :
    OAI.NumberTheory.Beal.Edwards.Point → List.{0} Real → List.{0} Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ @List.cons.{0} Real (OAI.NumberTheory.Beal.Edwards.Point.v P)

@[reducible] noncomputable def ec21138_6589_1_21 :
    OAI.NumberTheory.Beal.Edwards.Point → List.{0} Real → List.{0} Real :=
  fun (Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ @List.cons.{0} Real (OAI.NumberTheory.Beal.Edwards.Point.u Q)

@[reducible] noncomputable def ec21138_6589_1_23 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec21138_6589_1_26 :
    OAI.NumberTheory.Beal.Edwards.Point → List.{0} Real → List.{0} Real :=
  fun (Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ @List.cons.{0} Real (OAI.NumberTheory.Beal.Edwards.Point.v Q)

@[reducible] noncomputable def ec21138_6589_1_28 :
    SMul.{0, 0} Nat Real :=
  @NSMul.toSMul.{0} Real (@AddMonoid.toNSMul.{0} Real Real.instAddMonoid)

@[reducible] noncomputable def ec21138_6589_1_29 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 210) (instOfNatNat (nat_lit 210))

@[reducible] noncomputable def ec21138_6589_1_30 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 56) (instOfNatNat (nat_lit 56))

@[reducible] noncomputable def ec21138_6589_1_31 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 70) (instOfNatNat (nat_lit 70))

@[reducible] noncomputable def ec21138_6589_1_33 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec21138_6589_1_38 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 140) (instOfNatNat (nat_lit 140))

@[reducible] noncomputable def ec21138_6589_1_44 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 35) (instOfNatNat (nat_lit 35))

@[reducible] noncomputable def ec21138_6589_1_47 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 28) (instOfNatNat (nat_lit 28))

@[reducible] noncomputable def ec21138_6589_1_49 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec21138_6589_1_51 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec21138_6589_1_52 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 252) (instOfNatNat (nat_lit 252))

@[reducible] noncomputable def ec21138_6589_1_54 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec21138_6589_1_55 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 34) (instOfNatNat (nat_lit 34))

@[reducible] noncomputable def ec21138_6589_1_57 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 21) (instOfNatNat (nat_lit 21))

@[reducible] noncomputable def ec21138_6589_1_58 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 105) (instOfNatNat (nat_lit 105))

@[reducible] noncomputable def ec21138_6589_1_61 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 126) (instOfNatNat (nat_lit 126))

@[reducible] noncomputable def ec21138_6589_1_62 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 54) (instOfNatNat (nat_lit 54))

@[reducible] noncomputable def ec21138_6589_1_63 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Point :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ OAI.NumberTheory.Beal.Edwards.add Q (OAI.NumberTheory.Beal.Edwards.dil a P)

@[reducible] noncomputable def ec21138_6589_1_65 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 55) (instOfNatNat (nat_lit 55))

@[reducible] noncomputable def ec21138_6589_1_66 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 495) (instOfNatNat (nat_lit 495))

@[reducible] noncomputable def ec21138_6589_1_70 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec21138_6589_1_73 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 132) (instOfNatNat (nat_lit 132))

@[reducible] noncomputable def ec21138_6589_1_75 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 120) (instOfNatNat (nat_lit 120))

@[reducible] noncomputable def ec21138_6589_1_76 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 11) (instOfNatNat (nat_lit 11))

@[reducible] noncomputable def ec21138_6589_1_77 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec21138_6589_1_80 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 84) (instOfNatNat (nat_lit 84))

@[reducible] noncomputable def ec21138_6589_1_81 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 45) (instOfNatNat (nat_lit 45))

@[reducible] noncomputable def ec21138_6589_1_85 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 42) (instOfNatNat (nat_lit 42))

@[reducible] noncomputable def ec21138_6589_1_86 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))

@[reducible] noncomputable def ec21138_6589_1_91 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 330) (instOfNatNat (nat_lit 330))

@[reducible] noncomputable def ec21138_6589_1_92 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 462) (instOfNatNat (nat_lit 462))

@[reducible] noncomputable def ec21138_6589_1_93 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec21138_6589_1_95 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12))

@[reducible] noncomputable def ec21138_6589_1_96 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 220) (instOfNatNat (nat_lit 220))

@[reducible] noncomputable def ec21138_6589_1_97 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))

@[reducible] noncomputable def ec21138_6589_1_98 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec21138_6589_1_100 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 30) (instOfNatNat (nat_lit 30))

@[reducible] noncomputable def ec21138_6589_1_101 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 792) (instOfNatNat (nat_lit 792))

@[reducible] noncomputable def ec21138_6589_1_103 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 165) (instOfNatNat (nat_lit 165))

@[reducible] noncomputable def ec21138_6589_1_104 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 36) (instOfNatNat (nat_lit 36))

@[reducible] noncomputable def ec21138_6589_1_105 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 66) (instOfNatNat (nat_lit 66))

theorem ec21138_6589_1_107 :
    @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec21138_6589_1_54 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instNeZeroSucc ec21138_6589_1_54

@[reducible] noncomputable def ec21138_6589_1_108 :
    OAI.NumberTheory.Beal.Edwards.Point → List.{0} Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_20 P (@List.nil.{0} Real)

@[reducible] noncomputable def ec21138_6589_1_110 :
    Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec21138_6589_1_113 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Form Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ OAI.NumberTheory.Beal.Edwards.polar P (ec21138_6589_1_63 P Q a)

@[reducible] noncomputable def ec21138_6589_1_116 :
    (x : Nat) → OfNat.{0} (Fin ec21138_6589_1_49) x → Fin ec21138_6589_1_49 :=
  @OfNat.ofNat.{0} (Fin ec21138_6589_1_49)

@[reducible] noncomputable def ec21138_6589_1_118 :
    Real → Real → Real :=
  fun (a : Real) ↦ ec21138_6589_1_23 (@instHMul.{0} Real Real.instMul) a

@[reducible] noncomputable def ec21138_6589_1_119 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ @OAI.NumberTheory.Beal.Edwards.Form.get Real (ec21138_6589_1_113 P Q a)

@[reducible] noncomputable def ec21138_6589_1_121 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real ec21138_6589_1_13))

@[reducible] noncomputable def ec21138_6589_1_123 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (OAI.NumberTheory.Beal.Edwards.Z Q)

@[reducible] noncomputable def ec21138_6589_1_128 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6589_1_129 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_10 P Q)

@[reducible] noncomputable def ec21138_6589_1_130 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_133 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_16 P Q)

@[reducible] noncomputable def ec21138_6589_1_135 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_141 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_144 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_11 P Q)

@[reducible] noncomputable def ec21138_6589_1_154 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_155 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_0 P Q)

@[reducible] noncomputable def ec21138_6589_1_156 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_14 P Q)

@[reducible] noncomputable def ec21138_6589_1_159 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_15 P Q)

@[reducible] noncomputable def ec21138_6589_1_161 :
    Nat → Real → Real :=
  @HSMul.hSMul.{0, 0, 0} Nat Real Real (@instHSMul.{0, 0} Nat Real ec21138_6589_1_28)

@[reducible] noncomputable def ec21138_6589_1_162 :
    {i : Nat} → OfNat.{0} (Fin ec21138_6589_1_49) i :=
  @Fin.instOfNat ec21138_6589_1_49 ec21138_6589_1_107

@[reducible] noncomputable def ec21138_6589_1_163 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Form Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ @OAI.NumberTheory.Beal.Edwards.Form.shear Real Real.instAdd Real.instMul ec21138_6589_1_28 (OAI.NumberTheory.Beal.Edwards.polar P Q) a

@[reducible] noncomputable def ec21138_6589_1_164 :
    Real → Real → Real :=
  ec21138_6589_1_23 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} Real ec21138_6589_1_13))))

@[reducible] noncomputable def ec21138_6589_1_165 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ @OAI.NumberTheory.Beal.Edwards.Form.get Real (ec21138_6589_1_163 P Q a)

@[reducible] noncomputable def ec21138_6589_1_167 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_97

@[reducible] noncomputable def ec21138_6589_1_168 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_54

@[reducible] noncomputable def ec21138_6589_1_169 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_101

@[reducible] noncomputable def ec21138_6589_1_170 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_51

@[reducible] noncomputable def ec21138_6589_1_171 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_30

@[reducible] noncomputable def ec21138_6589_1_172 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_104

@[reducible] noncomputable def ec21138_6589_1_173 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_95

@[reducible] noncomputable def ec21138_6589_1_174 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_65

@[reducible] noncomputable def ec21138_6589_1_175 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_70

@[reducible] noncomputable def ec21138_6589_1_176 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_66

@[reducible] noncomputable def ec21138_6589_1_177 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_76

@[reducible] noncomputable def ec21138_6589_1_178 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_85

@[reducible] noncomputable def ec21138_6589_1_179 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_103

@[reducible] noncomputable def ec21138_6589_1_180 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_58

@[reducible] noncomputable def ec21138_6589_1_181 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_105

@[reducible] noncomputable def ec21138_6589_1_182 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_49

@[reducible] noncomputable def ec21138_6589_1_183 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_91

@[reducible] noncomputable def ec21138_6589_1_184 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_93

@[reducible] noncomputable def ec21138_6589_1_185 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_57

@[reducible] noncomputable def ec21138_6589_1_186 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_75

@[reducible] noncomputable def ec21138_6589_1_187 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_96

@[reducible] noncomputable def ec21138_6589_1_188 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_61

@[reducible] noncomputable def ec21138_6589_1_189 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_86

@[reducible] noncomputable def ec21138_6589_1_190 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_44

@[reducible] noncomputable def ec21138_6589_1_191 :
    Real → Real :=
  ec21138_6589_1_161 ec21138_6589_1_81

@[reducible] noncomputable def ec21138_6589_1_192 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_189 (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6589_1_193 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_168 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_194 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_174 (ec21138_6589_1_14 P Q)

@[reducible] noncomputable def ec21138_6589_1_195 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_161 ec21138_6589_1_31 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_196 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_185 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_197 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_181 (ec21138_6589_1_10 P Q)

@[reducible] noncomputable def ec21138_6589_1_198 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_171 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_199 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_175 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_200 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_174 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_201 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_190 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_202 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_167 (ec21138_6589_1_16 P Q)

@[reducible] noncomputable def ec21138_6589_1_203 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_186 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_204 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_175 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_205 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_172 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_206 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_188 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_207 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_161 ec21138_6589_1_100 (ec21138_6589_1_10 P Q)

@[reducible] noncomputable def ec21138_6589_1_208 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_181 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_209 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_161 ec21138_6589_1_47 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_210 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_172 (ec21138_6589_1_0 P Q)

@[reducible] noncomputable def ec21138_6589_1_211 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_175 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_212 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_180 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_213 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_178 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_214 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_173 (ec21138_6589_1_10 P Q)

@[reducible] noncomputable def ec21138_6589_1_215 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_168 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_216 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_178 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_217 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_173 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_218 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_161 ec21138_6589_1_77 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_219 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_189 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_220 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_187 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_221 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_177 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_222 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_184 (ec21138_6589_1_0 P Q)

@[reducible] noncomputable def ec21138_6589_1_223 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_184 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_224 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_167 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_225 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_161 ec21138_6589_1_80 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_226 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_186 (ec21138_6589_1_0 P Q)

@[reducible] noncomputable def ec21138_6589_1_227 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_173 (ec21138_6589_1_11 P Q)

@[reducible] noncomputable def ec21138_6589_1_228 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_169 (ec21138_6589_1_0 P Q)

@[reducible] noncomputable def ec21138_6589_1_229 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_161 ec21138_6589_1_33 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_230 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_176 (ec21138_6589_1_16 P Q)

@[reducible] noncomputable def ec21138_6589_1_231 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_175 (ec21138_6589_1_14 P Q)

@[reducible] noncomputable def ec21138_6589_1_232 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_170 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_233 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_176 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_234 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_168 (ec21138_6589_1_10 P Q)

@[reducible] noncomputable def ec21138_6589_1_235 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_191 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_236 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_180 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_237 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_161 ec21138_6589_1_29 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_238 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_183 (ec21138_6589_1_0 P Q)

@[reducible] noncomputable def ec21138_6589_1_239 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_161 ec21138_6589_1_38 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_240 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_171 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_241 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_190 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_242 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_170 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_243 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_169 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_244 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_182 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_245 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_179 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_246 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_183 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_247 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_177 (ec21138_6589_1_15 P Q)

@[reducible] noncomputable def ec21138_6589_1_248 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_187 (ec21138_6589_1_14 P Q)

@[reducible] noncomputable def ec21138_6589_1_249 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_179 (ec21138_6589_1_16 P Q)

@[reducible] noncomputable def ec21138_6589_1_250 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_188 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_251 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_181 (ec21138_6589_1_15 P Q)

@[reducible] noncomputable def ec21138_6589_1_252 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_191 (ec21138_6589_1_16 P Q)

@[reducible] noncomputable def ec21138_6589_1_253 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_161 ec21138_6589_1_92 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_254 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_185 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_255 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_182 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_256 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_161 ec21138_6589_1_52 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_257 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_161 ec21138_6589_1_73 (ec21138_6589_1_10 P Q)

@[reducible] noncomputable def ec21138_6589_1_325 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_245 P Q)

@[reducible] noncomputable def ec21138_6589_1_326 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_224 P Q)

@[reducible] noncomputable def ec21138_6589_1_327 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_248 P Q)

@[reducible] noncomputable def ec21138_6589_1_328 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_198 P Q)

@[reducible] noncomputable def ec21138_6589_1_329 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_251 P Q)

@[reducible] noncomputable def ec21138_6589_1_330 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_239 P Q)

@[reducible] noncomputable def ec21138_6589_1_331 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_202 P Q)

@[reducible] noncomputable def ec21138_6589_1_332 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_253 P Q)

@[reducible] noncomputable def ec21138_6589_1_333 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_218 P Q)

@[reducible] noncomputable def ec21138_6589_1_334 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_247 P Q)

@[reducible] noncomputable def ec21138_6589_1_335 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_215 P Q)

@[reducible] noncomputable def ec21138_6589_1_336 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_228 P Q)

@[reducible] noncomputable def ec21138_6589_1_337 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_226 P Q)

@[reducible] noncomputable def ec21138_6589_1_338 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_204 P Q)

@[reducible] noncomputable def ec21138_6589_1_339 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_221 P Q)

@[reducible] noncomputable def ec21138_6589_1_340 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_236 P Q)

@[reducible] noncomputable def ec21138_6589_1_341 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_252 P Q)

@[reducible] noncomputable def ec21138_6589_1_342 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_208 P Q)

@[reducible] noncomputable def ec21138_6589_1_343 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_205 P Q)

@[reducible] noncomputable def ec21138_6589_1_344 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_211 P Q)

@[reducible] noncomputable def ec21138_6589_1_345 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_257 P Q)

@[reducible] noncomputable def ec21138_6589_1_346 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_232 P Q)

@[reducible] noncomputable def ec21138_6589_1_347 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_235 P Q)

@[reducible] noncomputable def ec21138_6589_1_348 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_233 P Q)

@[reducible] noncomputable def ec21138_6589_1_349 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_255 P Q)

@[reducible] noncomputable def ec21138_6589_1_350 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_225 P Q)

@[reducible] noncomputable def ec21138_6589_1_351 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_209 P Q)

@[reducible] noncomputable def ec21138_6589_1_352 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_243 P Q)

@[reducible] noncomputable def ec21138_6589_1_353 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_241 P Q)

@[reducible] noncomputable def ec21138_6589_1_354 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_237 P Q)

@[reducible] noncomputable def ec21138_6589_1_355 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_242 P Q)

@[reducible] noncomputable def ec21138_6589_1_356 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_213 P Q)

@[reducible] noncomputable def ec21138_6589_1_357 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_227 P Q)

@[reducible] noncomputable def ec21138_6589_1_358 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_229 P Q)

@[reducible] noncomputable def ec21138_6589_1_359 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_234 P Q)

@[reducible] noncomputable def ec21138_6589_1_360 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_231 P Q)

@[reducible] noncomputable def ec21138_6589_1_361 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_249 P Q)

@[reducible] noncomputable def ec21138_6589_1_362 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_207 P Q)

@[reducible] noncomputable def ec21138_6589_1_363 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_192 P)

@[reducible] noncomputable def ec21138_6589_1_364 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_210 P Q)

@[reducible] noncomputable def ec21138_6589_1_365 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_214 P Q)

@[reducible] noncomputable def ec21138_6589_1_366 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_244 P Q)

@[reducible] noncomputable def ec21138_6589_1_367 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_217 P Q)

@[reducible] noncomputable def ec21138_6589_1_368 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_223 P Q)

@[reducible] noncomputable def ec21138_6589_1_369 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_206 P Q)

@[reducible] noncomputable def ec21138_6589_1_370 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_246 P Q)

@[reducible] noncomputable def ec21138_6589_1_371 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_254 P Q)

@[reducible] noncomputable def ec21138_6589_1_372 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_200 P Q)

@[reducible] noncomputable def ec21138_6589_1_373 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_250 P Q)

@[reducible] noncomputable def ec21138_6589_1_374 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_196 P Q)

@[reducible] noncomputable def ec21138_6589_1_375 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_201 P Q)

@[reducible] noncomputable def ec21138_6589_1_376 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_216 P Q)

@[reducible] noncomputable def ec21138_6589_1_377 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_212 P Q)

@[reducible] noncomputable def ec21138_6589_1_378 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_203 P Q)

@[reducible] noncomputable def ec21138_6589_1_379 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_193 P Q)

@[reducible] noncomputable def ec21138_6589_1_380 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_222 P Q)

@[reducible] noncomputable def ec21138_6589_1_381 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_219 P Q)

@[reducible] noncomputable def ec21138_6589_1_382 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_194 P Q)

@[reducible] noncomputable def ec21138_6589_1_383 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_197 P Q)

@[reducible] noncomputable def ec21138_6589_1_384 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_199 P Q)

@[reducible] noncomputable def ec21138_6589_1_385 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_230 P Q)

@[reducible] noncomputable def ec21138_6589_1_386 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_220 P Q)

@[reducible] noncomputable def ec21138_6589_1_387 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_240 P Q)

@[reducible] noncomputable def ec21138_6589_1_388 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_195 P Q)

@[reducible] noncomputable def ec21138_6589_1_389 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_256 P Q)

@[reducible] noncomputable def ec21138_6589_1_390 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_238 P Q)

@[reducible] noncomputable def ec21138_6589_1_454 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_381 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_455 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_367 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_456 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_339 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_457 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_358 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_458 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_346 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_459 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_338 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_460 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_368 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_461 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_379 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_462 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_326 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_463 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_366 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_464 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 495) (@instOfNatAtLeastTwo.{0} Real (nat_lit 495) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 494) (instOfNatNat (nat_lit 494))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 493) (instOfNatNat (nat_lit 493)))))))

@[reducible] noncomputable def ec21138_6589_1_465 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 12) (@instOfNatAtLeastTwo.{0} Real (nat_lit 12) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_76 (@Nat.instNeZeroSucc ec21138_6589_1_70))))

@[reducible] noncomputable def ec21138_6589_1_466 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 36) (@instOfNatAtLeastTwo.{0} Real (nat_lit 36) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_44 (@Nat.instNeZeroSucc ec21138_6589_1_55))))

@[reducible] noncomputable def ec21138_6589_1_467 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_33 (@Nat.instNeZeroSucc ec21138_6589_1_98))))

@[reducible] noncomputable def ec21138_6589_1_468 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 42) (@instOfNatAtLeastTwo.{0} Real (nat_lit 42) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 41) (instOfNatNat (nat_lit 41))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))))

@[reducible] noncomputable def ec21138_6589_1_469 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 7) (@instOfNatAtLeastTwo.{0} Real (nat_lit 7) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_77 (@Nat.instNeZeroSucc ec21138_6589_1_49))))

@[reducible] noncomputable def ec21138_6589_1_470 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 45) (@instOfNatAtLeastTwo.{0} Real (nat_lit 45) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 44) (instOfNatNat (nat_lit 44))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 43) (instOfNatNat (nat_lit 43)))))))

@[reducible] noncomputable def ec21138_6589_1_471 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 66) (@instOfNatAtLeastTwo.{0} Real (nat_lit 66) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 65) (instOfNatNat (nat_lit 65))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))))

@[reducible] noncomputable def ec21138_6589_1_472 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 165) (@instOfNatAtLeastTwo.{0} Real (nat_lit 165) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 164) (instOfNatNat (nat_lit 164))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 163) (instOfNatNat (nat_lit 163)))))))

@[reducible] noncomputable def ec21138_6589_1_473 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 35) (@instOfNatAtLeastTwo.{0} Real (nat_lit 35) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_55 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 33) (instOfNatNat (nat_lit 33)))))))

@[reducible] noncomputable def ec21138_6589_1_474 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 792) (@instOfNatAtLeastTwo.{0} Real (nat_lit 792) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 791) (instOfNatNat (nat_lit 791))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 790) (instOfNatNat (nat_lit 790)))))))

@[reducible] noncomputable def ec21138_6589_1_475 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_54 (@Nat.instNeZeroSucc ec21138_6589_1_51))))

@[reducible] noncomputable def ec21138_6589_1_476 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 220) (@instOfNatAtLeastTwo.{0} Real (nat_lit 220) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 219) (instOfNatNat (nat_lit 219))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 218) (instOfNatNat (nat_lit 218)))))))

@[reducible] noncomputable def ec21138_6589_1_477 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 21) (@instOfNatAtLeastTwo.{0} Real (nat_lit 21) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19)))))))

@[reducible] noncomputable def ec21138_6589_1_478 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 55) (@instOfNatAtLeastTwo.{0} Real (nat_lit 55) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_62 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 53) (instOfNatNat (nat_lit 53)))))))

@[reducible] noncomputable def ec21138_6589_1_479 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 120) (@instOfNatAtLeastTwo.{0} Real (nat_lit 120) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 119) (instOfNatNat (nat_lit 119))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 118) (instOfNatNat (nat_lit 118)))))))

@[reducible] noncomputable def ec21138_6589_1_480 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 56) (@instOfNatAtLeastTwo.{0} Real (nat_lit 56) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_65 (@Nat.instNeZeroSucc ec21138_6589_1_62))))

@[reducible] noncomputable def ec21138_6589_1_481 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 9) (@instOfNatAtLeastTwo.{0} Real (nat_lit 9) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_93 (@Nat.instNeZeroSucc ec21138_6589_1_86))))

@[reducible] noncomputable def ec21138_6589_1_482 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 330) (@instOfNatAtLeastTwo.{0} Real (nat_lit 330) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 329) (instOfNatNat (nat_lit 329))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 328) (instOfNatNat (nat_lit 328)))))))

@[reducible] noncomputable def ec21138_6589_1_483 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_97 (@Nat.instNeZeroSucc ec21138_6589_1_93))))

@[reducible] noncomputable def ec21138_6589_1_484 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 11) (@instOfNatAtLeastTwo.{0} Real (nat_lit 11) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_70 (@Nat.instNeZeroSucc ec21138_6589_1_97))))

@[reducible] noncomputable def ec21138_6589_1_485 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_51 (@Nat.instNeZeroSucc ec21138_6589_1_33))))

@[reducible] noncomputable def ec21138_6589_1_486 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 105) (@instOfNatAtLeastTwo.{0} Real (nat_lit 105) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 104) (instOfNatNat (nat_lit 104))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 103) (instOfNatNat (nat_lit 103)))))))

@[reducible] noncomputable def ec21138_6589_1_487 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 8) (@instOfNatAtLeastTwo.{0} Real (nat_lit 8) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_86 (@Nat.instNeZeroSucc ec21138_6589_1_77))))

@[reducible] noncomputable def ec21138_6589_1_488 :
    Real → Real :=
  ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 126) (@instOfNatAtLeastTwo.{0} Real (nat_lit 126) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 125) (instOfNatNat (nat_lit 125))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 124) (instOfNatNat (nat_lit 124)))))))

@[reducible] noncomputable def ec21138_6589_1_489 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_469 (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6589_1_490 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 28) (@instOfNatAtLeastTwo.{0} Real (nat_lit 28) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 27) (instOfNatNat (nat_lit 27))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 26) (instOfNatNat (nat_lit 26))))))) (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_491 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_466 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_492 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 140) (@instOfNatAtLeastTwo.{0} Real (nat_lit 140) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 139) (instOfNatNat (nat_lit 139))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 138) (instOfNatNat (nat_lit 138))))))) (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_493 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_479 (ec21138_6589_1_0 P Q)

@[reducible] noncomputable def ec21138_6589_1_494 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_465 (ec21138_6589_1_10 P Q)

@[reducible] noncomputable def ec21138_6589_1_495 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_485 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_496 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_468 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_497 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_469 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_498 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_479 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_499 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_471 (ec21138_6589_1_15 P Q)

@[reducible] noncomputable def ec21138_6589_1_500 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_478 (ec21138_6589_1_14 P Q)

@[reducible] noncomputable def ec21138_6589_1_501 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_471 (ec21138_6589_1_10 P Q)

@[reducible] noncomputable def ec21138_6589_1_502 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_468 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_503 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_475 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_504 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_477 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_505 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_472 (ec21138_6589_1_16 P Q)

@[reducible] noncomputable def ec21138_6589_1_506 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_484 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_507 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_472 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_508 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_486 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_509 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_456 P Q a)

@[reducible] noncomputable def ec21138_6589_1_510 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_485 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_511 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_482 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_512 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 6) (@instOfNatAtLeastTwo.{0} Real (nat_lit 6) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_49 ec21138_6589_1_107))) (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_513 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 70) (@instOfNatAtLeastTwo.{0} Real (nat_lit 70) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 69) (instOfNatNat (nat_lit 69))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 68) (instOfNatNat (nat_lit 68))))))) (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_514 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_488 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_515 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_474 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_516 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_465 (ec21138_6589_1_11 P Q)

@[reducible] noncomputable def ec21138_6589_1_517 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_476 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_518 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_481 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_519 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_457 P Q a)

@[reducible] noncomputable def ec21138_6589_1_520 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_483 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_521 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_477 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_522 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_466 (ec21138_6589_1_0 P Q)

@[reducible] noncomputable def ec21138_6589_1_523 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_462 P Q a)

@[reducible] noncomputable def ec21138_6589_1_524 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_481 (ec21138_6589_1_16 P Q)

@[reducible] noncomputable def ec21138_6589_1_525 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_484 (ec21138_6589_1_15 P Q)

@[reducible] noncomputable def ec21138_6589_1_526 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_483 (ec21138_6589_1_14 P Q)

@[reducible] noncomputable def ec21138_6589_1_527 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_480 (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_528 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_459 P Q a)

@[reducible] noncomputable def ec21138_6589_1_529 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_467 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_530 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_465 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_531 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_474 (ec21138_6589_1_0 P Q)

@[reducible] noncomputable def ec21138_6589_1_532 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_480 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_533 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_470 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_534 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_470 (ec21138_6589_1_16 P Q)

@[reducible] noncomputable def ec21138_6589_1_535 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_482 (ec21138_6589_1_0 P Q)

@[reducible] noncomputable def ec21138_6589_1_536 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_478 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_537 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 252) (@instOfNatAtLeastTwo.{0} Real (nat_lit 252) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 251) (instOfNatNat (nat_lit 251))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 250) (instOfNatNat (nat_lit 250))))))) (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_538 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_473 (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_539 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_460 P Q a)

@[reducible] noncomputable def ec21138_6589_1_540 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_485 (ec21138_6589_1_10 P Q)

@[reducible] noncomputable def ec21138_6589_1_541 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_455 P Q a)

@[reducible] noncomputable def ec21138_6589_1_542 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_476 (ec21138_6589_1_14 P Q)

@[reducible] noncomputable def ec21138_6589_1_543 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_473 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_544 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 132) (@instOfNatAtLeastTwo.{0} Real (nat_lit 132) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 131) (instOfNatNat (nat_lit 131))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 130) (instOfNatNat (nat_lit 130))))))) (ec21138_6589_1_10 P Q)

@[reducible] noncomputable def ec21138_6589_1_545 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 84) (@instOfNatAtLeastTwo.{0} Real (nat_lit 84) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 83) (instOfNatNat (nat_lit 83))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 82) (instOfNatNat (nat_lit 82))))))) (ec21138_6589_1_9 P Q)

@[reducible] noncomputable def ec21138_6589_1_546 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_483 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_547 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 210) (@instOfNatAtLeastTwo.{0} Real (nat_lit 210) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 209) (instOfNatNat (nat_lit 209))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 208) (instOfNatNat (nat_lit 208))))))) (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_548 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_454 P Q a)

@[reducible] noncomputable def ec21138_6589_1_549 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat ec21138_6589_1_98 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_550 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_471 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_551 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 30) (@instOfNatAtLeastTwo.{0} Real (nat_lit 30) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 29) (instOfNatNat (nat_lit 29))) (@Nat.instNeZeroSucc ec21138_6589_1_47)))) (ec21138_6589_1_10 P Q)

@[reducible] noncomputable def ec21138_6589_1_552 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_164 (@OfNat.ofNat.{0} Real (nat_lit 462) (@instOfNatAtLeastTwo.{0} Real (nat_lit 462) ec21138_6589_1_121 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 461) (instOfNatNat (nat_lit 461))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 460) (instOfNatNat (nat_lit 460))))))) (ec21138_6589_1_17 P Q)

@[reducible] noncomputable def ec21138_6589_1_553 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_486 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_554 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_458 P Q a)

@[reducible] noncomputable def ec21138_6589_1_555 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_483 (ec21138_6589_1_12 P Q)

@[reducible] noncomputable def ec21138_6589_1_556 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_467 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_557 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_488 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_558 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_463 P Q a)

@[reducible] noncomputable def ec21138_6589_1_559 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_475 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_560 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_487 (ec21138_6589_1_1 P Q)

@[reducible] noncomputable def ec21138_6589_1_561 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_464 (ec21138_6589_1_16 P Q)

@[reducible] noncomputable def ec21138_6589_1_562 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_461 P Q a)

@[reducible] noncomputable def ec21138_6589_1_563 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_464 (ec21138_6589_1_7 P Q)

@[reducible] noncomputable def ec21138_6589_1_564 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_487 (ec21138_6589_1_0 P Q)

@[reducible] noncomputable def ec21138_6589_1_567 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_540 P Q)

@[reducible] noncomputable def ec21138_6589_1_568 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_500 P Q)

@[reducible] noncomputable def ec21138_6589_1_569 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_549 P Q)

@[reducible] noncomputable def ec21138_6589_1_570 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_510 P Q)

@[reducible] noncomputable def ec21138_6589_1_571 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_502 P Q)

@[reducible] noncomputable def ec21138_6589_1_572 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_561 P Q)

@[reducible] noncomputable def ec21138_6589_1_573 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_517 P Q)

@[reducible] noncomputable def ec21138_6589_1_574 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_544 P Q)

@[reducible] noncomputable def ec21138_6589_1_575 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_492 P Q)

@[reducible] noncomputable def ec21138_6589_1_576 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_515 P Q)

@[reducible] noncomputable def ec21138_6589_1_577 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_496 P Q)

@[reducible] noncomputable def ec21138_6589_1_578 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_507 P Q)

@[reducible] noncomputable def ec21138_6589_1_579 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_563 P Q)

@[reducible] noncomputable def ec21138_6589_1_580 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_524 P Q)

@[reducible] noncomputable def ec21138_6589_1_581 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_521 P Q)

@[reducible] noncomputable def ec21138_6589_1_582 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_503 P Q)

@[reducible] noncomputable def ec21138_6589_1_583 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_555 P Q)

@[reducible] noncomputable def ec21138_6589_1_584 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_527 P Q)

@[reducible] noncomputable def ec21138_6589_1_585 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_564 P Q)

@[reducible] noncomputable def ec21138_6589_1_586 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_497 P Q)

@[reducible] noncomputable def ec21138_6589_1_587 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_491 P Q)

@[reducible] noncomputable def ec21138_6589_1_588 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_525 P Q)

@[reducible] noncomputable def ec21138_6589_1_589 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_513 P Q)

@[reducible] noncomputable def ec21138_6589_1_590 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_543 P Q)

@[reducible] noncomputable def ec21138_6589_1_591 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_495 P Q)

@[reducible] noncomputable def ec21138_6589_1_592 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_557 P Q)

@[reducible] noncomputable def ec21138_6589_1_593 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_520 P Q)

@[reducible] noncomputable def ec21138_6589_1_594 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_504 P Q)

@[reducible] noncomputable def ec21138_6589_1_595 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_536 P Q)

@[reducible] noncomputable def ec21138_6589_1_596 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_531 P Q)

@[reducible] noncomputable def ec21138_6589_1_597 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_553 P Q)

@[reducible] noncomputable def ec21138_6589_1_598 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_534 P Q)

@[reducible] noncomputable def ec21138_6589_1_599 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_546 P Q)

@[reducible] noncomputable def ec21138_6589_1_600 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_518 P Q)

@[reducible] noncomputable def ec21138_6589_1_601 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_545 P Q)

@[reducible] noncomputable def ec21138_6589_1_602 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_551 P Q)

@[reducible] noncomputable def ec21138_6589_1_603 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_547 P Q)

@[reducible] noncomputable def ec21138_6589_1_604 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_560 P Q)

@[reducible] noncomputable def ec21138_6589_1_605 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_522 P Q)

@[reducible] noncomputable def ec21138_6589_1_606 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_490 P Q)

@[reducible] noncomputable def ec21138_6589_1_607 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_552 P Q)

@[reducible] noncomputable def ec21138_6589_1_608 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_516 P Q)

@[reducible] noncomputable def ec21138_6589_1_609 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_512 P Q)

@[reducible] noncomputable def ec21138_6589_1_610 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_556 P Q)

@[reducible] noncomputable def ec21138_6589_1_611 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_514 P Q)

@[reducible] noncomputable def ec21138_6589_1_612 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_489 P)

@[reducible] noncomputable def ec21138_6589_1_613 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_550 P Q)

@[reducible] noncomputable def ec21138_6589_1_614 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_508 P Q)

@[reducible] noncomputable def ec21138_6589_1_615 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_559 P Q)

@[reducible] noncomputable def ec21138_6589_1_616 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_535 P Q)

@[reducible] noncomputable def ec21138_6589_1_617 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_506 P Q)

@[reducible] noncomputable def ec21138_6589_1_618 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_511 P Q)

@[reducible] noncomputable def ec21138_6589_1_619 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_501 P Q)

@[reducible] noncomputable def ec21138_6589_1_620 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_526 P Q)

@[reducible] noncomputable def ec21138_6589_1_621 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_494 P Q)

@[reducible] noncomputable def ec21138_6589_1_622 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_542 P Q)

@[reducible] noncomputable def ec21138_6589_1_623 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_530 P Q)

@[reducible] noncomputable def ec21138_6589_1_624 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_498 P Q)

@[reducible] noncomputable def ec21138_6589_1_625 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_505 P Q)

@[reducible] noncomputable def ec21138_6589_1_626 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_533 P Q)

@[reducible] noncomputable def ec21138_6589_1_627 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_537 P Q)

@[reducible] noncomputable def ec21138_6589_1_628 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_538 P Q)

@[reducible] noncomputable def ec21138_6589_1_629 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_532 P Q)

@[reducible] noncomputable def ec21138_6589_1_630 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_493 P Q)

@[reducible] noncomputable def ec21138_6589_1_631 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_499 P Q)

@[reducible] noncomputable def ec21138_6589_1_632 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_110 (ec21138_6589_1_529 P Q)

@[reducible] noncomputable def ec21138_6589_1_634 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_356 P Q (ec21138_6589_1_363 P a)

@[reducible] noncomputable def ec21138_6589_1_635 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_130 P Q (ec21138_6589_1_519 P Q a)

@[reducible] noncomputable def ec21138_6589_1_701 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_600 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_702 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_615 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_703 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_570 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_704 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_623 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_705 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_586 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_706 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_599 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_707 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_604 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_708 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_610 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_709 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_617 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_710 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_569 P Q (ec21138_6589_1_128 P a)

@[reducible] noncomputable def ec21138_6589_1_711 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_634 P Q a)

@[reducible] noncomputable def ec21138_6589_1_712 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_707 P Q a)

@[reducible] noncomputable def ec21138_6589_1_713 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_704 P Q a)

@[reducible] noncomputable def ec21138_6589_1_714 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_701 P Q a)

@[reducible] noncomputable def ec21138_6589_1_715 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_710 P Q a)

@[reducible] noncomputable def ec21138_6589_1_716 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_703 P Q a)

@[reducible] noncomputable def ec21138_6589_1_717 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_702 P Q a)

@[reducible] noncomputable def ec21138_6589_1_718 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_705 P Q a)

@[reducible] noncomputable def ec21138_6589_1_719 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_706 P Q a)

@[reducible] noncomputable def ec21138_6589_1_720 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_709 P Q a)

@[reducible] noncomputable def ec21138_6589_1_721 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_708 P Q a)

@[reducible] noncomputable def ec21138_6589_1_722 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_342 P Q (ec21138_6589_1_541 P Q a)

@[reducible] noncomputable def ec21138_6589_1_723 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_347 P Q (ec21138_6589_1_528 P Q a)

@[reducible] noncomputable def ec21138_6589_1_724 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_355 P Q (ec21138_6589_1_554 P Q a)

@[reducible] noncomputable def ec21138_6589_1_725 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_372 P Q (ec21138_6589_1_509 P Q a)

@[reducible] noncomputable def ec21138_6589_1_726 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_351 P Q (ec21138_6589_1_539 P Q a)

@[reducible] noncomputable def ec21138_6589_1_727 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_384 P Q (ec21138_6589_1_558 P Q a)

@[reducible] noncomputable def ec21138_6589_1_728 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_343 P Q (ec21138_6589_1_523 P Q a)

@[reducible] noncomputable def ec21138_6589_1_729 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_333 P Q (ec21138_6589_1_562 P Q a)

@[reducible] noncomputable def ec21138_6589_1_730 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_374 P Q (ec21138_6589_1_548 P Q a)

@[reducible] noncomputable def ec21138_6589_1_759 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_727 P Q a)

@[reducible] noncomputable def ec21138_6589_1_760 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_729 P Q a)

@[reducible] noncomputable def ec21138_6589_1_761 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_728 P Q a)

@[reducible] noncomputable def ec21138_6589_1_762 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_724 P Q a)

@[reducible] noncomputable def ec21138_6589_1_763 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_730 P Q a)

@[reducible] noncomputable def ec21138_6589_1_764 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_723 P Q a)

@[reducible] noncomputable def ec21138_6589_1_765 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_130 P Q (ec21138_6589_1_715 P Q a)

@[reducible] noncomputable def ec21138_6589_1_766 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_722 P Q a)

@[reducible] noncomputable def ec21138_6589_1_767 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_726 P Q a)

@[reducible] noncomputable def ec21138_6589_1_768 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_725 P Q a)

@[reducible] noncomputable def ec21138_6589_1_781 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_377 P Q (ec21138_6589_1_711 P Q a)

@[reducible] noncomputable def ec21138_6589_1_785 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_141 P Q (ec21138_6589_1_762 P Q a)

@[reducible] noncomputable def ec21138_6589_1_786 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_781 P Q a)

@[reducible] noncomputable def ec21138_6589_1_787 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_571 P Q (ec21138_6589_1_612 P a)

@[reducible] noncomputable def ec21138_6589_1_788 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_378 P Q (ec21138_6589_1_764 P Q a)

@[reducible] noncomputable def ec21138_6589_1_789 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_387 P Q (ec21138_6589_1_767 P Q a)

@[reducible] noncomputable def ec21138_6589_1_790 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_325 P Q (ec21138_6589_1_768 P Q a)

@[reducible] noncomputable def ec21138_6589_1_791 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_350 P Q (ec21138_6589_1_761 P Q a)

@[reducible] noncomputable def ec21138_6589_1_792 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_375 P Q (ec21138_6589_1_763 P Q a)

@[reducible] noncomputable def ec21138_6589_1_793 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_386 P Q (ec21138_6589_1_766 P Q a)

@[reducible] noncomputable def ec21138_6589_1_794 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_344 P Q (ec21138_6589_1_759 P Q a)

@[reducible] noncomputable def ec21138_6589_1_795 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_335 P Q (ec21138_6589_1_760 P Q a)

@[reducible] noncomputable def ec21138_6589_1_796 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_787 P Q a)

@[reducible] noncomputable def ec21138_6589_1_797 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_793 P Q a)

@[reducible] noncomputable def ec21138_6589_1_798 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_794 P Q a)

@[reducible] noncomputable def ec21138_6589_1_799 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_795 P Q a)

@[reducible] noncomputable def ec21138_6589_1_800 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_790 P Q a)

@[reducible] noncomputable def ec21138_6589_1_801 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_791 P Q a)

@[reducible] noncomputable def ec21138_6589_1_802 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_789 P Q a)

@[reducible] noncomputable def ec21138_6589_1_803 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_788 P Q a)

@[reducible] noncomputable def ec21138_6589_1_804 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_792 P Q a)

@[reducible] noncomputable def ec21138_6589_1_806 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_587 P Q (ec21138_6589_1_714 P Q a)

@[reducible] noncomputable def ec21138_6589_1_807 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_581 P Q (ec21138_6589_1_718 P Q a)

@[reducible] noncomputable def ec21138_6589_1_808 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_609 P Q (ec21138_6589_1_716 P Q a)

@[reducible] noncomputable def ec21138_6589_1_809 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_626 P Q (ec21138_6589_1_719 P Q a)

@[reducible] noncomputable def ec21138_6589_1_810 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_632 P Q (ec21138_6589_1_721 P Q a)

@[reducible] noncomputable def ec21138_6589_1_811 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_583 P Q (ec21138_6589_1_717 P Q a)

@[reducible] noncomputable def ec21138_6589_1_812 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_606 P Q (ec21138_6589_1_712 P Q a)

@[reducible] noncomputable def ec21138_6589_1_813 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_613 P Q (ec21138_6589_1_713 P Q a)

@[reducible] noncomputable def ec21138_6589_1_814 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_595 P Q (ec21138_6589_1_720 P Q a)

@[reducible] noncomputable def ec21138_6589_1_815 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_330 P Q (ec21138_6589_1_786 P Q a)

@[reducible] noncomputable def ec21138_6589_1_816 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_135 P Q (ec21138_6589_1_799 P Q a)

@[reducible] noncomputable def ec21138_6589_1_817 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_808 P Q a)

@[reducible] noncomputable def ec21138_6589_1_818 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_811 P Q a)

@[reducible] noncomputable def ec21138_6589_1_819 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_813 P Q a)

@[reducible] noncomputable def ec21138_6589_1_820 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_810 P Q a)

@[reducible] noncomputable def ec21138_6589_1_821 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_806 P Q a)

@[reducible] noncomputable def ec21138_6589_1_822 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_812 P Q a)

@[reducible] noncomputable def ec21138_6589_1_823 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_814 P Q a)

@[reducible] noncomputable def ec21138_6589_1_824 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_809 P Q a)

@[reducible] noncomputable def ec21138_6589_1_825 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_807 P Q a)

@[reducible] noncomputable def ec21138_6589_1_826 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_815 P Q a)

@[reducible] noncomputable def ec21138_6589_1_827 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_141 P Q (ec21138_6589_1_820 P Q a)

@[reducible] noncomputable def ec21138_6589_1_828 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_369 P Q (ec21138_6589_1_801 P Q a)

@[reducible] noncomputable def ec21138_6589_1_829 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_388 P Q (ec21138_6589_1_802 P Q a)

@[reducible] noncomputable def ec21138_6589_1_830 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_353 P Q (ec21138_6589_1_804 P Q a)

@[reducible] noncomputable def ec21138_6589_1_831 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_348 P Q (ec21138_6589_1_797 P Q a)

@[reducible] noncomputable def ec21138_6589_1_832 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_354 P Q (ec21138_6589_1_803 P Q a)

@[reducible] noncomputable def ec21138_6589_1_833 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_370 P Q (ec21138_6589_1_800 P Q a)

@[reducible] noncomputable def ec21138_6589_1_834 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_349 P Q (ec21138_6589_1_798 P Q a)

@[reducible] noncomputable def ec21138_6589_1_835 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_830 P Q a)

@[reducible] noncomputable def ec21138_6589_1_836 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_834 P Q a)

@[reducible] noncomputable def ec21138_6589_1_837 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_833 P Q a)

@[reducible] noncomputable def ec21138_6589_1_838 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_832 P Q a)

@[reducible] noncomputable def ec21138_6589_1_839 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_828 P Q a)

@[reducible] noncomputable def ec21138_6589_1_840 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_829 P Q a)

@[reducible] noncomputable def ec21138_6589_1_841 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_831 P Q a)

@[reducible] noncomputable def ec21138_6589_1_843 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_340 P Q (ec21138_6589_1_826 P Q a)

@[reducible] noncomputable def ec21138_6589_1_844 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_154 P Q (ec21138_6589_1_836 P Q a)

@[reducible] noncomputable def ec21138_6589_1_845 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_614 P Q (ec21138_6589_1_796 P Q a)

@[reducible] noncomputable def ec21138_6589_1_846 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_843 P Q a)

@[reducible] noncomputable def ec21138_6589_1_848 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_845 P Q a)

@[reducible] noncomputable def ec21138_6589_1_853 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_371 P Q (ec21138_6589_1_835 P Q a)

@[reducible] noncomputable def ec21138_6589_1_854 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_328 P Q (ec21138_6589_1_840 P Q a)

@[reducible] noncomputable def ec21138_6589_1_855 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_373 P Q (ec21138_6589_1_839 P Q a)

@[reducible] noncomputable def ec21138_6589_1_856 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_352 P Q (ec21138_6589_1_841 P Q a)

@[reducible] noncomputable def ec21138_6589_1_857 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_332 P Q (ec21138_6589_1_837 P Q a)

@[reducible] noncomputable def ec21138_6589_1_858 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_389 P Q (ec21138_6589_1_838 P Q a)

@[reducible] noncomputable def ec21138_6589_1_859 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_591 P Q (ec21138_6589_1_817 P Q a)

@[reducible] noncomputable def ec21138_6589_1_860 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_629 P Q (ec21138_6589_1_822 P Q a)

@[reducible] noncomputable def ec21138_6589_1_861 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_573 P Q (ec21138_6589_1_819 P Q a)

@[reducible] noncomputable def ec21138_6589_1_862 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_601 P Q (ec21138_6589_1_821 P Q a)

@[reducible] noncomputable def ec21138_6589_1_863 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_593 P Q (ec21138_6589_1_818 P Q a)

@[reducible] noncomputable def ec21138_6589_1_864 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_624 P Q (ec21138_6589_1_824 P Q a)

@[reducible] noncomputable def ec21138_6589_1_865 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_628 P Q (ec21138_6589_1_825 P Q a)

@[reducible] noncomputable def ec21138_6589_1_866 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_578 P Q (ec21138_6589_1_823 P Q a)

@[reducible] noncomputable def ec21138_6589_1_867 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_858 P Q a)

@[reducible] noncomputable def ec21138_6589_1_868 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_853 P Q a)

@[reducible] noncomputable def ec21138_6589_1_869 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_855 P Q a)

@[reducible] noncomputable def ec21138_6589_1_870 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_856 P Q a)

@[reducible] noncomputable def ec21138_6589_1_871 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_857 P Q a)

@[reducible] noncomputable def ec21138_6589_1_872 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_854 P Q a)

@[reducible] noncomputable def ec21138_6589_1_873 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_865 P Q a)

@[reducible] noncomputable def ec21138_6589_1_874 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_864 P Q a)

@[reducible] noncomputable def ec21138_6589_1_875 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_860 P Q a)

@[reducible] noncomputable def ec21138_6589_1_876 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_866 P Q a)

@[reducible] noncomputable def ec21138_6589_1_877 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_861 P Q a)

@[reducible] noncomputable def ec21138_6589_1_878 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_863 P Q a)

@[reducible] noncomputable def ec21138_6589_1_879 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_859 P Q a)

@[reducible] noncomputable def ec21138_6589_1_880 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_862 P Q a)

@[reducible] noncomputable def ec21138_6589_1_881 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_376 P Q (ec21138_6589_1_846 P Q a)

@[reducible] noncomputable def ec21138_6589_1_882 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_129 P Q (ec21138_6589_1_868 P Q a)

@[reducible] noncomputable def ec21138_6589_1_884 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_135 P Q (ec21138_6589_1_879 P Q a)

@[reducible] noncomputable def ec21138_6589_1_885 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_881 P Q a)

@[reducible] noncomputable def ec21138_6589_1_886 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_882 P Q a)

@[reducible] noncomputable def ec21138_6589_1_887 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_365 P Q (ec21138_6589_1_869 P Q a)

@[reducible] noncomputable def ec21138_6589_1_888 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_362 P Q (ec21138_6589_1_867 P Q a)

@[reducible] noncomputable def ec21138_6589_1_889 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_345 P Q (ec21138_6589_1_870 P Q a)

@[reducible] noncomputable def ec21138_6589_1_890 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_383 P Q (ec21138_6589_1_871 P Q a)

@[reducible] noncomputable def ec21138_6589_1_891 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_359 P Q (ec21138_6589_1_872 P Q a)

@[reducible] noncomputable def ec21138_6589_1_892 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_129 P Q (ec21138_6589_1_885 P Q a)

@[reducible] noncomputable def ec21138_6589_1_893 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_155 P Q (ec21138_6589_1_886 P Q a)

@[reducible] noncomputable def ec21138_6589_1_894 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_889 P Q a)

@[reducible] noncomputable def ec21138_6589_1_895 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_887 P Q a)

@[reducible] noncomputable def ec21138_6589_1_896 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_888 P Q a)

@[reducible] noncomputable def ec21138_6589_1_897 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_890 P Q a)

@[reducible] noncomputable def ec21138_6589_1_898 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_891 P Q a)

@[reducible] noncomputable def ec21138_6589_1_900 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_575 P Q (ec21138_6589_1_848 P Q a)

@[reducible] noncomputable def ec21138_6589_1_901 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_900 P Q a)

@[reducible] noncomputable def ec21138_6589_1_902 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_603 P Q (ec21138_6589_1_874 P Q a)

@[reducible] noncomputable def ec21138_6589_1_903 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_592 P Q (ec21138_6589_1_880 P Q a)

@[reducible] noncomputable def ec21138_6589_1_904 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_579 P Q (ec21138_6589_1_877 P Q a)

@[reducible] noncomputable def ec21138_6589_1_905 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_618 P Q (ec21138_6589_1_876 P Q a)

@[reducible] noncomputable def ec21138_6589_1_906 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_590 P Q (ec21138_6589_1_873 P Q a)

@[reducible] noncomputable def ec21138_6589_1_907 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_589 P Q (ec21138_6589_1_875 P Q a)

@[reducible] noncomputable def ec21138_6589_1_908 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_582 P Q (ec21138_6589_1_878 P Q a)

@[reducible] noncomputable def ec21138_6589_1_909 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_337 P Q (ec21138_6589_1_896 P Q a)

@[reducible] noncomputable def ec21138_6589_1_910 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_336 P Q (ec21138_6589_1_894 P Q a)

@[reducible] noncomputable def ec21138_6589_1_911 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_364 P Q (ec21138_6589_1_895 P Q a)

@[reducible] noncomputable def ec21138_6589_1_912 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_380 P Q (ec21138_6589_1_898 P Q a)

@[reducible] noncomputable def ec21138_6589_1_913 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_390 P Q (ec21138_6589_1_897 P Q a)

@[reducible] noncomputable def ec21138_6589_1_914 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_905 P Q a)

@[reducible] noncomputable def ec21138_6589_1_915 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_907 P Q a)

@[reducible] noncomputable def ec21138_6589_1_916 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_906 P Q a)

@[reducible] noncomputable def ec21138_6589_1_917 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_904 P Q a)

@[reducible] noncomputable def ec21138_6589_1_918 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_902 P Q a)

@[reducible] noncomputable def ec21138_6589_1_919 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_903 P Q a)

@[reducible] noncomputable def ec21138_6589_1_920 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_908 P Q a)

@[reducible] noncomputable def ec21138_6589_1_921 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_913 P Q a)

@[reducible] noncomputable def ec21138_6589_1_922 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_911 P Q a)

@[reducible] noncomputable def ec21138_6589_1_923 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_912 P Q a)

@[reducible] noncomputable def ec21138_6589_1_924 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_910 P Q a)

@[reducible] noncomputable def ec21138_6589_1_925 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_909 P Q a)

@[reducible] noncomputable def ec21138_6589_1_926 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_154 P Q (ec21138_6589_1_920 P Q a)

@[reducible] noncomputable def ec21138_6589_1_927 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_133 P Q (ec21138_6589_1_923 P Q a)

@[reducible] noncomputable def ec21138_6589_1_928 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_341 P Q (ec21138_6589_1_925 P Q a)

@[reducible] noncomputable def ec21138_6589_1_929 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_331 P Q (ec21138_6589_1_922 P Q a)

@[reducible] noncomputable def ec21138_6589_1_930 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_385 P Q (ec21138_6589_1_924 P Q a)

@[reducible] noncomputable def ec21138_6589_1_931 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_361 P Q (ec21138_6589_1_921 P Q a)

@[reducible] noncomputable def ec21138_6589_1_932 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_597 P Q (ec21138_6589_1_901 P Q a)

@[reducible] noncomputable def ec21138_6589_1_933 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_930 P Q a)

@[reducible] noncomputable def ec21138_6589_1_934 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_929 P Q a)

@[reducible] noncomputable def ec21138_6589_1_935 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_928 P Q a)

@[reducible] noncomputable def ec21138_6589_1_936 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_931 P Q a)

@[reducible] noncomputable def ec21138_6589_1_937 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_932 P Q a)

@[reducible] noncomputable def ec21138_6589_1_938 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_156 P Q (ec21138_6589_1_934 P Q a)

@[reducible] noncomputable def ec21138_6589_1_939 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_607 P Q (ec21138_6589_1_914 P Q a)

@[reducible] noncomputable def ec21138_6589_1_940 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_576 P Q (ec21138_6589_1_917 P Q a)

@[reducible] noncomputable def ec21138_6589_1_941 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_584 P Q (ec21138_6589_1_915 P Q a)

@[reducible] noncomputable def ec21138_6589_1_942 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_611 P Q (ec21138_6589_1_919 P Q a)

@[reducible] noncomputable def ec21138_6589_1_943 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_627 P Q (ec21138_6589_1_918 P Q a)

@[reducible] noncomputable def ec21138_6589_1_944 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_594 P Q (ec21138_6589_1_916 P Q a)

@[reducible] noncomputable def ec21138_6589_1_945 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_942 P Q a)

@[reducible] noncomputable def ec21138_6589_1_946 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_941 P Q a)

@[reducible] noncomputable def ec21138_6589_1_947 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_939 P Q a)

@[reducible] noncomputable def ec21138_6589_1_948 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_944 P Q a)

@[reducible] noncomputable def ec21138_6589_1_949 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_940 P Q a)

@[reducible] noncomputable def ec21138_6589_1_950 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_943 P Q a)

@[reducible] noncomputable def ec21138_6589_1_951 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_360 P Q (ec21138_6589_1_935 P Q a)

@[reducible] noncomputable def ec21138_6589_1_952 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_382 P Q (ec21138_6589_1_936 P Q a)

@[reducible] noncomputable def ec21138_6589_1_953 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_327 P Q (ec21138_6589_1_933 P Q a)

@[reducible] noncomputable def ec21138_6589_1_954 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_129 P Q (ec21138_6589_1_948 P Q a)

@[reducible] noncomputable def ec21138_6589_1_955 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_951 P Q a)

@[reducible] noncomputable def ec21138_6589_1_956 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_953 P Q a)

@[reducible] noncomputable def ec21138_6589_1_957 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_952 P Q a)

@[reducible] noncomputable def ec21138_6589_1_958 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_954 P Q a)

@[reducible] noncomputable def ec21138_6589_1_959 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_159 P Q (ec21138_6589_1_955 P Q a)

@[reducible] noncomputable def ec21138_6589_1_960 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_155 P Q (ec21138_6589_1_958 P Q a)

@[reducible] noncomputable def ec21138_6589_1_961 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_577 P Q (ec21138_6589_1_937 P Q a)

@[reducible] noncomputable def ec21138_6589_1_962 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_334 P Q (ec21138_6589_1_957 P Q a)

@[reducible] noncomputable def ec21138_6589_1_963 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_329 P Q (ec21138_6589_1_956 P Q a)

@[reducible] noncomputable def ec21138_6589_1_964 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_961 P Q a)

@[reducible] noncomputable def ec21138_6589_1_965 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_962 P Q a)

@[reducible] noncomputable def ec21138_6589_1_966 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_963 P Q a)

@[reducible] noncomputable def ec21138_6589_1_967 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_129 P Q (ec21138_6589_1_964 P Q a)

@[reducible] noncomputable def ec21138_6589_1_968 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_621 P Q (ec21138_6589_1_945 P Q a)

@[reducible] noncomputable def ec21138_6589_1_969 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_567 P Q (ec21138_6589_1_946 P Q a)

@[reducible] noncomputable def ec21138_6589_1_970 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_602 P Q (ec21138_6589_1_950 P Q a)

@[reducible] noncomputable def ec21138_6589_1_971 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_619 P Q (ec21138_6589_1_947 P Q a)

@[reducible] noncomputable def ec21138_6589_1_972 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_574 P Q (ec21138_6589_1_949 P Q a)

@[reducible] noncomputable def ec21138_6589_1_973 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_971 P Q a)

@[reducible] noncomputable def ec21138_6589_1_974 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_969 P Q a)

@[reducible] noncomputable def ec21138_6589_1_975 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_970 P Q a)

@[reducible] noncomputable def ec21138_6589_1_976 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_972 P Q a)

@[reducible] noncomputable def ec21138_6589_1_977 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_144 P Q (ec21138_6589_1_965 P Q a)

@[reducible] noncomputable def ec21138_6589_1_978 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_968 P Q a)

@[reducible] noncomputable def ec21138_6589_1_979 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_357 P Q (ec21138_6589_1_966 P Q a)

@[reducible] noncomputable def ec21138_6589_1_980 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_979 P Q a)

@[reducible] noncomputable def ec21138_6589_1_981 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_123 Q (ec21138_6589_1_980 P Q a)

@[reducible] noncomputable def ec21138_6589_1_982 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_616 P Q (ec21138_6589_1_973 P Q a)

@[reducible] noncomputable def ec21138_6589_1_983 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_585 P Q (ec21138_6589_1_974 P Q a)

@[reducible] noncomputable def ec21138_6589_1_984 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_630 P Q (ec21138_6589_1_975 P Q a)

@[reducible] noncomputable def ec21138_6589_1_985 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_596 P Q (ec21138_6589_1_976 P Q a)

@[reducible] noncomputable def ec21138_6589_1_986 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_605 P Q (ec21138_6589_1_978 P Q a)

@[reducible] noncomputable def ec21138_6589_1_987 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_986 P Q a)

@[reducible] noncomputable def ec21138_6589_1_988 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_982 P Q a)

@[reducible] noncomputable def ec21138_6589_1_989 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_983 P Q a)

@[reducible] noncomputable def ec21138_6589_1_990 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_984 P Q a)

@[reducible] noncomputable def ec21138_6589_1_991 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_985 P Q a)

@[reducible] noncomputable def ec21138_6589_1_992 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_133 P Q (ec21138_6589_1_989 P Q a)

@[reducible] noncomputable def ec21138_6589_1_994 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_572 P Q (ec21138_6589_1_991 P Q a)

@[reducible] noncomputable def ec21138_6589_1_995 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_580 P Q (ec21138_6589_1_987 P Q a)

@[reducible] noncomputable def ec21138_6589_1_996 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_625 P Q (ec21138_6589_1_988 P Q a)

@[reducible] noncomputable def ec21138_6589_1_997 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_598 P Q (ec21138_6589_1_990 P Q a)

@[reducible] noncomputable def ec21138_6589_1_998 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_996 P Q a)

@[reducible] noncomputable def ec21138_6589_1_999 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_995 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1000 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_997 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1001 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_994 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1002 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_156 P Q (ec21138_6589_1_999 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1003 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_622 P Q (ec21138_6589_1_1001 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1004 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_568 P Q (ec21138_6589_1_998 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1005 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_620 P Q (ec21138_6589_1_1000 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1006 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_1003 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1007 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_1004 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1008 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_1005 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1009 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_159 P Q (ec21138_6589_1_1008 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1010 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_588 P Q (ec21138_6589_1_1007 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1011 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_631 P Q (ec21138_6589_1_1006 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1012 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_1011 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1013 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_1010 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1014 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_144 P Q (ec21138_6589_1_1013 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1016 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_608 P Q (ec21138_6589_1_1012 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1017 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_118 a (ec21138_6589_1_1016 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1018 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_123 Q (ec21138_6589_1_1017 P Q a)

@[reducible] noncomputable def ec21138_6589_1_1077 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_12 P Q

@[reducible] noncomputable def ec21138_6589_1_1078 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_128 P a

@[reducible] noncomputable def ec21138_6589_1_1079 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6589_1_1 P Q

@[reducible] noncomputable def ec21138_6589_1_1080 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_635 P Q a

@[reducible] noncomputable def ec21138_6589_1_1081 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_816 P Q a

@[reducible] noncomputable def ec21138_6589_1_1082 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_884 P Q a

@[reducible] noncomputable def ec21138_6589_1_1083 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_765 P Q a

@[reducible] noncomputable def ec21138_6589_1_1084 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_165 P Q a

@[reducible] noncomputable def ec21138_6589_1_1085 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_785 P Q a

@[reducible] noncomputable def ec21138_6589_1_1086 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Point :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_63 P Q a

@[reducible] noncomputable def ec21138_6589_1_1087 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_119 P Q a

@[reducible] noncomputable def ec21138_6589_1_1088 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_827 P Q a

@[reducible] noncomputable def ec21138_6589_1_1090 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1087 P Q a

@[reducible] noncomputable def ec21138_6589_1_1091 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1084 P Q a

@[reducible] noncomputable def ec21138_6589_1_1092 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1080 P Q a

@[reducible] noncomputable def ec21138_6589_1_1093 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1083 P Q a

@[reducible] noncomputable def ec21138_6589_1_1094 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1084 P Q a

@[reducible] noncomputable def ec21138_6589_1_1095 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1087 P Q a

@[reducible] noncomputable def ec21138_6589_1_1096 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1088 P Q a

@[reducible] noncomputable def ec21138_6589_1_1097 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1085 P Q a

@[reducible] noncomputable def ec21138_6589_1_1098 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1084 P Q a

@[reducible] noncomputable def ec21138_6589_1_1099 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1087 P Q a

@[reducible] noncomputable def ec21138_6589_1_1100 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1082 P Q a

@[reducible] noncomputable def ec21138_6589_1_1101 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1084 P Q a

@[reducible] noncomputable def ec21138_6589_1_1102 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1081 P Q a

@[reducible] noncomputable def ec21138_6589_1_1103 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) (a : Real) ↦ ec21138_6589_1_1087 P Q a

@[reducible] noncomputable def ec21138_6666_1_2 :
    NonAssocSemiring.{0} Real :=
  @Semiring.toNonAssocSemiring.{0} Real Real.semiring

@[reducible] noncomputable def ec21138_6666_1_5 :
    Real → Real :=
  @Neg.neg.{0} Real Real.instNeg

@[reducible] noncomputable def ec21138_6666_1_6 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec21138_6666_1_8 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Form Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polar P (OAI.NumberTheory.Beal.Edwards.WZ P)

@[reducible] noncomputable def ec21138_6666_1_10 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5120) (instOfNatNat (nat_lit 5120))

@[reducible] noncomputable def ec21138_6666_1_13 :
    Pow.{0, 0} Real Nat :=
  @NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)

@[reducible] noncomputable def ec21138_6666_1_14 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 35) (instOfNatNat (nat_lit 35))

@[reducible] noncomputable def ec21138_6666_1_19 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec21138_6666_1_23 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 128) (instOfNatNat (nat_lit 128))

@[reducible] noncomputable def ec21138_6666_1_25 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 11) (instOfNatNat (nat_lit 11))

@[reducible] noncomputable def ec21138_6666_1_26 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec21138_6666_1_29 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 102400) (instOfNatNat (nat_lit 102400))

@[reducible] noncomputable def ec21138_6666_1_30 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec21138_6666_1_36 :
    SMul.{0, 0} Nat Real :=
  @NSMul.toSMul.{0} Real (@AddMonoid.toNSMul.{0} Real Real.instAddMonoid)

@[reducible] noncomputable def ec21138_6666_1_38 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 11264) (instOfNatNat (nat_lit 11264))

@[reducible] noncomputable def ec21138_6666_1_41 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec21138_6666_1_43 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))

@[reducible] noncomputable def ec21138_6666_1_45 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec21138_6666_1_46 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))

@[reducible] noncomputable def ec21138_6666_1_48 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec21138_6666_1_49 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec21138_6666_1_52 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 80) (instOfNatNat (nat_lit 80))

@[reducible] noncomputable def ec21138_6666_1_53 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2016) (instOfNatNat (nat_lit 2016))

@[reducible] noncomputable def ec21138_6666_1_54 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec21138_6666_1_55 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 640) (instOfNatNat (nat_lit 640))

@[reducible] noncomputable def ec21138_6666_1_56 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ @OAI.NumberTheory.Beal.Edwards.Form.get Real (ec21138_6666_1_8 P)

theorem ec21138_6666_1_57 :
    @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec21138_6666_1_48 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instNeZeroSucc ec21138_6666_1_48

@[reducible] noncomputable def ec21138_6666_1_58 :
    Real → Real → Real :=
  ec21138_6666_1_6 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec21138_6666_1_60 :
    Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)

@[reducible] noncomputable def ec21138_6666_1_61 :
    (x : Nat) → OfNat.{0} (Fin ec21138_6666_1_45) x → Fin ec21138_6666_1_45 :=
  @OfNat.ofNat.{0} (Fin ec21138_6666_1_45)

@[reducible] noncomputable def ec21138_6666_1_64 :
    Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec21138_6666_1_66 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real ec21138_6666_1_2))

@[reducible] noncomputable def ec21138_6666_1_67 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_58 (OAI.NumberTheory.Beal.Edwards.X P)

@[reducible] noncomputable def ec21138_6666_1_68 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_58 (OAI.NumberTheory.Beal.Edwards.Y P)

@[reducible] noncomputable def ec21138_6666_1_69 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_67 P (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6666_1_70 :
    {i : Nat} → OfNat.{0} (Fin ec21138_6666_1_45) i :=
  @Fin.instOfNat ec21138_6666_1_45 ec21138_6666_1_57

@[reducible] noncomputable def ec21138_6666_1_71 :
    Nat → Real → Real :=
  @HSMul.hSMul.{0, 0, 0} Nat Real Real (@instHSMul.{0, 0} Nat Real ec21138_6666_1_36)

@[reducible] noncomputable def ec21138_6666_1_72 :
    Real → Real → Real :=
  ec21138_6666_1_6 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} Real ec21138_6666_1_2))))

@[reducible] noncomputable def ec21138_6666_1_73 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@NPow.ofPow.{0} Real ec21138_6666_1_13)))

@[reducible] noncomputable def ec21138_6666_1_74 :
    OAI.NumberTheory.Beal.Edwards.Point → Nat → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_73 (OAI.NumberTheory.Beal.Edwards.Y P)

@[reducible] noncomputable def ec21138_6666_1_75 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_58 (ec21138_6666_1_67 P (OAI.NumberTheory.Beal.Edwards.Y P))

@[reducible] noncomputable def ec21138_6666_1_77 :
    OAI.NumberTheory.Beal.Edwards.Point → Nat → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_73 (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6666_1_78 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_75 P (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6666_1_79 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_74 P ec21138_6666_1_54

@[reducible] noncomputable def ec21138_6666_1_80 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Form Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ @OAI.NumberTheory.Beal.Edwards.chartZ Real Real.instZero Real.instAdd Real.instSub Real.instNeg Real.instMul ec21138_6666_1_13 ec21138_6666_1_36 (OAI.NumberTheory.Beal.Edwards.X P) (OAI.NumberTheory.Beal.Edwards.Y P) (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6666_1_82 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_74 P ec21138_6666_1_45

@[reducible] noncomputable def ec21138_6666_1_83 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_77 P ec21138_6666_1_26

@[reducible] noncomputable def ec21138_6666_1_85 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_77 P ec21138_6666_1_25

@[reducible] noncomputable def ec21138_6666_1_86 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_74 P ec21138_6666_1_30

@[reducible] noncomputable def ec21138_6666_1_89 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ @OAI.NumberTheory.Beal.Edwards.Form.get Real (ec21138_6666_1_80 P)

@[reducible] noncomputable def ec21138_6666_1_113 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_45 (ec21138_6666_1_69 P)

@[reducible] noncomputable def ec21138_6666_1_114 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_58 (ec21138_6666_1_82 P)

@[reducible] noncomputable def ec21138_6666_1_116 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_58 (ec21138_6666_1_79 P)

@[reducible] noncomputable def ec21138_6666_1_117 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_114 P (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6666_1_118 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_58 (ec21138_6666_1_74 P ec21138_6666_1_26) (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6666_1_119 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_58 (ec21138_6666_1_74 P ec21138_6666_1_49) (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6666_1_120 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_68 P (ec21138_6666_1_83 P)

@[reducible] noncomputable def ec21138_6666_1_121 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_58 (ec21138_6666_1_86 P) (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6666_1_122 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_67 P (ec21138_6666_1_83 P)

@[reducible] noncomputable def ec21138_6666_1_123 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_116 P (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6666_1_125 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_30 (ec21138_6666_1_78 P)

@[reducible] noncomputable def ec21138_6666_1_126 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_52 (ec21138_6666_1_83 P)

@[reducible] noncomputable def ec21138_6666_1_127 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_5 (ec21138_6666_1_125 P)

@[reducible] noncomputable def ec21138_6666_1_128 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_29 (ec21138_6666_1_85 P)

@[reducible] noncomputable def ec21138_6666_1_129 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_58 (ec21138_6666_1_67 P (ec21138_6666_1_79 P)) (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6666_1_130 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_75 P (ec21138_6666_1_83 P)

@[reducible] noncomputable def ec21138_6666_1_131 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_58 (ec21138_6666_1_67 P (ec21138_6666_1_86 P)) (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6666_1_132 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_58 (ec21138_6666_1_67 P (ec21138_6666_1_82 P)) (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6666_1_133 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_54 (ec21138_6666_1_117 P)

@[reducible] noncomputable def ec21138_6666_1_134 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_25 (ec21138_6666_1_118 P)

@[reducible] noncomputable def ec21138_6666_1_135 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_14 (ec21138_6666_1_123 P)

@[reducible] noncomputable def ec21138_6666_1_136 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_46 (ec21138_6666_1_121 P)

@[reducible] noncomputable def ec21138_6666_1_137 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_43 (ec21138_6666_1_119 P)

@[reducible] noncomputable def ec21138_6666_1_138 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_55 (ec21138_6666_1_122 P)

@[reducible] noncomputable def ec21138_6666_1_139 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_23 (ec21138_6666_1_120 P)

@[reducible] noncomputable def ec21138_6666_1_140 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_5 (ec21138_6666_1_136 P)

@[reducible] noncomputable def ec21138_6666_1_141 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_5 (ec21138_6666_1_133 P)

@[reducible] noncomputable def ec21138_6666_1_142 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_5 (ec21138_6666_1_134 P)

@[reducible] noncomputable def ec21138_6666_1_143 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat ec21138_6666_1_48 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (ec21138_6666_1_69 P)

@[reducible] noncomputable def ec21138_6666_1_144 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_116 P (ec21138_6666_1_83 P)

@[reducible] noncomputable def ec21138_6666_1_145 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_114 P (ec21138_6666_1_83 P)

@[reducible] noncomputable def ec21138_6666_1_147 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_64 (ec21138_6666_1_135 P)

@[reducible] noncomputable def ec21138_6666_1_148 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_60 (ec21138_6666_1_137 P)

@[reducible] noncomputable def ec21138_6666_1_149 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_19 (ec21138_6666_1_131 P)

@[reducible] noncomputable def ec21138_6666_1_150 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_41 (ec21138_6666_1_129 P)

@[reducible] noncomputable def ec21138_6666_1_151 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_26 (ec21138_6666_1_132 P)

@[reducible] noncomputable def ec21138_6666_1_152 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_10 (ec21138_6666_1_130 P)

@[reducible] noncomputable def ec21138_6666_1_153 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_64 (ec21138_6666_1_142 P)

@[reducible] noncomputable def ec21138_6666_1_154 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_64 (ec21138_6666_1_140 P)

@[reducible] noncomputable def ec21138_6666_1_155 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_5 (ec21138_6666_1_150 P)

@[reducible] noncomputable def ec21138_6666_1_156 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat ec21138_6666_1_54 (@Nat.instNeZeroSucc ec21138_6666_1_45)))) (ec21138_6666_1_78 P)

@[reducible] noncomputable def ec21138_6666_1_157 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_60 (ec21138_6666_1_149 P)

@[reducible] noncomputable def ec21138_6666_1_158 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 102400) (@instOfNatAtLeastTwo.{0} Real (nat_lit 102400) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 102399) (instOfNatNat (nat_lit 102399))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 102398) (instOfNatNat (nat_lit 102398))))))) (ec21138_6666_1_85 P)

@[reducible] noncomputable def ec21138_6666_1_159 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 80) (@instOfNatAtLeastTwo.{0} Real (nat_lit 80) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 79) (instOfNatNat (nat_lit 79))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 78) (instOfNatNat (nat_lit 78))))))) (ec21138_6666_1_83 P)

@[reducible] noncomputable def ec21138_6666_1_160 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_5 (ec21138_6666_1_156 P)

@[reducible] noncomputable def ec21138_6666_1_161 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_64 (ec21138_6666_1_155 P)

@[reducible] noncomputable def ec21138_6666_1_162 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_53 (ec21138_6666_1_145 P)

@[reducible] noncomputable def ec21138_6666_1_163 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_71 ec21138_6666_1_38 (ec21138_6666_1_144 P)

@[reducible] noncomputable def ec21138_6666_1_164 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 640) (@instOfNatAtLeastTwo.{0} Real (nat_lit 640) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 639) (instOfNatNat (nat_lit 639))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 638) (instOfNatNat (nat_lit 638))))))) (ec21138_6666_1_122 P)

@[reducible] noncomputable def ec21138_6666_1_165 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 35) (@instOfNatAtLeastTwo.{0} Real (nat_lit 35) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 34) (instOfNatNat (nat_lit 34))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 33) (instOfNatNat (nat_lit 33))))))) (ec21138_6666_1_123 P)

@[reducible] noncomputable def ec21138_6666_1_166 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 9) (@instOfNatAtLeastTwo.{0} Real (nat_lit 9) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat ec21138_6666_1_41 (@Nat.instNeZeroSucc ec21138_6666_1_46)))) (ec21138_6666_1_119 P)

@[reducible] noncomputable def ec21138_6666_1_167 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 11) (@instOfNatAtLeastTwo.{0} Real (nat_lit 11) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat ec21138_6666_1_19 (@Nat.instNeZeroSucc ec21138_6666_1_43)))) (ec21138_6666_1_118 P)

@[reducible] noncomputable def ec21138_6666_1_168 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat ec21138_6666_1_45 ec21138_6666_1_57))) (ec21138_6666_1_117 P)

@[reducible] noncomputable def ec21138_6666_1_169 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 7) (@instOfNatAtLeastTwo.{0} Real (nat_lit 7) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat ec21138_6666_1_26 (@Nat.instNeZeroSucc ec21138_6666_1_49)))) (ec21138_6666_1_121 P)

@[reducible] noncomputable def ec21138_6666_1_170 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 128) (@instOfNatAtLeastTwo.{0} Real (nat_lit 128) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 127) (instOfNatNat (nat_lit 127))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 126) (instOfNatNat (nat_lit 126))))))) (ec21138_6666_1_120 P)

@[reducible] noncomputable def ec21138_6666_1_171 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_5 (ec21138_6666_1_168 P)

@[reducible] noncomputable def ec21138_6666_1_172 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_5 (ec21138_6666_1_169 P)

@[reducible] noncomputable def ec21138_6666_1_173 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_5 (ec21138_6666_1_167 P)

@[reducible] noncomputable def ec21138_6666_1_174 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_60 (ec21138_6666_1_166 P)

@[reducible] noncomputable def ec21138_6666_1_175 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_64 (ec21138_6666_1_165 P)

@[reducible] noncomputable def ec21138_6666_1_176 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat ec21138_6666_1_43 (@Nat.instNeZeroSucc ec21138_6666_1_41)))) (ec21138_6666_1_131 P)

@[reducible] noncomputable def ec21138_6666_1_177 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 6) (@instOfNatAtLeastTwo.{0} Real (nat_lit 6) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat ec21138_6666_1_49 (@Nat.instNeZeroSucc ec21138_6666_1_30)))) (ec21138_6666_1_132 P)

@[reducible] noncomputable def ec21138_6666_1_178 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 8) (@instOfNatAtLeastTwo.{0} Real (nat_lit 8) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat ec21138_6666_1_46 (@Nat.instNeZeroSucc ec21138_6666_1_26)))) (ec21138_6666_1_129 P)

@[reducible] noncomputable def ec21138_6666_1_179 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 5120) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5120) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 5119) (instOfNatNat (nat_lit 5119))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 5118) (instOfNatNat (nat_lit 5118))))))) (ec21138_6666_1_130 P)

@[reducible] noncomputable def ec21138_6666_1_180 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_64 (ec21138_6666_1_172 P)

@[reducible] noncomputable def ec21138_6666_1_181 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_64 (ec21138_6666_1_173 P)

@[reducible] noncomputable def ec21138_6666_1_182 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_5 (ec21138_6666_1_178 P)

@[reducible] noncomputable def ec21138_6666_1_183 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_60 (ec21138_6666_1_176 P)

@[reducible] noncomputable def ec21138_6666_1_184 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_64 (ec21138_6666_1_182 P)

@[reducible] noncomputable def ec21138_6666_1_185 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 2016) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2016) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2015) (instOfNatNat (nat_lit 2015))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2014) (instOfNatNat (nat_lit 2014))))))) (ec21138_6666_1_145 P)

@[reducible] noncomputable def ec21138_6666_1_186 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_72 (@OfNat.ofNat.{0} Real (nat_lit 11264) (@instOfNatAtLeastTwo.{0} Real (nat_lit 11264) ec21138_6666_1_66 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 11263) (instOfNatNat (nat_lit 11263))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 11262) (instOfNatNat (nat_lit 11262))))))) (ec21138_6666_1_144 P)

@[reducible] noncomputable def ec21138_6666_1_187 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_147 P (ec21138_6666_1_126 P)

@[reducible] noncomputable def ec21138_6666_1_188 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_154 P (ec21138_6666_1_139 P)

@[reducible] noncomputable def ec21138_6666_1_189 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_161 P (ec21138_6666_1_138 P)

@[reducible] noncomputable def ec21138_6666_1_190 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_157 P (ec21138_6666_1_152 P)

@[reducible] noncomputable def ec21138_6666_1_191 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_148 P (ec21138_6666_1_162 P)

@[reducible] noncomputable def ec21138_6666_1_192 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_153 P (ec21138_6666_1_163 P)

@[reducible] noncomputable def ec21138_6666_1_193 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_64 (ec21138_6666_1_192 P)

@[reducible] noncomputable def ec21138_6666_1_194 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_175 P (ec21138_6666_1_159 P)

@[reducible] noncomputable def ec21138_6666_1_220 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_180 P (ec21138_6666_1_170 P)

@[reducible] noncomputable def ec21138_6666_1_221 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_184 P (ec21138_6666_1_164 P)

@[reducible] noncomputable def ec21138_6666_1_223 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_183 P (ec21138_6666_1_179 P)

@[reducible] noncomputable def ec21138_6666_1_226 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_193 P (ec21138_6666_1_128 P)

@[reducible] noncomputable def ec21138_6666_1_227 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_174 P (ec21138_6666_1_185 P)

@[reducible] noncomputable def ec21138_6666_1_228 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_181 P (ec21138_6666_1_186 P)

@[reducible] noncomputable def ec21138_6666_1_229 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_64 (ec21138_6666_1_228 P)

@[reducible] noncomputable def ec21138_6666_1_238 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6666_1_229 P (ec21138_6666_1_158 P)

@[reducible] noncomputable def ec21138_6743_1_1 :
    NonAssocSemiring.{0} Real :=
  @Semiring.toNonAssocSemiring.{0} Real Real.semiring

@[reducible] noncomputable def ec21138_6743_1_8 :
    Real → Real :=
  @Neg.neg.{0} Real Real.instNeg

@[reducible] noncomputable def ec21138_6743_1_9 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec21138_6743_1_11 :
    OAI.NumberTheory.Beal.Edwards.Point → List.{0} Real → List.{0} Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ @List.cons.{0} Real (OAI.NumberTheory.Beal.Edwards.Point.v P)

@[reducible] noncomputable def ec21138_6743_1_12 :
    OAI.NumberTheory.Beal.Edwards.Point → List.{0} Real → List.{0} Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ @List.cons.{0} Real (OAI.NumberTheory.Beal.Edwards.Point.u P)

@[reducible] noncomputable def ec21138_6743_1_16 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Form Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polar P (OAI.NumberTheory.Beal.Edwards.WY P)

@[reducible] noncomputable def ec21138_6743_1_19 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 48) (instOfNatNat (nat_lit 48))

@[reducible] noncomputable def ec21138_6743_1_20 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3456) (instOfNatNat (nat_lit 3456))

@[reducible] noncomputable def ec21138_6743_1_21 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 98496) (instOfNatNat (nat_lit 98496))

@[reducible] noncomputable def ec21138_6743_1_23 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec21138_6743_1_24 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 136) (instOfNatNat (nat_lit 136))

@[reducible] noncomputable def ec21138_6743_1_28 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 280) (instOfNatNat (nat_lit 280))

@[reducible] noncomputable def ec21138_6743_1_30 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 11) (instOfNatNat (nat_lit 11))

@[reducible] noncomputable def ec21138_6743_1_31 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec21138_6743_1_36 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 88) (instOfNatNat (nat_lit 88))

@[reducible] noncomputable def ec21138_6743_1_38 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec21138_6743_1_39 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 432) (instOfNatNat (nat_lit 432))

@[reducible] noncomputable def ec21138_6743_1_40 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec21138_6743_1_43 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3312) (instOfNatNat (nat_lit 3312))

@[reducible] noncomputable def ec21138_6743_1_44 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 20736) (instOfNatNat (nat_lit 20736))

@[reducible] noncomputable def ec21138_6743_1_45 :
    SMul.{0, 0} Nat Real :=
  @NSMul.toSMul.{0} Real (@AddMonoid.toNSMul.{0} Real Real.instAddMonoid)

@[reducible] noncomputable def ec21138_6743_1_48 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1232) (instOfNatNat (nat_lit 1232))

@[reducible] noncomputable def ec21138_6743_1_49 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 196) (instOfNatNat (nat_lit 196))

@[reducible] noncomputable def ec21138_6743_1_56 :
    Pow.{0, 0} Real Nat :=
  @NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)

@[reducible] noncomputable def ec21138_6743_1_57 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 144) (instOfNatNat (nat_lit 144))

@[reducible] noncomputable def ec21138_6743_1_58 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12))

@[reducible] noncomputable def ec21138_6743_1_59 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))

@[reducible] noncomputable def ec21138_6743_1_61 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec21138_6743_1_62 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))

@[reducible] noncomputable def ec21138_6743_1_63 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6992) (instOfNatNat (nat_lit 6992))

@[reducible] noncomputable def ec21138_6743_1_67 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec21138_6743_1_68 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 380) (instOfNatNat (nat_lit 380))

@[reducible] noncomputable def ec21138_6743_1_70 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 52) (instOfNatNat (nat_lit 52))

@[reducible] noncomputable def ec21138_6743_1_74 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec21138_6743_1_76 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ @OAI.NumberTheory.Beal.Edwards.Form.get Real (ec21138_6743_1_16 P)

@[reducible] noncomputable def ec21138_6743_1_79 :
    (x : Nat) → OfNat.{0} (Fin ec21138_6743_1_61) x → Fin ec21138_6743_1_61 :=
  @OfNat.ofNat.{0} (Fin ec21138_6743_1_61)

@[reducible] noncomputable def ec21138_6743_1_81 :
    Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)

@[reducible] noncomputable def ec21138_6743_1_83 :
    Real → Real → Real :=
  ec21138_6743_1_9 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec21138_6743_1_85 :
    Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec21138_6743_1_87 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_83 (OAI.NumberTheory.Beal.Edwards.X P)

@[reducible] noncomputable def ec21138_6743_1_88 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real ec21138_6743_1_1))

@[reducible] noncomputable def ec21138_6743_1_89 :
    Nat → Real → Real :=
  @HSMul.hSMul.{0, 0, 0} Nat Real Real (@instHSMul.{0, 0} Nat Real ec21138_6743_1_45)

@[reducible] noncomputable def ec21138_6743_1_90 :
    {i : Nat} → OfNat.{0} (Fin ec21138_6743_1_61) i :=
  @Fin.instOfNat ec21138_6743_1_61 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))

@[reducible] noncomputable def ec21138_6743_1_91 :
    Real → Real → Real :=
  ec21138_6743_1_9 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} Real ec21138_6743_1_1))))

@[reducible] noncomputable def ec21138_6743_1_92 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@NPow.ofPow.{0} Real ec21138_6743_1_56)))

@[reducible] noncomputable def ec21138_6743_1_93 :
    OAI.NumberTheory.Beal.Edwards.Point → Nat → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_92 (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6743_1_96 :
    OAI.NumberTheory.Beal.Edwards.Point → Nat → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_92 (OAI.NumberTheory.Beal.Edwards.Y P)

@[reducible] noncomputable def ec21138_6743_1_97 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Form Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ @OAI.NumberTheory.Beal.Edwards.chartY Real Real.instAdd Real.instSub Real.instNeg Real.instMul ec21138_6743_1_56 ec21138_6743_1_45 (OAI.NumberTheory.Beal.Edwards.X P) (OAI.NumberTheory.Beal.Edwards.Y P) (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6743_1_98 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_93 P ec21138_6743_1_62

@[reducible] noncomputable def ec21138_6743_1_99 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_93 P (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19)))

@[reducible] noncomputable def ec21138_6743_1_100 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_93 P ec21138_6743_1_61

@[reducible] noncomputable def ec21138_6743_1_101 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_93 P ec21138_6743_1_31

@[reducible] noncomputable def ec21138_6743_1_103 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_93 P (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))

@[reducible] noncomputable def ec21138_6743_1_104 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_93 P ec21138_6743_1_67

@[reducible] noncomputable def ec21138_6743_1_106 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_93 P (@OfNat.ofNat.{0} Nat (nat_lit 13) (instOfNatNat (nat_lit 13)))

@[reducible] noncomputable def ec21138_6743_1_107 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_96 P ec21138_6743_1_59

@[reducible] noncomputable def ec21138_6743_1_108 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_93 P ec21138_6743_1_23

@[reducible] noncomputable def ec21138_6743_1_109 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_96 P ec21138_6743_1_74

@[reducible] noncomputable def ec21138_6743_1_110 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_93 P ec21138_6743_1_74

@[reducible] noncomputable def ec21138_6743_1_111 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_93 P ec21138_6743_1_40

@[reducible] noncomputable def ec21138_6743_1_112 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_96 P ec21138_6743_1_31

@[reducible] noncomputable def ec21138_6743_1_113 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_93 P ec21138_6743_1_59

@[reducible] noncomputable def ec21138_6743_1_114 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Slot → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ @OAI.NumberTheory.Beal.Edwards.Form.get Real (ec21138_6743_1_97 P)

@[reducible] noncomputable def ec21138_6743_1_147 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_83 (ec21138_6743_1_109 P)

@[reducible] noncomputable def ec21138_6743_1_148 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_83 (ec21138_6743_1_112 P)

@[reducible] noncomputable def ec21138_6743_1_149 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_83 (ec21138_6743_1_107 P)

@[reducible] noncomputable def ec21138_6743_1_150 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_87 P (ec21138_6743_1_93 P (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))

@[reducible] noncomputable def ec21138_6743_1_151 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_87 P (ec21138_6743_1_107 P)

@[reducible] noncomputable def ec21138_6743_1_152 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_87 P (ec21138_6743_1_93 P ec21138_6743_1_58)

@[reducible] noncomputable def ec21138_6743_1_153 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_87 P (ec21138_6743_1_113 P)

@[reducible] noncomputable def ec21138_6743_1_154 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_87 P (ec21138_6743_1_101 P)

@[reducible] noncomputable def ec21138_6743_1_155 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_149 P (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6743_1_159 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_83 (ec21138_6743_1_87 P (ec21138_6743_1_109 P))

@[reducible] noncomputable def ec21138_6743_1_160 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_83 (ec21138_6743_1_87 P (ec21138_6743_1_112 P))

@[reducible] noncomputable def ec21138_6743_1_161 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_62 (ec21138_6743_1_108 P)

@[reducible] noncomputable def ec21138_6743_1_162 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_57 (ec21138_6743_1_112 P)

@[reducible] noncomputable def ec21138_6743_1_163 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_159 P (OAI.NumberTheory.Beal.Edwards.Z P)

@[reducible] noncomputable def ec21138_6743_1_164 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_8 (ec21138_6743_1_162 P)

@[reducible] noncomputable def ec21138_6743_1_165 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_44 (ec21138_6743_1_151 P)

@[reducible] noncomputable def ec21138_6743_1_166 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_20 (ec21138_6743_1_155 P)

@[reducible] noncomputable def ec21138_6743_1_167 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_164 P)

@[reducible] noncomputable def ec21138_6743_1_168 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_8 (ec21138_6743_1_165 P)

@[reducible] noncomputable def ec21138_6743_1_169 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_147 P (ec21138_6743_1_104 P)

@[reducible] noncomputable def ec21138_6743_1_170 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_147 P (ec21138_6743_1_93 P ec21138_6743_1_30)

@[reducible] noncomputable def ec21138_6743_1_171 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_147 P (ec21138_6743_1_93 P (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))

@[reducible] noncomputable def ec21138_6743_1_172 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_148 P (ec21138_6743_1_110 P)

@[reducible] noncomputable def ec21138_6743_1_173 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_148 P (ec21138_6743_1_101 P)

@[reducible] noncomputable def ec21138_6743_1_174 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_147 P (ec21138_6743_1_93 P (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))

@[reducible] noncomputable def ec21138_6743_1_175 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_149 P (ec21138_6743_1_111 P)

@[reducible] noncomputable def ec21138_6743_1_176 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_147 P (ec21138_6743_1_100 P)

@[reducible] noncomputable def ec21138_6743_1_177 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_148 P (ec21138_6743_1_113 P)

@[reducible] noncomputable def ec21138_6743_1_179 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_166 P)

@[reducible] noncomputable def ec21138_6743_1_180 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_58 (ec21138_6743_1_163 P)

@[reducible] noncomputable def ec21138_6743_1_181 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_168 P)

@[reducible] noncomputable def ec21138_6743_1_182 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_8 (ec21138_6743_1_180 P)

@[reducible] noncomputable def ec21138_6743_1_183 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_159 P (ec21138_6743_1_111 P)

@[reducible] noncomputable def ec21138_6743_1_184 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_160 P (ec21138_6743_1_104 P)

@[reducible] noncomputable def ec21138_6743_1_185 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_160 P (ec21138_6743_1_100 P)

@[reducible] noncomputable def ec21138_6743_1_186 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_159 P (ec21138_6743_1_98 P)

@[reducible] noncomputable def ec21138_6743_1_187 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_159 P (ec21138_6743_1_108 P)

@[reducible] noncomputable def ec21138_6743_1_188 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 144) (@instOfNatAtLeastTwo.{0} Real (nat_lit 144) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 143) (instOfNatNat (nat_lit 143))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 142) (instOfNatNat (nat_lit 142))))))) (ec21138_6743_1_112 P)

@[reducible] noncomputable def ec21138_6743_1_189 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 7) (@instOfNatAtLeastTwo.{0} Real (nat_lit 7) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat ec21138_6743_1_31 (@Nat.instNeZeroSucc ec21138_6743_1_67)))) (ec21138_6743_1_108 P)

@[reducible] noncomputable def ec21138_6743_1_190 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_8 (ec21138_6743_1_188 P)

@[reducible] noncomputable def ec21138_6743_1_191 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_182 P)

@[reducible] noncomputable def ec21138_6743_1_192 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_68 (ec21138_6743_1_171 P)

@[reducible] noncomputable def ec21138_6743_1_193 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_40 (ec21138_6743_1_176 P)

@[reducible] noncomputable def ec21138_6743_1_194 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_63 (ec21138_6743_1_177 P)

@[reducible] noncomputable def ec21138_6743_1_195 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_19 (ec21138_6743_1_172 P)

@[reducible] noncomputable def ec21138_6743_1_196 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_21 (ec21138_6743_1_175 P)

@[reducible] noncomputable def ec21138_6743_1_197 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_36 (ec21138_6743_1_174 P)

@[reducible] noncomputable def ec21138_6743_1_198 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_49 (ec21138_6743_1_169 P)

@[reducible] noncomputable def ec21138_6743_1_199 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_48 (ec21138_6743_1_173 P)

@[reducible] noncomputable def ec21138_6743_1_200 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_38 (ec21138_6743_1_170 P)

@[reducible] noncomputable def ec21138_6743_1_201 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_8 (ec21138_6743_1_195 P)

@[reducible] noncomputable def ec21138_6743_1_202 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_8 (ec21138_6743_1_196 P)

@[reducible] noncomputable def ec21138_6743_1_203 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 3456) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3456) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3455) (instOfNatNat (nat_lit 3455))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3454) (instOfNatNat (nat_lit 3454))))))) (ec21138_6743_1_155 P)

@[reducible] noncomputable def ec21138_6743_1_204 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 20736) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20736) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 20735) (instOfNatNat (nat_lit 20735))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 20734) (instOfNatNat (nat_lit 20734))))))) (ec21138_6743_1_151 P)

@[reducible] noncomputable def ec21138_6743_1_205 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_190 P)

@[reducible] noncomputable def ec21138_6743_1_206 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_193 P)

@[reducible] noncomputable def ec21138_6743_1_207 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_8 (ec21138_6743_1_204 P)

@[reducible] noncomputable def ec21138_6743_1_208 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_70 (ec21138_6743_1_183 P)

@[reducible] noncomputable def ec21138_6743_1_209 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_43 (ec21138_6743_1_184 P)

@[reducible] noncomputable def ec21138_6743_1_210 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_28 (ec21138_6743_1_187 P)

@[reducible] noncomputable def ec21138_6743_1_211 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_24 (ec21138_6743_1_186 P)

@[reducible] noncomputable def ec21138_6743_1_212 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_89 ec21138_6743_1_39 (ec21138_6743_1_185 P)

@[reducible] noncomputable def ec21138_6743_1_213 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_202 P)

@[reducible] noncomputable def ec21138_6743_1_214 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_201 P)

@[reducible] noncomputable def ec21138_6743_1_215 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_203 P)

@[reducible] noncomputable def ec21138_6743_1_216 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 12) (@instOfNatAtLeastTwo.{0} Real (nat_lit 12) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat ec21138_6743_1_30 (@Nat.instNeZeroSucc ec21138_6743_1_23)))) (ec21138_6743_1_163 P)

@[reducible] noncomputable def ec21138_6743_1_217 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_207 P)

@[reducible] noncomputable def ec21138_6743_1_218 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_212 P)

@[reducible] noncomputable def ec21138_6743_1_219 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_208 P)

@[reducible] noncomputable def ec21138_6743_1_220 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_8 (ec21138_6743_1_216 P)

@[reducible] noncomputable def ec21138_6743_1_221 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_220 P)

@[reducible] noncomputable def ec21138_6743_1_222 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 196) (@instOfNatAtLeastTwo.{0} Real (nat_lit 196) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 195) (instOfNatNat (nat_lit 195))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 194) (instOfNatNat (nat_lit 194))))))) (ec21138_6743_1_169 P)

@[reducible] noncomputable def ec21138_6743_1_223 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 48) (@instOfNatAtLeastTwo.{0} Real (nat_lit 48) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 47) (instOfNatNat (nat_lit 47))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 46) (instOfNatNat (nat_lit 46))))))) (ec21138_6743_1_172 P)

@[reducible] noncomputable def ec21138_6743_1_224 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 200) (@instOfNatAtLeastTwo.{0} Real (nat_lit 200) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 199) (instOfNatNat (nat_lit 199))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 198) (instOfNatNat (nat_lit 198))))))) (ec21138_6743_1_170 P)

@[reducible] noncomputable def ec21138_6743_1_225 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 6992) (@instOfNatAtLeastTwo.{0} Real (nat_lit 6992) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 6991) (instOfNatNat (nat_lit 6991))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 6990) (instOfNatNat (nat_lit 6990))))))) (ec21138_6743_1_177 P)

@[reducible] noncomputable def ec21138_6743_1_226 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378))))))) (ec21138_6743_1_171 P)

@[reducible] noncomputable def ec21138_6743_1_227 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat ec21138_6743_1_74 (@Nat.instNeZeroSucc ec21138_6743_1_61)))) (ec21138_6743_1_176 P)

@[reducible] noncomputable def ec21138_6743_1_228 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 1232) (@instOfNatAtLeastTwo.{0} Real (nat_lit 1232) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1231) (instOfNatNat (nat_lit 1231))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1230) (instOfNatNat (nat_lit 1230))))))) (ec21138_6743_1_173 P)

@[reducible] noncomputable def ec21138_6743_1_229 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 98496) (@instOfNatAtLeastTwo.{0} Real (nat_lit 98496) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 98495) (instOfNatNat (nat_lit 98495))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98494) (instOfNatNat (nat_lit 98494))))))) (ec21138_6743_1_175 P)

@[reducible] noncomputable def ec21138_6743_1_230 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 88) (@instOfNatAtLeastTwo.{0} Real (nat_lit 88) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 87) (instOfNatNat (nat_lit 87))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 86) (instOfNatNat (nat_lit 86))))))) (ec21138_6743_1_174 P)

@[reducible] noncomputable def ec21138_6743_1_231 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_8 (ec21138_6743_1_223 P)

@[reducible] noncomputable def ec21138_6743_1_232 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_8 (ec21138_6743_1_229 P)

@[reducible] noncomputable def ec21138_6743_1_233 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_191 P (ec21138_6743_1_154 P)

@[reducible] noncomputable def ec21138_6743_1_234 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_206 P (ec21138_6743_1_98 P)

@[reducible] noncomputable def ec21138_6743_1_235 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_227 P)

@[reducible] noncomputable def ec21138_6743_1_236 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 432) (@instOfNatAtLeastTwo.{0} Real (nat_lit 432) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 431) (instOfNatNat (nat_lit 431))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 430) (instOfNatNat (nat_lit 430))))))) (ec21138_6743_1_185 P)

@[reducible] noncomputable def ec21138_6743_1_237 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 3312) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3312) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3311) (instOfNatNat (nat_lit 3311))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3310) (instOfNatNat (nat_lit 3310))))))) (ec21138_6743_1_184 P)

@[reducible] noncomputable def ec21138_6743_1_238 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 280) (@instOfNatAtLeastTwo.{0} Real (nat_lit 280) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 279) (instOfNatNat (nat_lit 279))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 278) (instOfNatNat (nat_lit 278))))))) (ec21138_6743_1_187 P)

@[reducible] noncomputable def ec21138_6743_1_239 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 52) (@instOfNatAtLeastTwo.{0} Real (nat_lit 52) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 51) (instOfNatNat (nat_lit 51))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 50) (instOfNatNat (nat_lit 50))))))) (ec21138_6743_1_183 P)

@[reducible] noncomputable def ec21138_6743_1_240 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_91 (@OfNat.ofNat.{0} Real (nat_lit 136) (@instOfNatAtLeastTwo.{0} Real (nat_lit 136) ec21138_6743_1_88 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 135) (instOfNatNat (nat_lit 135))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 134) (instOfNatNat (nat_lit 134))))))) (ec21138_6743_1_186 P)

@[reducible] noncomputable def ec21138_6743_1_241 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_231 P)

@[reducible] noncomputable def ec21138_6743_1_242 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_232 P)

@[reducible] noncomputable def ec21138_6743_1_243 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_239 P)

@[reducible] noncomputable def ec21138_6743_1_244 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_236 P)

@[reducible] noncomputable def ec21138_6743_1_245 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_219 P (ec21138_6743_1_153 P)

@[reducible] noncomputable def ec21138_6743_1_246 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_167 P (ec21138_6743_1_198 P)

@[reducible] noncomputable def ec21138_6743_1_247 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_235 P (ec21138_6743_1_98 P)

@[reducible] noncomputable def ec21138_6743_1_248 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_221 P (ec21138_6743_1_154 P)

@[reducible] noncomputable def ec21138_6743_1_249 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_179 P (ec21138_6743_1_199 P)

@[reducible] noncomputable def ec21138_6743_1_250 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_246 P)

@[reducible] noncomputable def ec21138_6743_1_251 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_249 P)

@[reducible] noncomputable def ec21138_6743_1_252 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_181 P (ec21138_6743_1_209 P)

@[reducible] noncomputable def ec21138_6743_1_253 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_243 P (ec21138_6743_1_153 P)

@[reducible] noncomputable def ec21138_6743_1_254 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_252 P)

@[reducible] noncomputable def ec21138_6743_1_255 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_214 P (ec21138_6743_1_197 P)

@[reducible] noncomputable def ec21138_6743_1_256 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_213 P (ec21138_6743_1_194 P)

@[reducible] noncomputable def ec21138_6743_1_257 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_255 P)

@[reducible] noncomputable def ec21138_6743_1_258 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_256 P)

@[reducible] noncomputable def ec21138_6743_1_259 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_218 P (ec21138_6743_1_211 P)

@[reducible] noncomputable def ec21138_6743_1_260 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_250 P (ec21138_6743_1_161 P)

@[reducible] noncomputable def ec21138_6743_1_261 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_205 P (ec21138_6743_1_222 P)

@[reducible] noncomputable def ec21138_6743_1_262 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_259 P)

@[reducible] noncomputable def ec21138_6743_1_268 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_215 P (ec21138_6743_1_228 P)

@[reducible] noncomputable def ec21138_6743_1_269 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_261 P)

@[reducible] noncomputable def ec21138_6743_1_270 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_257 P (ec21138_6743_1_106 P)

@[reducible] noncomputable def ec21138_6743_1_271 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_268 P)

@[reducible] noncomputable def ec21138_6743_1_272 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_217 P (ec21138_6743_1_237 P)

@[reducible] noncomputable def ec21138_6743_1_273 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_272 P)

@[reducible] noncomputable def ec21138_6743_1_274 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_242 P (ec21138_6743_1_225 P)

@[reducible] noncomputable def ec21138_6743_1_275 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_241 P (ec21138_6743_1_230 P)

@[reducible] noncomputable def ec21138_6743_1_276 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_251 P (ec21138_6743_1_200 P)

@[reducible] noncomputable def ec21138_6743_1_277 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_262 P (ec21138_6743_1_152 P)

@[reducible] noncomputable def ec21138_6743_1_278 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_275 P)

@[reducible] noncomputable def ec21138_6743_1_279 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_274 P)

@[reducible] noncomputable def ec21138_6743_1_280 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_276 P)

@[reducible] noncomputable def ec21138_6743_1_281 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_244 P (ec21138_6743_1_240 P)

@[reducible] noncomputable def ec21138_6743_1_319 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_281 P)

@[reducible] noncomputable def ec21138_6743_1_320 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_254 P (ec21138_6743_1_210 P)

@[reducible] noncomputable def ec21138_6743_1_321 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_258 P (ec21138_6743_1_192 P)

@[reducible] noncomputable def ec21138_6743_1_322 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_278 P (ec21138_6743_1_106 P)

@[reducible] noncomputable def ec21138_6743_1_323 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_320 P)

@[reducible] noncomputable def ec21138_6743_1_324 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_280 P (ec21138_6743_1_103 P)

@[reducible] noncomputable def ec21138_6743_1_325 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_321 P)

@[reducible] noncomputable def ec21138_6743_1_326 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_269 P (ec21138_6743_1_189 P)

@[reducible] noncomputable def ec21138_6743_1_337 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_319 P (ec21138_6743_1_152 P)

@[reducible] noncomputable def ec21138_6743_1_338 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_325 P (ec21138_6743_1_99 P)

@[reducible] noncomputable def ec21138_6743_1_339 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_323 P (ec21138_6743_1_150 P)

@[reducible] noncomputable def ec21138_6743_1_340 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_271 P (ec21138_6743_1_224 P)

@[reducible] noncomputable def ec21138_6743_1_341 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_81 (ec21138_6743_1_340 P)

@[reducible] noncomputable def ec21138_6743_1_342 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_273 P (ec21138_6743_1_238 P)

@[reducible] noncomputable def ec21138_6743_1_343 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_279 P (ec21138_6743_1_226 P)

@[reducible] noncomputable def ec21138_6743_1_345 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_342 P)

@[reducible] noncomputable def ec21138_6743_1_348 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_341 P (ec21138_6743_1_103 P)

@[reducible] noncomputable def ec21138_6743_1_349 :
    OAI.NumberTheory.Beal.Edwards.Point → Real → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_85 (ec21138_6743_1_343 P)

@[reducible] noncomputable def ec21138_6743_1_350 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_349 P (ec21138_6743_1_99 P)

@[reducible] noncomputable def ec21138_6743_1_351 :
    OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_6743_1_345 P (ec21138_6743_1_150 P)

@[reducible] noncomputable def ec21138_7043_1_0 :
    NonAssocSemiring.{0} Real :=
  @Semiring.toNonAssocSemiring.{0} Real Real.semiring

@[reducible] noncomputable def ec21138_7043_1_1 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff5 P Q

@[reducible] noncomputable def ec21138_7043_1_2 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff1 Q P

@[reducible] noncomputable def ec21138_7043_1_3 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff5 Q P

@[reducible] noncomputable def ec21138_7043_1_4 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff6 P Q

@[reducible] noncomputable def ec21138_7043_1_5 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff1 P Q

@[reducible] noncomputable def ec21138_7043_1_6 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff3 Q P

@[reducible] noncomputable def ec21138_7043_1_7 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff4 Q P

@[reducible] noncomputable def ec21138_7043_1_8 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff2 Q P

@[reducible] noncomputable def ec21138_7043_1_10 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff2 P Q

@[reducible] noncomputable def ec21138_7043_1_11 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff4 P Q

@[reducible] noncomputable def ec21138_7043_1_12 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff3 P Q

@[reducible] noncomputable def ec21138_7043_1_13 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec21138_7043_1_55 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real ec21138_7043_1_0))

@[reducible] noncomputable def ec21138_7043_1_59 :
    Real → Real → Real :=
  ec21138_7043_1_13 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} Real ec21138_7043_1_0))))

@[reducible] noncomputable def ec21138_7043_1_141 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_7043_1_59 (@OfNat.ofNat.{0} Real (nat_lit 30) (@instOfNatAtLeastTwo.{0} Real (nat_lit 30) ec21138_7043_1_55 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 29) (instOfNatNat (nat_lit 29))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 28) (instOfNatNat (nat_lit 28))))))) (ec21138_7043_1_4 P Q)

@[reducible] noncomputable def ec21138_7043_1g1_0 :
    NonAssocSemiring.{0} Real :=
  @Semiring.toNonAssocSemiring.{0} Real Real.semiring

@[reducible] noncomputable def ec21138_7043_1g1_1 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff5 P Q

@[reducible] noncomputable def ec21138_7043_1g1_2 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff1 Q P

@[reducible] noncomputable def ec21138_7043_1g1_3 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff5 Q P

@[reducible] noncomputable def ec21138_7043_1g1_4 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff6 P Q

@[reducible] noncomputable def ec21138_7043_1g1_5 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff1 P Q

@[reducible] noncomputable def ec21138_7043_1g1_6 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff3 Q P

@[reducible] noncomputable def ec21138_7043_1g1_7 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff4 Q P

@[reducible] noncomputable def ec21138_7043_1g1_9 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff2 Q P

@[reducible] noncomputable def ec21138_7043_1g1_11 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff2 P Q

@[reducible] noncomputable def ec21138_7043_1g1_12 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff4 P Q

@[reducible] noncomputable def ec21138_7043_1g1_13 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ OAI.NumberTheory.Beal.Edwards.polarCoeff3 P Q

@[reducible] noncomputable def ec21138_7043_1g1_16 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec21138_7043_1g1_59 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real ec21138_7043_1g1_0))

@[reducible] noncomputable def ec21138_7043_1g1_61 :
    Real → Real → Real :=
  ec21138_7043_1g1_16 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} Real ec21138_7043_1g1_0))))

@[reducible] noncomputable def ec21138_7043_1g1_146 :
    OAI.NumberTheory.Beal.Edwards.Point → OAI.NumberTheory.Beal.Edwards.Point → Real :=
  fun (P Q : OAI.NumberTheory.Beal.Edwards.Point) ↦ ec21138_7043_1g1_61 (@OfNat.ofNat.{0} Real (nat_lit 30) (@instOfNatAtLeastTwo.{0} Real (nat_lit 30) ec21138_7043_1g1_59 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 29) (instOfNatNat (nat_lit 29))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 28) (instOfNatNat (nat_lit 28))))))) (ec21138_7043_1g1_4 P Q)

end
end OAI.NumberTheory.Beal.Edwards
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Bounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds over the reals (see Form for context/credits)

First, uniform bounds on the forms in terms of the Euclidean norm. For some
idea of how the positivity certificates in `angular` were obtained, put

  d = (u² + v²)², t = uv(u²+uv-v²).

Several key forms are homogeneous polynomials in d and t. Consequently they
can be bounded by univariate methods, with t/d in [-3/19,9/22].
The certificates use expansion in the Bernstein basis there (or on one of
the subintervals cut out by 1/5), after removing some even-powered factors.
For example: Z = -1728 t (d² - td - t²), so one can factor (d-3t)² out of
320 d³ + Z and expand the remaining degree-one polynomial in the basis
{19t + 3d, 9d - 22t}.
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards
noncomputable section

def dot (P Q : Point) : ℝ := P.u * Q.u + P.v * Q.v

/-- Squared norm -/
def N (P : Point) : ℝ := dot P P

def quarterTurn (P : Point) : Point := ⟨-P.v, P.u⟩

structure Angular (P : Point) : Prop where
  z_le : |Z P| ≤ 320 * N P ^ 6
  y_le : |Y P| ≤ 20736 * N P ^ 10
  lower : 256 * N P ^ 6 ≤ -Z P ∨ 10000 * N P ^ 10 ≤ -Y P
  b_le : polarCoeff1 P (quarterTurn P) ^ 2 ≤ (144 * N P ^ 6)^2
  c_le : (6 * polarCoeff2 P (quarterTurn P)) ^ 2 ≤ Z P ^ 2

end
end OAI.NumberTheory.Beal.Edwards
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Spec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Specification of the descent and finite verification

See Form for context/credits.

The equation is written z⁵ + y³ + u⁴ = 0 with integer z,y.
We arrange a height bound of 2^270 via cyclic inequalities.

* `Bad` is the primitive solution predicate after this preliminary step.
* The descent with binary forms reduces `Bad` to `Obstruction`, a predicate that uses
  only small search ranges and integer arithmetic.
* The finite search verification will show that `Obstruction` is impossible.
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards

def height (zy : ℤ × ℤ) : ℕ := max (zy.1.natAbs ^ 5) (zy.2.natAbs ^ 3)

structure Bad (z y : ℤ) : Prop where
  nonzeroZ : z ≠ 0
  nonzeroY : y ≠ 0
  primitive : z.gcd y = 1
  height_le : height (z, y) ≤ 2^270
  equation : ∃ u : ℕ, 0 < u ∧ z^5 + y^3 + (u:ℤ)^4 = 0

/-- Properties needed in the last step of the search: reducedness and a
representation of a target solution. -/
structure Last (v : Form ℤ) : Prop where
  small1 : height (v.eval 1 0) ≤ 16 * height (v.eval 0 1)
  small2 : height (v.eval 0 1) ≤ 16 * height (v.eval 1 1)
  small3 : height (v.eval 0 1) ≤ 16 * height (v.eval (-1) 1)
  represents : ∃ m : ℤ, ∃ n : ℕ, m.natAbs ≤ 25 ∧ n ≤ 15 ∧ m.gcd n = 1 ∧
    Bad (v.eval m n).1 (v.eval m n).2

/-- Here x,y,z are the *new* (reduced) invariants, not those in the target solution. -/
structure Obstruction (v : Form ℤ) (x y z : ℤ) : Prop where
  nonzero : z ≠ 0 ∨ y ≠ 0
  syzygy : z^5 + y^3 + x^2 = 0
  nonneg : 0 ≤ x
  boundZ : z.natAbs ≤ 768
  boundY : y.natAbs ≤ 90000
  boundB : 2 * v.a1.natAbs ≤ 600 + z.natAbs
  boundC : v.a2.natAbs ≤ v.a1.natAbs + 2 * z.natAbs
  hessian : y = z * v.a2 - v.a1^2
  jacobian : 2*x = z * (z * v.a3 - v.a1 * v.a2) - 2 * v.a1 * y
  transvectant : z * v.a4 - 4 * v.a1 * v.a3 + 3 * v.a2^2 = 0
  recoverZ : v.scale z = (chartZ x y z).shear v.a1
  recoverY : v.scale (2*y) =
    ((chartY x y z).scale 2).shear (z * v.a3 - v.a1 * v.a2)
  last : Last v

end OAI.NumberTheory.Beal.Edwards
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Descent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent to a small obstruction (see Form for context/credits)

* Call a frame (P,Q) in the physical real plane "good" if its determinant
  is ±1, the binary form Z is integral in this frame (with our polar
  convention), and some point of its lattice (with coprime coordinates)
  gives a target solution under (Z,Y).
* A target solution lifts to a physical point P, and our formulas with
  rotated gradients allow us to embed P into a good frame.
* Reduce (shorten) this frame preserving goodness.
* The reduced frame gives an obstruction in the sense of Spec.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards

noncomputable section

/-- Frame goodness. -/
structure Good (P Q : Point) : Prop where
  det_sq : det P Q ^ 2 = 1
  integral : ∃ v : Form ℤ, v.map Int.cast = polar P Q
  hit : ∃ m n z y : ℤ, IsCoprime m n ∧ Bad z y ∧
    Z (add (dil m P) (dil n Q)) = z ∧ Y (add (dil m P) (dil n Q)) = y

end

end OAI.NumberTheory.Beal.Edwards
end

section
-- module Solutions.OAIQ852BL.Beal_IntegerDifference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Raw signed integers for kernel checkers

Represent an integer as a pair of naturals, denoting the difference. Arithmetic
is expressed as circuits of primitive operations (see also `OAI.NumberTheory.Beal.Tactic.InlineNat`).

Shared by the Edwards and Klein arguments.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

/-- Integer as difference (not normalized). -/
structure Diff where
  p : ℕ
  n : ℕ

namespace Diff

def nat (n : ℕ) : Diff := ⟨n,0⟩

instance instZero : Zero Diff := ⟨nat 0⟩
instance instNeg : Neg Diff := ⟨fun a => ⟨a.n, a.p⟩⟩
instance instAdd : Add Diff := ⟨fun a b => ⟨a.p+b.p, a.n+b.n⟩⟩
instance instSub : Sub Diff := ⟨fun a b => a + -b⟩
instance instSMulNat : SMul ℕ Diff := ⟨fun k a => ⟨k*a.p, k*a.n⟩⟩
instance instMul : Mul Diff := ⟨fun a b =>
  ⟨a.p*b.p+a.n*b.n, a.p*b.n+a.n*b.p⟩⟩

def pos (a : Diff) : ℕ := a.p - a.n
def neg (a : Diff) : ℕ := a.n - a.p
def mag (a : Diff) : ℕ := a.pos + a.neg

instance instPowNat : Pow Diff ℕ := ⟨fun a k => ⟨a.mag ^ k, 2*(k%2) * a.neg^k⟩⟩

/-- Division when exact. -/
def quot (a b : Diff) : Diff :=
  let t := a*b
  let d := b.mag^2
  ⟨t.pos / d, t.neg / d⟩

instance instNatCast : NatCast Diff := ⟨nat⟩
instance instOne : One Diff := ⟨nat 1⟩
instance instIntCast : IntCast Diff := ⟨fun x => ⟨x.toNat, (-x).toNat⟩⟩

def equal (a b : Diff) : Bool := a.p + b.n == a.n + b.p

def val (a : Diff) : ℤ := a.p - (a.n : ℤ)

end Diff

end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_Sieve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair

/-! ### Combinators and bit operations -/

-- We often use explicit recursors (and sometimes spell out primitive Nat
-- operations) to get good reduction behavior.
def unionBits (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun a s => Nat.lor (f a) s) n

/-- Low `n` bits set. -/
def low (n : Nat) : Nat :=
  (Nat.shiftLeft 1 n).sub 1

/-- `n` copies of a `q`-bit word, via multiplication by
`1 + 2^q + 2^(2q) + ...`. -/
def copies (q n word : Nat) : Nat :=
  ((low (q*n)).div (low q)).mul word

/-! ### Initial masks -/

/-- Sparse column: one bit (stride `q`) for each signed `i`th-power
residue, repeated for a second period. -/
def dots (i q : Nat) : Nat :=
  let d := unionBits q fun a =>
    let r := (a.pow i).mod q
    let s := (q.sub r).mod q
    Nat.lor (Nat.shiftLeft 1 (r.mul q)) (Nat.shiftLeft 1 (s.mul q))
  d ||| (d <<< (q*q))

/-- Table: bit `z*q+t` (`z,t<q`) if `z - (step*t-bias)^j` is a signed
`i`th power mod `q`. OR shifted copies of the dots column. -/
def table (i j q step bias : Nat) : Nat :=
  unionBits q fun t =>
    let y := (step.mul t).add (q.sub (bias.mod q))
    let r := (y.pow j).mod q
    let shift := ((q.sub r).mul q).sub t
    (dots i q).shiftRight shift

/-- One table row. -/
def row (i j q step bias z : Nat) : Nat :=
  ((table i j q step bias).shiftRight (z.mul q)).land (low q)

/-! ### Exact test -/

/-! ### Direct sieve -/

end OAI.NumberTheory.Beal.Pair
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Search
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Checker for nonexistence of obstructions

See Form for context/credits, Spec for the obstruction specification we target,
and Pair.Sieve for a kernel-friendly bit sieve.

Here just the algorithm. Soundness proof and concrete kernel computation separately,
so this can import little.
-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards.Search

/-! ## Infrastructure -/

/-- Loop, indices < n. -/
def loop (n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec true (fun k prev => Bool.rec false prev (p k)) n

/-- Test both signs (skip the second for k = 0). -/
def both (k : ℕ) (p : Diff → Bool) : Bool :=
  p (.nat k) && (k == 0 || p (-Diff.nat k))

/-! ## Final tests on recovered forms -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def eval : Form Diff → Diff → ℕ → Diff × Diff := (fun (v : OAI.NumberTheory.Beal.Edwards.Form OAI.NumberTheory.Beal.Diff) (m : OAI.NumberTheory.Beal.Diff) (n : Nat) ↦ @Prod.mk OAI.NumberTheory.Beal.Diff OAI.NumberTheory.Beal.Diff (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.1.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.1.2)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.2.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.2.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.3.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.3.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.4.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.4.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2)
    (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.5.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.5.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.6.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.6.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 30) v.7.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 30) v.7.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.8.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.8.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.9.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.9.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.10.1)) (Nat.mul (Nat.mul (Nat.mul
    (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.10.2))) (Nat.mul n v.11.1))))))))))))))))))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.1.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.1.1)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.2.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.2.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.3.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.3.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.4.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.4.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.5.2)) (Nat.mul (Nat.mul
    (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.5.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.6.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.6.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 30) v.7.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 30) v.7.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.8.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.8.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.9.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.9.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.10.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1)))
    (Nat.mul (nat_lit 10) v.10.1))) (Nat.mul n v.11.2)))))))))))))))))))))) (Nat.mul n (Nat.mul (nat_lit 2) (Nat.add (Nat.mul m.1 (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.2.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.2.2)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.3.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.3.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.4.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.4.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.5.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.5.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.6.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.6.2))) (Nat.mul n (Nat.add
    (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 36) v.7.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 36) v.7.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.8.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.8.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.9.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.9.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.10.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.10.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.11.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.11.2))) (Nat.mul n v.12.1))))))))))))))))))))) (Nat.mul m.2 (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2)
    (Nat.sub m.2 m.1)) (nat_lit 10)) v.2.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.2.1)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.3.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.3.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.4.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.4.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.5.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.5.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.6.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.6.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 36) v.7.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2)))
    (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 36) v.7.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.8.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.8.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.9.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.9.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.10.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.10.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.11.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.11.1))) (Nat.mul n v.12.2))))))))))))))))))))))))) (Nat.mul n (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.3.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.3.2))
    (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.4.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.4.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.5.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.5.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.6.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.6.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 30) v.7.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 30) v.7.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.8.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.8.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1))
    (nat_lit 4)) (Nat.mul (nat_lit 210) v.9.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.9.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.10.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.10.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.11.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.11.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.12.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.12.2))) (Nat.mul n v.13.1))))))))))))))))))))))) (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.1.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.1.1)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1))
    (nat_lit 9)) (Nat.mul (nat_lit 10) v.2.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.2.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.3.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.3.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.4.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.4.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.5.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.5.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.6.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.6.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 30) v.7.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod
    (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 30) v.7.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.8.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.8.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.9.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.9.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.10.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.10.1))) (Nat.mul n v.11.2))))))))))))))))))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.1.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.1.2)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.2.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2)
    (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.2.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.3.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.3.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.4.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.4.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.5.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.5.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.6.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.6.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 30) v.7.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul
    (nat_lit 30) v.7.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.8.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.8.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.9.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.9.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.10.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.10.2))) (Nat.mul n v.11.1)))))))))))))))))))))) (Nat.mul n (Nat.mul (nat_lit 2) (Nat.add (Nat.mul m.1 (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.2.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.2.1)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.3.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.3.1))) (Nat.mul n (Nat.add (Nat.add
    (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.4.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.4.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.5.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.5.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.6.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.6.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 36) v.7.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 36) v.7.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.8.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.8.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul
    (nat_lit 120) v.9.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.9.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.10.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.10.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.11.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.11.1))) (Nat.mul n v.12.2))))))))))))))))))))) (Nat.mul m.2 (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.2.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.2.2)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.3.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.3.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.4.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2)))
    (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.4.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.5.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.5.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.6.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.6.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 36) v.7.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 36) v.7.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.8.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.8.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.9.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.9.2))) (Nat.mul n
    (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.10.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.10.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.11.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.11.2))) (Nat.mul n v.12.1))))))))))))))))))))))))) (Nat.mul n (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.3.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.3.1)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.4.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.4.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.5.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.5.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1))
    (nat_lit 7)) (Nat.mul (nat_lit 120) v.6.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.6.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 30) v.7.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 30) v.7.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.8.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.8.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.9.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.9.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.10.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.10.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.11.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2)
    (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.11.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.12.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.12.1))) (Nat.mul n v.13.2)))))))))))))))))))))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.1.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.1.2)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.2.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.2.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.3.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.3.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.4.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow
    (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.4.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.5.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.5.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.6.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.6.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 30) v.7.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 30) v.7.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.8.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.8.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.9.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.9.2))) (Nat.mul n (Nat.add (Nat.add
    (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.10.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.10.2))) (Nat.mul n v.11.1)))))))))))))))))))) (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.3.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.3.2)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.4.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.4.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.5.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.5.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.6.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.6.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 30) v.7.1))
    (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 30) v.7.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.8.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.8.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.9.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.9.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.10.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.10.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.11.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.11.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.12.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow
    (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.12.2))) (Nat.mul n v.13.1))))))))))))))))))))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.1.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.1.1)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.2.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.2.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.3.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.3.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.4.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.4.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.5.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.5.1))) (Nat.mul n (Nat.add (Nat.add
    (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.6.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.6.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 30) v.7.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 30) v.7.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.8.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.8.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.9.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.9.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.10.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.10.1))) (Nat.mul n v.11.2)))))))))))))))))))) (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1))
    (nat_lit 10)) v.3.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.3.1)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.4.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.4.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.5.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.5.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.6.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.6.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 30) v.7.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 30) v.7.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.8.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1)
    (nat_lit 5))) (Nat.mul (nat_lit 252) v.8.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.9.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.9.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.10.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.10.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.11.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.11.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.12.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.12.1))) (Nat.mul n v.13.2)))))))))))))))))))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.2.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1)
    (nat_lit 10))) v.2.1)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.3.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.3.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.4.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.4.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.5.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.5.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.6.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.6.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 36) v.7.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 36) v.7.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2)
    (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.8.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.8.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.9.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.9.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.10.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.10.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.11.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.11.1))) (Nat.mul n v.12.2)))))))))))))))))))) (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.2.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.2.2)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.3.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2)
    (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.3.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.4.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.4.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.5.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.5.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.6.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.6.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 36) v.7.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 36) v.7.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.8.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.8.2)))
    (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.9.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.9.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.10.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.10.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.11.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.11.2))) (Nat.mul n v.12.1))))))))))))))))))))) (nat_lit 2)))) (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.1.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.1.2)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.2.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.2.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2)
    (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.3.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.3.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.4.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.4.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.5.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.5.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.6.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.6.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 30) v.7.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 30) v.7.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.8.1)) (Nat.mul (Nat.mul (Nat.mul
    (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.8.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.9.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.9.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.10.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.10.2))) (Nat.mul n v.11.1)))))))))))))))))))) (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.3.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.3.1)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.4.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.4.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.5.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.5.1)))
    (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.6.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.6.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 30) v.7.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 30) v.7.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.8.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.8.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.9.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.9.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.10.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.10.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1))
    (nat_lit 2)) (Nat.mul (nat_lit 45) v.11.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.11.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.12.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.12.1))) (Nat.mul n v.13.2))))))))))))))))))))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.1.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.1.1)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.2.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.2.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.3.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.3.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.4.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7)
    (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.4.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.5.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.5.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.6.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.6.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 30) v.7.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 30) v.7.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.8.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.8.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.9.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.9.1)))
    (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.10.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.10.1))) (Nat.mul n v.11.2)))))))))))))))))))) (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.3.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.3.2)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.4.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.4.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.5.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.5.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.6.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.6.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6))
    (Nat.mul (nat_lit 30) v.7.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 30) v.7.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 252) v.8.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 252) v.8.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.9.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.9.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.10.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.10.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.11.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.11.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.12.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1)
    (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.12.2))) (Nat.mul n v.13.1)))))))))))))))))))))) (Nat.pow (Nat.add (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.2.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.2.2)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.3.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.3.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.4.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.4.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.5.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.5.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.6.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.6.2)))
    (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 36) v.7.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 36) v.7.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.8.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.8.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.9.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.9.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.10.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.10.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.11.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.11.2))) (Nat.mul n v.12.1)))))))))))))))))))) (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add
    (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.2.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.2.1)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.3.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.3.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.4.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.4.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.5.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.5.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.6.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.6.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 36) v.7.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5)
    (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 36) v.7.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.8.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.8.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.9.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.9.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.10.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.10.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.11.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.11.1))) (Nat.mul n v.12.2))))))))))))))))))))) (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.2.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.2.1)) (Nat.mul n
    (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.3.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.3.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.4.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.4.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.5.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.5.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.6.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.6.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 36) v.7.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 36) v.7.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4))
    (Nat.mul (nat_lit 210) v.8.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.8.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.9.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.9.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.10.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.10.1))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.11.2)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.11.1))) (Nat.mul n v.12.2)))))))))))))))))))) (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 10)) v.2.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 10))) v.2.2)) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 9)) (Nat.mul (nat_lit 10) v.3.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2)))
    (Nat.pow (Nat.sub m.2 m.1) (nat_lit 9))) (Nat.mul (nat_lit 10) v.3.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 8)) (Nat.mul (nat_lit 45) v.4.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 8))) (Nat.mul (nat_lit 45) v.4.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 7)) (Nat.mul (nat_lit 120) v.5.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 7))) (Nat.mul (nat_lit 120) v.5.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 6)) (Nat.mul (nat_lit 210) v.6.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 6))) (Nat.mul (nat_lit 210) v.6.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 5)) (Nat.mul (nat_lit 36) v.7.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 5))) (Nat.mul (nat_lit 36) v.7.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 4)) (Nat.mul (nat_lit 210) v.8.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 4))) (Nat.mul (nat_lit 210) v.8.2))) (Nat.mul n (Nat.add
    (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 3)) (Nat.mul (nat_lit 120) v.9.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 3))) (Nat.mul (nat_lit 120) v.9.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 2)) (Nat.mul (nat_lit 45) v.10.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 2))) (Nat.mul (nat_lit 45) v.10.2))) (Nat.mul n (Nat.add (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub m.1 m.2) (Nat.sub m.2 m.1)) (nat_lit 1)) (Nat.mul (nat_lit 10) v.11.1)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub m.2 m.1) (nat_lit 1))) (Nat.mul (nat_lit 10) v.11.2))) (Nat.mul n v.12.1)))))))))))))))))))))) (nat_lit 2)))))

def slots : List Slot :=
  [.i0, .i1, .i2, .i3, .i4, .i5, .i6, .i7, .i8, .i9, .i10, .i11, .i12]

def content (v : Form Diff) : ℕ :=
  slots.foldr (fun i => Nat.gcd (v.get i).mag) 0

def ht (zy : Diff × Diff) : ℕ := max (zy.1.mag ^ 5) (zy.2.mag ^ 3)

/-! ## Reconstructing from chart data -/

/-- Undo scaling by d (when exact). -/
def unscale (v : Form Diff) (d : Diff) : Form Diff :=
  Form.ofFn fun i => (v.get i).quot (d^i.deg)

/-! ## z = 0

Write b,c for slots 1 and 2. In this case we must have
1 ≤ b ≤ 300, y = -b², x = b³, |c| ≤ b and 4b ∣ 3c².
Use chart Y to recover the form.
-/

def frameYBody (b : ℕ) : Form Diff :=
  (chartY (.nat (b^3)) (-Diff.nat (b^2)) 0).scale (.nat 2)

/-! ## z ≠ 0

For each Z₀ = |z|, sieve y' (equal to y if z < 0; -y otherwise) using
Z₀⁵ - y'³ = ±x². Since z ≠ 0, we can recover the form from chart Z and
b (slot 1) alone. Prune b using z*c = y+b² and the bound on |c|.
-/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def frameZ : Diff → Diff → Diff → Form Diff := (fun (x y z : OAI.NumberTheory.Beal.Diff) ↦ @OAI.NumberTheory.Beal.Edwards.Form.mk OAI.NumberTheory.Beal.Diff z (OAI.NumberTheory.Beal.Diff.mk (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul y.1 z.1) (Nat.mul y.2 z.2)) (Nat.add (Nat.mul y.1 z.2) (Nat.mul y.2 z.1))) (OAI.NumberTheory.Beal.Diff.mk (Nat.mul (nat_lit 2) (Nat.add (Nat.mul x.1 z.1) (Nat.mul x.2 z.2))) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul x.1 z.2) (Nat.mul x.2 z.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 2)) z.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 2))) z.1))) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 2)) z.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 2))) z.2)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.mul (nat_lit 4) (Nat.add (Nat.mul (Nat.add (Nat.mul x.1 y.1) (Nat.mul x.2 y.2)) z.2) (Nat.mul (Nat.add (Nat.mul x.1 y.2) (Nat.mul x.2 y.1)) z.1))) (Nat.mul (nat_lit 4) (Nat.add (Nat.mul (Nat.add (Nat.mul x.1 y.1) (Nat.mul x.2 y.2)) z.1) (Nat.mul (Nat.add (Nat.mul x.1 y.2) (Nat.mul x.2 y.1)) z.2)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (nat_lit 35) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 3)) z.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 3))) z.2))) (Nat.mul (nat_lit 80) (Nat.pow (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (nat_lit 6)))) (Nat.add (Nat.mul (nat_lit 35) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 3)) z.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 3))) z.1))) (Nat.mul (nat_lit 80) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub z.2 z.1) (nat_lit 6)))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.mul (nat_lit 6) (Nat.add (Nat.mul (Nat.add (Nat.mul x.1 (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 2))) (Nat.mul x.2 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 2))))) z.1) (Nat.mul (Nat.add (Nat.mul x.1 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 2)))) (Nat.mul x.2 (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 2)))) z.2))) (Nat.mul (nat_lit 6) (Nat.add (Nat.mul (Nat.add (Nat.mul x.1 (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 2))) (Nat.mul x.2 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 2))))) z.2) (Nat.mul (Nat.add (Nat.mul x.1 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 2)))) (Nat.mul x.2 (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 2)))) z.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (nat_lit 7) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 4)) z.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 4))) z.1))) (Nat.mul (nat_lit 128) (Nat.add (Nat.mul y.1 (Nat.pow (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (nat_lit 6))) (Nat.mul y.2 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub z.2 z.1) (nat_lit 6))))))) (Nat.add (Nat.mul (nat_lit 7) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 4)) z.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 4))) z.2))) (Nat.mul (nat_lit 128) (Nat.add (Nat.mul y.1 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub z.2 z.1) (nat_lit 6)))) (Nat.mul y.2 (Nat.pow (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (nat_lit 6))))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (nat_lit 8) (Nat.add (Nat.mul (Nat.add (Nat.mul x.1 (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 3))) (Nat.mul x.2 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 3))))) z.2) (Nat.mul (Nat.add (Nat.mul x.1 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 3)))) (Nat.mul x.2 (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 3)))) z.1))) (Nat.mul (nat_lit 640) (Nat.add (Nat.mul x.1 (Nat.pow (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (nat_lit 6))) (Nat.mul x.2 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub z.2 z.1) (nat_lit 6))))))) (Nat.add (Nat.mul (nat_lit 8) (Nat.add (Nat.mul (Nat.add (Nat.mul x.1 (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 3))) (Nat.mul x.2 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 3))))) z.1) (Nat.mul (Nat.add (Nat.mul x.1 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 3)))) (Nat.mul x.2 (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 3)))) z.2))) (Nat.mul (nat_lit 640) (Nat.add (Nat.mul x.1 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub z.2 z.1) (nat_lit 6)))) (Nat.mul x.2 (Nat.pow (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (nat_lit 6))))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (nat_lit 9) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 5)) z.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 5))) z.2))) (Nat.mul (nat_lit 2016) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 2)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub z.2 z.1) (nat_lit 6)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 2))) (Nat.pow (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (nat_lit 6)))))) (Nat.add (Nat.mul (nat_lit 9) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 5)) z.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 5))) z.1))) (Nat.mul (nat_lit 2016) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 2)) (Nat.pow (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (nat_lit 6))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 2))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub z.2 z.1) (nat_lit 6)))))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (nat_lit 10) (Nat.add (Nat.mul (Nat.add (Nat.mul x.1 (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 4))) (Nat.mul x.2 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 4))))) z.1) (Nat.mul (Nat.add (Nat.mul x.1 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 4)))) (Nat.mul x.2 (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 4)))) z.2))) (Nat.mul (nat_lit 5120) (Nat.add (Nat.mul (Nat.add (Nat.mul x.1 y.1) (Nat.mul x.2 y.2)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub z.2 z.1) (nat_lit 6)))) (Nat.mul (Nat.add (Nat.mul x.1 y.2) (Nat.mul x.2 y.1)) (Nat.pow (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (nat_lit 6)))))) (Nat.add (Nat.mul (nat_lit 10) (Nat.add (Nat.mul (Nat.add (Nat.mul x.1 (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 4))) (Nat.mul x.2 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 4))))) z.2) (Nat.mul (Nat.add (Nat.mul x.1 (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 4)))) (Nat.mul x.2 (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 4)))) z.1))) (Nat.mul (nat_lit 5120) (Nat.add (Nat.mul (Nat.add (Nat.mul x.1 y.1) (Nat.mul x.2 y.2)) (Nat.pow (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (nat_lit 6))) (Nat.mul (Nat.add (Nat.mul x.1 y.2) (Nat.mul x.2 y.1)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub z.2 z.1) (nat_lit 6)))))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.mul (nat_lit 11) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 6)) z.2) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 6))) z.1))) (Nat.mul (nat_lit 11264) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (nat_lit 6))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 3))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub z.2 z.1) (nat_lit 6))))))) (Nat.mul (nat_lit 102400) (Nat.pow (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (nat_lit 11)))) (Nat.add (Nat.add (Nat.mul (nat_lit 11) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 6)) z.1) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 6))) z.2))) (Nat.mul (nat_lit 11264) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub y.1 y.2) (Nat.sub y.2 y.1)) (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub z.2 z.1) (nat_lit 6)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub y.2 y.1) (nat_lit 3))) (Nat.pow (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (nat_lit 6)))))) (Nat.mul (nat_lit 102400) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 11) (nat_lit 2))) (Nat.pow (Nat.sub z.2 z.1) (nat_lit 11)))))))

def mods : List ℕ :=
  [32,25,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197]

end OAI.NumberTheory.Beal.Edwards.Search
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Sound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exclusion of obstructions by the checker

See Form for context/credits.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards.Search

/-! ## Infrastructure -/

/-! ## Final tests -/

def decode (v : Form Diff) : Form ℤ := v.map Diff.val

/-! ## Recovery -/

/-! ## z = 0 -/

/-! ## z ≠ 0 -/

end OAI.NumberTheory.Beal.Edwards.Search
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_PriceAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Beal

variable {K : Type} [Field K]

section
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) {a : ℝ} (ha : 0 < a)

include hv ha in
theorem ultraPow : IsNonarchimedean (fun x => v x ^ a) := by
  intro x y
  rw [← Real.rpow_max (v.nonneg _) (v.nonneg _) ha.le]
  exact Real.rpow_le_rpow (v.nonneg _) (hv x y) ha.le

/-- Real power of an ultrametric absolute value. -/
def powAbs (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {a : ℝ} (ha : 0 < a) : AbsoluteValue K ℝ where
  toFun x := v x ^ a
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.nonneg _) (v.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.nonneg _) _
  eq_zero' x := (Real.rpow_eq_zero (v.nonneg _) ha.ne').trans v.eq_zero
  add_le' x y := (ultraPow v hv ha x y).trans (max_le
    (le_add_of_nonneg_right (Real.rpow_nonneg (v.nonneg _) _))
    (le_add_of_nonneg_left (Real.rpow_nonneg (v.nonneg _) _)))

theorem powAbs_apply (x : K) : powAbs v hv ha x = v x ^ a := by unfold powAbs; rfl

theorem powAbs_ultra : IsNonarchimedean (powAbs v hv ha) := ultraPow v hv ha

theorem powAbs_le_one (x : K) : powAbs v hv ha x ≤ 1 ↔ v x ≤ 1 := by
  simpa only [powAbs_apply, Real.one_rpow] using
    (Real.rpow_le_rpow_iff (v.nonneg x) zero_le_one ha)

end

end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_ErrorTerm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Real Filter
open scoped Classical

namespace OAI.NumberTheory.Beal.PrimeEstimate

lemma finite_log_le (x : ℝ) : {p : Nat.Primes | log p.val ≤ x}.Finite := by
  refine ((Set.finite_Iic ⌊exp x⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
  intro p (hp : log p.val ≤ x)
  exact Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp hp)

/-- Primes with log ≤ x. -/
def primes (x : ℝ) : Finset Nat.Primes :=
  (finite_log_le x).toFinset

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_PrimeErrors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

namespace Echo

/-- Primes in a half-open range, logarithmic units. -/
def primes (u w : ℝ) : Finset Nat.Primes :=
  (PrimeEstimate.primes w).filter (fun p => u ≤ log p.val ∧ log p.val < w)

/-- Uniform availability of a PNT estimate above u. -/
def Clear (u ε : ℝ) : Prop :=
  ∀ x y : ℝ, u ≤ x → x ≤ y →
    |(∑ p ∈ primes x y, log p.val / p.val) - (y-x)| ≤ ε

end Echo

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Schanuel_TensorPrice_Square
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: non-tree and assembly.

Why do wire metrics of these prices realize plane distances? Otherwise
they'd all be trees. Then separation would give an asymptotically cheap
purchase of a crossing by planar pairings; we contradict the six papers'
robust Euclidean price and mesh separator.

Square setup analogous to Tensor/Tropical/Crossing (there for different
prices, building *towards* robust Euclidean price).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open scoped Classical

open Filter Topology
open scoped Pointwise

namespace Square

abbrev S := Fin 4

end Square

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end


