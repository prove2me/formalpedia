-- Prove2me | Definitions.hex_02.hex_b5.Def_OAIQ852BL010
-- name    : OAIQ852BL010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T02:44:56.019216+00:00
-- url     : https://prove2.me/theorems/02b5c242-dc17-583e-907e-1a00b9fb28a4
-- title:
--   Definitions bundle OAIQ852BL010 of the split of OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math) at commit d8a83e9, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1216 declarations of OpenAI's Lean: 647 definitions, 57 inductive types or structures, 14 instances and 498 theorems. The definitions and types are `OAI.NumberTheory.Beal.Jets.Chart`, `OAI.NumberTheory.Beal.Jets.Chart.rect`, `OAI.NumberTheory.Beal.Jets.Chart.rel`, `OAI.NumberTheory.Beal.Jets.Clearing`, `OAI.NumberTheory.Beal.Jets.Coeff.Full`, `OAI.NumberTheory.Beal.Jets.Coeff.row`, `OAI.NumberTheory.Beal.Jets.Design`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.Coord`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.Gets`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.Sized`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.alpha`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.beta`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.cipher`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.entry`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.flag`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.gain`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.listen`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.lit`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.lower`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.marker`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.meet`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.mulAll`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.reduceTuple`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.rows`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.taps`, `OAI.NumberTheory.Beal.Jets.FlagOverlap.want`, `OAI.NumberTheory.Beal.Jets.Fold`, `OAI.NumberTheory.Beal.Jets.Fold.Active`, `OAI.NumberTheory.Beal.Jets.Fold.channel`, `OAI.NumberTheory.Beal.Jets.Fold.collisions`, `OAI.NumberTheory.Beal.Jets.Fold.group`, `OAI.NumberTheory.Beal.Jets.Fold.loss`, `OAI.NumberTheory.Beal.Jets.Frame.Covers`, `OAI.NumberTheory.Beal.Jets.Frame.batch`, `OAI.NumberTheory.Beal.Jets.Frame.common`, `OAI.NumberTheory.Beal.Jets.Frame.entry`, `OAI.NumberTheory.Beal.Jets.Frame.envelope`, `OAI.NumberTheory.Beal.Jets.Frame.etaVal`, `OAI.NumberTheory.Beal.Jets.Frame.extra`, `OAI.NumberTheory.Beal.Jets.Frame.global` and 664 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory, in whole or in part: `Beal_Bose_Floor`, `Beal_Bose_Gauss`, `Beal_Bose_RadialBounds`, `Beal_Bose_SeedBasic`, `Beal_Bose_SeedTest`, `Beal_Bose_Shears`, `Beal_Bose_Slot`, `Beal_Bose_Universality`, `Beal_Bose_WeightedPowers`, `Beal_Bose_Zoom`, `Beal_JetBounds_Aligned`, `Beal_JetBounds_BoundedProbes`, `Beal_JetBounds_Bridge`, `Beal_JetBounds_Clear`, `Beal_JetBounds_Coefficients`, `Beal_JetBounds_Curved`, `Beal_JetBounds_Descent`, `Beal_JetBounds_Envelope`, `Beal_JetBounds_Extraction`, `Beal_JetBounds_Folding`, `Beal_JetBounds_Frobenius`, `Beal_JetBounds_FullRank`, `Beal_JetBounds_Gate`, `Beal_JetBounds_Jet`, `Beal_JetBounds_Lower`, `Beal_JetBounds_Lowering`, `Beal_JetBounds_Mark`, `Beal_JetBounds_MarkerReadings`, `Beal_JetBounds_Optimization`, `Beal_JetBounds_OverlapDescent`, `Beal_JetBounds_OverlapMeet`, `Beal_JetBounds_Requests`, `Beal_JetBounds_Savings`, `Beal_JetBounds_Separation`, `Beal_JetBounds_Strip`, `Beal_JetBounds_Sweep`, `Beal_JetBounds_Taper`, `Beal_JetBounds_Tile`, `Beal_Klein_SieveBoxes`, `Beal_Klein_SieveSyzygy`, `Beal_NeutralSubstitution_Auxiliary`, `Beal_NeutralSubstitution_Coercive`, `Beal_NeutralSubstitution_LocalBoxes`, `Beal_NeutralSubstitution_RowRealization`, `Beal_NeutralSubstitution_Rule`, `Beal_NeutralSubstitution_Star`, `Beal_NeutralSubstitution_Syntax`, `Beal_NeutralSubstitution_Tile`, `Beal_NeutralSubstitution_Transmission`, `Beal_Pair_Ranges`, `Beal_Pair_Sieve`, `Beal_Pair_Wheel`, `Beal_PowerPrice_Empirical`, `Beal_PowerPrice_Trial`, `Beal_PowerPrice_Zoom`, `Beal_ProbeCalculus_Definitions`, `Beal_ProbeCalculus_Pack`, `Beal_ProbeCalculus_ProbePull`, `Beal_ProbeCalculus_ProbeShift`, `Beal_ProbeCalculus_ReadBounds`, `Beal_ProbeCalculus_ReadBridge`, `Beal_ProbeCalculus_ReadInterpolation`, `Beal_ProbeCalculus_ReadProduct`, `Beal_ProbeCalculus_ReadRaise`, `Beal_ProbeCalculus_ReadRealization`, `Beal_ProbeCalculus_ReadTap`, `Beal_ProbeCalculus_ReadingLaws`, `Beal_ProbeCalculus_Tuples`, `Beal_Profile_Laws`, `Beal_Profile_ProductBinary`, `Beal_Profile_ProductFrobenius`, `Beal_Profile_ProductLocalize`, `Beal_Profile_ProductSeparation`, `Beal_Profile_ProductUnary`, `Beal_Profile_Radial`, `Beal_Profile_RasterBasic`, `Beal_Profile_RasterComplete`, `Beal_Profile_RasterExpression`, `Beal_Profile_RasterInverse`, `Beal_Profile_RasterLaws`, `Beal_Profile_Saturation`, `Beal_Profile_ZoomBasic`, `Beal_ScaledModel_Padic`, `Beal_ScaledModel_ProfileClosure`, `Beal_SectorTap_SweepDefinitions`, `Beal_Segre_Bonus`, `Beal_Segre_Comparison`, `Beal_Segre_Laws`, `Beal_Segre_Read`, `Beal_Segre_Trial`, `Beal_Segre_Twin`, `Beal_Sensor_BaseReading`, `Beal_Sensor_Baseline`, `Beal_Sensor_Bracket`, `Beal_Sensor_Depth`, `Beal_Sensor_Formula`, `Beal_Sensor_FormulaLimit`, `Beal_Sensor_Lift`, `Beal_Sensor_NoiseCost`, `Beal_Sensor_Noises`, `Beal_Sensor_PageCost`, `Beal_Sensor_Phase`, `Beal_Sensor_PowerSensors`, `Beal_Sensor_Readings`, `Beal_Sensor_Reduction`, `Beal_Sensor_Regions`, `Beal_Sensor_Send`, `Beal_Sensor_Signals`, `Beal_Sensor_TapList`, `Beal_Sensor_Toll`, `Beal_Sensor_Trajectory`, `Beal_Spectral`, `Beal_SpectralBound_Comparison`, `Beal_SpectralBound_CostBounds`, `Beal_SpectralBound_Discriminant`, `Beal_SpectralBound_Evaluation`, `Beal_SpectralBound_Local`, `Beal_SpectralBound_Reserve`, `Beal_SpectralBound_Setup`, `Beal_SpectralBound_ShallowMarkers`, `Beal_SpectralBound_TotalCost`, `Beal_WeightedSum`, `Beal_Width_Algebra`, `Beal_Width_Cross`, `Beal_Width_Gradient`, `Beal_Width_Low`, `Beal_Width_Prefixes`, `Beal_Width_Pure`, `Beal_Width_Result`, `Beal_Width_Setup`, `Beal_Width_Shape`, `Beal_Width_Step`, `Beal_WindowPrice_Candidate`, `Beal_WindowPrice_CostReduction`, `Beal_WindowPrice_Frame`, `Beal_WindowPrice_Grid`, `Beal_WindowPrice_Local`, `Beal_WindowPrice_Mix`, `Beal_WindowPrice_Price`, `Beal_WindowPrice_Read`, `Beal_WindowPrice_Recession`, `Beal_WindowPrice_Reduce`, `Beal_WindowPrice_Solo`, `Beal_WindowPrice_Standard`, `Beal_WindowPrice_System`, `Beal_WindowPrice_TestPrice`, `Beal_WindowPrice_Transfer`, `Beal_WindowProtocol_Balance`, `Beal_WindowProtocol_Quote`, `Beal_WindowProtocol_RMS`, `ExtendedRiemannHypothesis_Price_Descent`, `ExtendedRiemannHypothesis_Price_Direct`, `ExtendedRiemannHypothesis_Price_Envelope_Admissible`, `ExtendedRiemannHypothesis_Price_Envelope_Minorant`, `ExtendedRiemannHypothesis_Price_Envelope_Relay`, `ExtendedRiemannHypothesis_Price_Envelope_Score`, `ExtendedRiemannHypothesis_Price_Envelope_Wire`, `ExtendedRiemannHypothesis_Price_Height_ArchOnly`, `ExtendedRiemannHypothesis_Price_Height_Spec`, `ExtendedRiemannHypothesis_Price_Limit`, `ExtendedRiemannHypothesis_Price_ProductFormula`, `ExtendedRiemannHypothesis_Price_Restrict`, `ExtendedRiemannHypothesis_Price_Soft`, `Transcendence_Arith_Gauge_Minkowski`, `Transcendence_Arith_Gauge_NF`, `Transcendence_Arith_Place_Approx`, `Transcendence_Arith_Place_Below`, `Transcendence_Arith_Place_Defs`, `Transcendence_Arith_Place_Infinity`, `Transcendence_Arith_Place_RelativeLemmas`, `Transcendence_Arith_Place_Value`, `Transcendence_Schanuel_TensorPrice_Labels`, `Transcendence_Tensor_Diagonal_DSLGrid`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_GrammarSpec`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchPolygon`, `Transcendence_Tensor_Diagonal_PatchStraighten`, `Transcendence_Tensor_Diagonal_PatchUncross`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_PhaseBOutput`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_PhaseBSlabs`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Flat_Upgrade`.
--
--   **Imports.** It imports the bundles `OAIQ852BL005`, `OAIQ852BL006`, `OAIQ852BL007` and `OAIQ852BL008` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ852BL014` and `OAIQ852BL015`; the statements `OAI_NumberTheory_Beal_Calibration_Taper_thermal`, `OAI.NumberTheory.Beal.Calibration.Taper.thermal_q852`, `OAI.NumberTheory.Beal.Calibration.calibrate_q852`, `OAI_NumberTheory_Beal_Calibration_polar`, `OAI.NumberTheory.Beal.Calibration.polar_q852`, `OAI_NumberTheory_Beal_Calibration_sweepUpper`, `OAI_NumberTheory_Beal_Calibration_sweepUpper_q852`, `OAI_NumberTheory_Beal_Calibration_taper`, `OAI.NumberTheory.Beal.Calibration.taper_q852`, `OAI.NumberTheory.Beal.Cyclic.global_of_spectral_q852`, `OAI_NumberTheory_Beal_Klein_Elimination_verified`, `OAI.NumberTheory.Beal.NeutralSubstitution.cooled_q852`, `OAI_NumberTheory_Beal_NeutralSubstitution_rule`, `OAI.NumberTheory.Beal.NeutralSubstitution.rule_q852`, `OAI_NumberTheory_Beal_NeutralSubstitution_selection_q852`, `OAI.NumberTheory.Beal.Pair.Ranges.verified_q852`, `OAI_NumberTheory_Beal_Segre_saturated`, `OAI_NumberTheory_Beal_Segre_saturated_q852`, `OAI.NumberTheory.Beal.SpectralBound.bound_q852`, `OAI_NumberTheory_Beal_SpectralBound_source`, `OAI.NumberTheory.Beal.SpectralBound.source_q852`, `OAI_NumberTheory_Beal_Spectral_inequality`, `OAI.NumberTheory.Beal.Spectral.inequality_q852`, `OAI_NumberTheory_Beal_Width_Pricing_eventual_q852`, `OAI.NumberTheory.Beal.Width.Slices.price_q852`, `OAI_NumberTheory_Beal_Width_of_saturated`, `OAI.NumberTheory.Beal.Width.of_saturated_q852`, `OAI_NumberTheory_Beal_WindowPrice_System_C_transfer`, `OAI.NumberTheory.Beal.WindowPrice.System.C_transfer_q852`, `OAI_NumberTheory_Beal_WindowPrice_System_pf_single`, `OAI.NumberTheory.Beal.WindowPrice.System.pf_single_q852`, `OAI_NumberTheory_Beal_WindowPrice_from_inputs`, `OAI.NumberTheory.Beal.WindowPrice.from_inputs_q852`, `OAI.NumberTheory.Beal.WindowPrice.sensorFormula_q852`, `OAI_NumberTheory_Beal_univBose_q852`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.archOnly_height_q852`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_price_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_pass_q852` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_sorted_q852`; the proofs of `OAI_NumberTheory_Beal_Calibration_Taper_thermal`, `OAI.NumberTheory.Beal.Calibration.Taper.thermal_q852`, `OAI_NumberTheory_Beal_Calibration_polar`, `OAI.NumberTheory.Beal.Calibration.polar_q852`, `OAI.NumberTheory.Beal.Cyclic.global_of_spectral_q852`, `OAI_NumberTheory_Beal_Degree_segreTheory`, `OAI.NumberTheory.Beal.Klein.Sieve.boxGoal_q852`, `OAI_NumberTheory_Beal_Klein_Sieve_siftGoal`, `OAI.NumberTheory.Beal.Klein.Sieve.siftGoal_q852`, `OAI_NumberTheory_Beal_Klein_finite347`, `OAI_NumberTheory_Beal_Klein_finite347_q852`, `OAI.NumberTheory.Beal.NeutralSubstitution.cooled_q852`, `OAI_NumberTheory_Beal_NeutralSubstitution_selection_q852`, `OAI.NumberTheory.Beal.Pair.Ranges.verified_q852`, `OAI.NumberTheory.Beal.Pair.exclude_q852`, `OAI_NumberTheory_Beal_ProbeCalculus_Read_cost_tap_id_atom_up`, `OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_tap_id_atom_up_q852`, `OAI.NumberTheory.Beal.SpectralBound.bound_q852`, `OAI.NumberTheory.Beal.SpectralBound.source_q852`, `OAI.NumberTheory.Beal.Width.Slices.price_q852`, `OAI_NumberTheory_Beal_WindowPrice_System_C_transfer`, `OAI.NumberTheory.Beal.WindowPrice.System.C_transfer_q852`, `OAI_NumberTheory_Beal_WindowPrice_System_pf_single`, `OAI.NumberTheory.Beal.WindowPrice.System.pf_single_q852`, `OAI_NumberTheory_Beal_bose`, `OAI_NumberTheory_Beal_profiles`, `OAI.NumberTheory.Beal.profiles_q852`, `OAI_NumberTheory_Beal_univBose`, `OAI.NumberTheory.Transcendence.Schanuel.Cube.of_estimates_q852`, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.of_estimates_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_pass_q852` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_sorted_q852`.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory at commit d8a83e9

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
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
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop
import Definitions.hex_6f.hex_74.Def_OAIQ852BL005
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_9c.hex_79.Def_OAIQ852BL007
import Definitions.hex_56.hex_61.Def_OAIQ852BL008

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.extension_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap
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

variable {K}
variable {L : Type*} [Field L] [NumberField L]

variable {p : ℕ}

namespace Place

variable (v : Place K)

instance instNontriviallyNormedFieldCompletion : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

namespace Place

variable (v : Place K)

open Filter

lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]

end Place

lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim

instance instFintypePPlace : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype

lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩

instance instFiniteSubtypePlaceEqOptionPrimesBase (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype

lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm

instance instCountablePlace : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Soft
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soft maximum API

Elementary arithmetic and finite-sum rules, for use with tensor prices.
`soft w c` is the log-sum-exp at width `w`, on the extended half-line
`WithBot ℝ`. For strictly positive width, the transform
`expBot (scaleBot w⁻¹ x)` takes soft maximum to plain sum
(`expBot_soft`).

We use natural logarithms. At width zero the soft maximum agrees with
the ordinary maximum. Most bounds include this endpoint. The width should be nonnegative; some identities are
stated generally where they do hold without this assumption.

Highlights:
* `soft_const`, `soft_le_add_log_card`, `le_soft`: basic bounds.
* `soft_fiberwise`: associativity.
* `sum_soft`, `nsmul_soft`: sums/cartesian products, like
  `Fintype.prod_sum` for ordinary products and sums.
* `continuous_soft`: continuity in the entries at fixed width.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Function

/-! ## Exponential -/

variable {x y : WithBot ℝ}

/-! ## Logarithm -/

variable {a b : ℝ}

/-! ## Scaling -/

attribute [local simp] scaleBot_coe

/-! ## Basic soft maximum identities -/

variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}

/-! ## Iterated soft maximum -/

variable {K : I → Type*} [∀ i, Fintype (K i)]

/-! ## Continuity -/

scoped instance instContinuousAddWithBotReal_solutions : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) := by
      fun_prop
    simpa [← expBot_add] using h

/-- Continuity of the soft maximum in all entries, at fixed nonnegative width. -/
lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [ite_eq_right hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor-price profiles

We need the full family of ordinary flat prices for transfer in
EP (e and π). As an intermediate object, we use profiles that
needn't pay full price for wires. They transparently allow compactness
arguments.

Here we prove scaling and spectral-type addition laws: on any fixed
finite set `s` of sites, there is a sharp overhead per summation bit;
and if positive we get exact direct sum additivity in an appropriate
normalization. As in `Price/Sums` we expand a powered sum and group
by word type, relying on the weak sum hypothesis only once, to combine
type classes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

/-! ### Dropping labels -/

section

variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}

namespace Push

variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}

lemma res (h : Push L T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h.formula
  rw [Layout.res_iff]
  exact ⟨_, Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M), e⟩

lemma wire_sh (a b : Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a, b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_, fun g => ?_⟩
  · intro z x y r i e
    have h : i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    dsimp only
    split

    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have : Nonempty (↥({a, b} : Finset Plane)) := ⟨⟨a, by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)), Layout.sum_shared_mul]
    simp

end Push
end

namespace Profile

variable (v : Profile) {s t : Finset Plane}

lemma wire_eq (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) = 2 ^ (v.overhead {a, b} * bits I) := by
  let := Fintype.ofFinite I
  rw [← v.sh_eq_exp]
  exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)

/-! ### TP upper bound -/

/-! ### FlatTest : exactly the tight profiles -/

end Profile

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeShift
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

section
variable {a b : ι → Plane}

theorem len_shiftSeq (P : Probe L I X) (a : ι → Plane) :
    (P.shiftSeq a).len = P.len + (tapSeq a : Probe L I X).len := by
  rw [← zero_add a, ← shiftSeq_tapSeq, zero_add]
  rw [← sub_eq_iff_eq_add, ← defect_sub_defect,
    defect_shiftSeq, defect_shiftSeq, defect_sub_defect]
  exact sub_eq_self.mpr len_tap_zero

end

theorem len_shift (P : Probe L I X) (a : Plane) :
    (P.shift a).len = P.len + (tap a : Probe L I X).len :=
  len_shiftSeq _ _

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbePull
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

variable (f : ∀ i, X i →+ Y i) (F G : Probe L I Y)

theorem exists_pull_interval (h : F ≤ G)
    (hp : F.pull a f ≤ P) (hq : P ≤ G.pull a f) :
    ∃ H : Probe L I Y, F ≤ H ∧ H ≤ G ∧ H.pull a f = P := by
  have ht := (tap_le_pull f F a).trans hp
  exact ⟨G.transfer f P, (le_transfer_iff f G F ht).mpr ⟨h,hp⟩,
    transfer_le f G P, by rw [pull_transfer f G ht, inf_eq_left.mpr hq]⟩

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBounds
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

namespace Read

variable [Costs]

theorem cost_nonneg (R : Read L A) : 0 ≤ R.cost :=
  Ctx.eval_nonneg _ _ _

theorem UB.mono (h : R.UB S d) (hr : R' ≤ R) (hs : S ≤ S') :
    R'.UB S' d := by
  simpa using (ub_zero hr).trans (h.trans (ub_zero hs))

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadRealization
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

namespace Read
open Ctx

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {R S : Read L A} {b c : ∀ i, Body (L.lab i) (X i)}

variable [Costs] {x : ∀ i, D i → X i}

/-- Can evaluate a sup by adding the realizing body first. -/
theorem Realizes.eval_sup (h : R.Realizes b) (hx : Γ.Assigns A x) (S : Read L A) :
    Γ.eval (R ⊔ S) x =
      Γ.eval R x + (Γ.more (fun i => (b i).comap (x i))).eval S x := by
  rw [sup_comm, Ctx.eval_sup hx, h hx, h (hx.ext (Γ.request_ext S.rep x))]
  let c i := (b i).comap (x i)
  have e : ((Γ.request S.rep x).more (fun i => (b i).comap (fun z => x i z.1))) =
      (Γ.more c).request S.rep x := by
    rw [request_more]
    simp only [c, Body.comap_comap, Function.comp_def]
  rw [e]
  change ((Γ.request S.rep x).price - _ - _) + _ =
    (Γ.more c).price - _ + (((Γ.more c).request S.rep x).price - _ - _)
  abel

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadTap
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

variable [∀ i, Finite (X i)]

variable [∀ i, Nonempty (X i)]

variable [Costs]

namespace Read

theorem realizes_tap (a : Plane) (f : ∀ i, X i → Y i) :
    (tap a f : Read L A).Realizes (fun i => Body.tap (L.lab i) a (f i)) :=
  realizes_tapSeq _ _

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadRaise
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
variable [Costs]

namespace Read
open Ctx _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

theorem cost_raise (R : Read L A) {t : ℝ} (ht : 0 ≤ t) :
    (R.raise t).cost = R.cost + (tap (up t) (fun _ => id) : Read L A).cost := by
  let Γ := base L A
  let s : ι → Plane := fun _ => up t
  have hx := assigns_base L A
  let b i := Body.tap (L.lab i) (up t) (id : X i → X i)
  have he : Γ.more b = (Γ.shift s).more Γ.b :=
    Ctx.ext (by funext; simp) (by funext; simp [b,Γ,s,add_comm])
  have hf : (Γ.shift s).Free Γ.b := by
    change (Γ.shift s).At 0 (fun _ => id)
    rw [at_shift]
    exact hx.2.cool (.of_forall fun _ _ => by simpa [s])
  have hy : (Γ.more b).Assigns A (fun _ => id) := hx.ext (Γ.more_ext b)
  rw [raise, cost, (realizes_tap ..).eval_sup hx, add_comm]
  simp only [Body.comap_id]
  refine congrArg₂ _ ?_ rfl
  rw [eval_mk hy, he, hf.charge]
  exact Γ.inc_shift R.rep.P R.rep.f s

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadInterpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

variable [Costs] {x : ∀ i, D i → X i}

theorem Blend.eval (h : Blend t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : Γ.Assigns A x) :
    Γ.eval Rm x ≤ (1 - t) • Γ.eval R₀ x + t • Γ.eval R₁ x := by
  simp only [h.hm hx, h.h₀ hx, h.h₁ hx, smul_sub, sub_add_sub_comm, mix_eq, h.fee]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  refine Ctx.price_slide ht (by funext; simp) (by funext; simp) ?_
  exact h.slide.mono fun _ hi => (Body.Slide.refl _).add (hi.comap _)

theorem Interp.eval (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : Γ.Assigns A x) :
    Γ.eval Rm x ≤ (1 - t) • Γ.eval R₀ x + t • Γ.eval R₁ x := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨S₀,S₁,Sm,⟨k⟩,h₀,h₁,hm⟩ := h _ (half_pos hε)
  refine (hm hx).trans ?_
  have hk := (k.eval ht hx).trans (add_le_add
    (smul_le_smul_of_nonneg_left (h₀ hx) (sub_nonneg.mpr ht.2))
    (smul_le_smul_of_nonneg_left (h₁ hx) ht.1))
  rw [smul_add, smul_add, add_add_add_comm, mix_eq] at hk
  exact (add_le_add hk le_rfl).trans (by rw [add_assoc, ← map_add, add_halves])

theorem Interp.cost (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm.cost ≤ (1 - t) • R₀.cost + t • R₁.cost :=
  h.eval ht (Ctx.assigns_base ..)

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBridge
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

variable [Costs]

namespace Probe
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))

include hf

theorem read_mono {P Q : Probe L I Y} (h : P ≤ Q) :
    (P.read f : Read L A) ≤ Q.read f := by
  rw [Read.le_iff]
  intro W x
  rw [sees_read hf, sees_read hf]
  exact fun k => ⟨k.1,k.2.mono h⟩

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Definitions
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι}

instance instNonemptySamples (L : Series u) : Nonempty (Samples L) :=
  (inferInstance : Nonempty (Internal.Samples L))

variable {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane}

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

def prod (P : Probe L I X) (Q : Probe L I Y) :
    Probe L I (fun i => X i × Y i) :=
  Internal.Probe.prod P Q

end Probe

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]

/-- Vertical shift by nonnegative t (includes tap on letter at t). -/
def raise (R : Read L A) (t : ℝ) : Read L A :=
  Internal.Read.raise R t

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_WeightedPowers
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {i : ι B} {u v : B}
variable {E F : Type} [Finite E]
variable (S T V : Shape)

/-- Chosen lift coordinatewise. -/
def select (x : S.X (L.R i)) : S.X (L.S i) :=
  S.coord.symm (fun d => ⟨L.lift i (S.coord x d), L.lift_mem _⟩)

/-- Scaled observation, one coordinate. -/
@[expose] def obs (u : B) (x : S.X (L.S i)) (d : S.D) : B :=
  u ^ S.w d * (S.coord x d).val

/-- Power leg of chosen lifts. -/
def weighted (u : B) (x : E → S.X (L.S i)) : Leg L.lab E :=
  L.powerLeg S u (fun d e => (S.coord (x e) d).val)

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadProduct
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {y : ∀ i, H i → Y i}

variable [Costs]

section Pi

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
variable [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
variable {A : ∀ j i, Env (X j i)}

abbrev ProbeRequest.pi (p : ∀ j, ProbeRequest L (X j)) :
    ProbeRequest L (fun i => ∀ j, X j i) :=
  ⟨_, Raw.pi (fun j => (p j).P), fun i x j => (p j).f i (x j)⟩

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

end Pi

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadingLaws
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The reading calculus (API)

-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}

/-! ## Worlds, typing, tap supply -/

namespace World

theorem Typed.mul [∀ i, Mul (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x * x') :=
  hx.map₂ hx' fun _ a b => a * b

theorem At.mul [∀ i, Mul (X i)] (hx : W.At a x) (hx' : W.At a x') :
    W.At a (x * x') :=
  hx.map₂ hx' fun _ a b => a * b

theorem shift_at : (W.shift b).At a x ↔ W.At (a-b) x :=
  Internal.World.shift_at

end World

/-! ## Worlds and probe logic -/

section Logic

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : Probe L I X}

namespace World

theorem has_shiftSeq :
    (W.shiftSeq s).Has (P.shiftSeq s) x ↔ W.Has P x :=
  Internal.World.has_shiftSeq

theorem has_shift :
    (W.shift a).Has (P.shift a) x ↔ W.Has P x :=
  has_shiftSeq

end World
end Logic

/-! ## Length, lattice, defect -/

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q R : Probe L I X}

theorem defect_triangle (P Q R : Probe L I X) :
    P.defect R ≤ P.defect Q + Q.defect R :=
  Internal.Probe.defect_triangle P Q R

theorem defect_sup_right (P Q R : Probe L I X) :
    (P ⊔ R).defect (Q ⊔ R) ≤ P.defect Q :=
  Internal.Probe.defect_sup_right P Q R

section

variable {a b : Plane}

theorem shift_shift (P : Probe L I X) (a b : Plane) :
    (P.shift a).shift b = P.shift (a+b) :=
  Internal.Probe.shift_shift P a b

theorem shift_tap (a b : Plane) :
    (tap a : Probe L I X).shift b = tap (a+b) :=
  Internal.Probe.shift_tap a b

theorem len_shift (P : Probe L I X) (a : Plane) :
    (P.shift a).len = P.len + (tap a : Probe L I X).len :=
  Internal.Probe.len_shift P a

end

/-! ## Pull and transfer -/

section

variable (f : ∀ i, X i →+ Y i) (F G : Probe L I Y)

theorem pull_mono {F G : Probe L I Y} (h : F ≤ G) :
    F.pull a f ≤ G.pull a f :=
  Internal.Probe.pull_mono f h

theorem defect_pull_le (a : Plane) :
    (F.pull a f).defect (G.pull a f) ≤ F.defect G :=
  Internal.Probe.defect_pull_le f F G a

theorem exists_pull_interval (h : F ≤ G)
    (hp : F.pull a f ≤ P) (hq : P ≤ G.pull a f) :
    ∃ H : Probe L I Y, F ≤ H ∧ H ≤ G ∧ H.pull a f = P :=
  Internal.Probe.exists_pull_interval f F G h hp hq

end

/-! ## Sector restrictions -/

/-! ## Focus -/

theorem defect_focus (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).defect (Q.focus I a) = P.defect Q :=
  Internal.Probe.defect_focus P Q a h

/-! ## Masks -/

end Probe

/-! ## Reading order and logic -/

section ReadLogic

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S : Read L A}

namespace World

theorem sees_raise {t : ℝ} (ht : 0 ≤ t) :
    W.Sees (R.raise t) x ↔ (W.shift (-up t)).Sees R x :=
  Internal.World.sees_raise ht

end World
end ReadLogic

/-! ## Read bounds -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}

theorem ub_refl (R : Read L A) : R.UB R 0 := ub_zero le_rfl

theorem UB.mono (h : R.UB S d) (hr : R' ≤ R) (hs : S ≤ S') :
    R'.UB S' d :=
  Internal.Read.UB.mono h hr hs

theorem UB.sup (h : R.UB S d) (k : R'.UB S' e) :
    (R ⊔ R').UB (S ⊔ S') (d+e) :=
  Internal.Read.UB.sup h k

/-! ## Basic costs -/

theorem cost_nonneg (R : Read L A) : 0 ≤ R.cost :=
  Internal.Read.cost_nonneg R

theorem cost_raise (R : Read L A) {t : ℝ} (ht : 0 ≤ t) :
    (R.raise t).cost = R.cost + (tap (up t) (fun _ => id) : Read L A).cost :=
  Internal.Read.cost_raise R ht

/-! ## Substitution -/

/-! ## Products, decoupling and fresh variables -/

end Read

/-! ## Reading comparison by defect -/

namespace Probe

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))

include hf

/-- Defect bound. -/
theorem read_ub (P Q : Probe L I Y) :
    (P.read f : Read L A).UB (Q.read f) (P.defect Q) :=
  Internal.Probe.read_ub hf P Q

theorem read_mono {P Q : Probe L I Y} (h : P ≤ Q) :
    (P.read f : Read L A) ≤ Q.read f :=
  Internal.Probe.read_mono hf h

theorem read_tapSeq (s : ι → Plane) :
    ((tapSeq s : Probe L I Y).read f : Read L A) = Read.tapSeq s f :=
  Internal.Probe.read_tapSeq hf s

theorem read_tap (a : Plane) :
    ((tap a : Probe L I Y).read f : Read L A) = Read.tap a f :=
  read_tapSeq hf _

end Probe

/-! ## Joint convexity -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

theorem Interp.cost (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm.cost ≤ (1 - t) • R₀.cost + t • R₁.cost :=
  Internal.Read.Interp.cost h ht

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Shears
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {i : ι B} {u : B} {s : ℝ}
variable {a c : Plane} {S : Shape} {I : Sector}

variable [Costs]

variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)} {f : ∀ i, X i → S.X (L.R i)}

variable {x : ∀ i, X i → S.X (L.S i)}

/-- Pick a stage element matching `x` if available. -/
noncomputable def approxStage (L : LocalModel B p) (i : ι B) (x : B) : L.S i := by
  classical
  exact if h : x ∈ L.S i then ⟨x, h⟩ else 0

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Floor
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

/-! ## Testing at a fresh letter -/

section

variable {ι : Type} {U : Ultrafilter ι} {L : Series U} {I : Sector}
variable {X Y : ι → Type}

abbrev Test (L : Series U) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :=
  Read L (fun i => Env.atom I (X i))

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable {P Q : Probe L I X}

/-- Read probe on fresh letter. -/
abbrev test (P : Probe L I X) : Test L I X := P.read (fun _ => id)

end

/-! ## Query and tap -/

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_SeedBasic
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
variable {b : ℝ}

section Value

variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]

attribute [local instance] OAI.NumberTheory.Beal.Seed.instFintypeIndex
theorem value_integral (x : Seed b) : IsIntegral ℤ (value A x) :=
  Finset.prod_induction _ (IsIntegral ℤ) (fun _ _ => IsIntegral.mul)
    isIntegral_one (fun _ _ => slot_integral A _)

end Value

end Seed
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Gauss
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Cone Gauss

/-- Law class: Bose universality. -/
class UnivBose : Prop where
  μ_eq_of_scale {B : Type} [Field B] [CharZero B] {p p'}
      (L : LocalModel B p) (L' : LocalModel B p') {g} (hg : 0 < g)
      (h : L'.toPriceAt = L.toPriceAt.scale hg) : L.μ = L'.μ
  μ_eq {K A : Type} [Field K] [NumberField K] [Field A] [CharZero A] [IsAlgClosed A]
      {i : K →+* A} {S : Gauss.System i} (hv : S.Valid)
      {v v' t t'} (ht : 0 < t) (ht' : 0 < t') (s : S.Ω v t) (s' : S.Ω v' t')
      {p p'} (L : LocalModel S.B p) (L' : LocalModel S.B p')
      (h : L.toPriceAt = S.lab s) (h' : L'.toPriceAt = S.lab s') :
    L.μ = L'.μ

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_RadialBounds
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable (L : LocalModel B p)
variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]

abbrev radial (I : Sector) (h s : ℝ) := L.ask I 0 (up h) s

abbrev request (I : Sector) (f : ∀ i, X i → L.R i) (h s : ℝ) : Test L.series I X :=
  (radial L I h s).read f

/-- Cost of querying on a particular fresh letter. -/
@[expose] def testPrice (I : Sector) (f : ∀ i, X i → L.R i) (h s : ℝ) : ℝ :=
  Asymptotic.st (request L I f h s).cost

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Slot
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Real Topology Seed

variable [Costs] (L : LocalModel B p) (I : Sector) {h s : ℝ}
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B) (n : ℕ)

abbrev teichLabel (i : ι B) (z : Fin (_root_.OAI.NumberTheory.Beal.Seed.q p n)) : L.R i :=
  L.red i (emb (teich A z))

abbrev slotLabel (i : ι B) (z : Fin (_root_.OAI.NumberTheory.Beal.Seed.q p n)) : L.R i :=
  L.red i (emb (slot A z))

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_SeedTest
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Seed Real Topology
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (L : LocalModel B p) (I : Sector) (emb : A →+* B) {h s b : ℝ}

abbrev seedLabel (b : ℝ) (i : ι B) (x : Seed b) : L.R i :=
  L.red i (emb (Seed.value A x))

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Universality
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter Gauss
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]

variable (A) in
def trial (I : Sector) (b h : ℝ) : Trial A Unit (Seed b) where
  env := Env.atom I (Seed b)
  tap := View.copy 0 id
  S := Unit
  idx _ := Fin (Nat.card (Seed b))
  site _ := up h
  coeff _ k x := (MvPolynomial.X () * MvPolynomial.C (Seed.value A x)) ^ k.val
  sep _ _ hx := hx 0 rfl
  unit _ := ⟨⟨0, Nat.card_pos⟩, fun _ => pow_zero _⟩
  integral _ _ x := pow_mem (mul_mem (intPoly_X ()) (intPoly_C (Seed.value_integral A x))) _

variable [Costs] {s : ℝ}

variable {K : Type} [Field K] [NumberField K] {i : K →+* A} {S : System i}
    (Q : Zoom S) (v : FinPlace K)

def colder (j : Q.I) : LocalModel S.B v.resPrime := (Q.coldLab v).lab j

/-- Potential for the limit of the zoom's cold laboratories. -/
def limitPot (I : Sector) (h s : ℝ) : ℝ :=
  limUnder Q.U (fun j => (colder Q v j).pot I h s)

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Zoom
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter Real MeasureTheory
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable [Costs] (L : LocalModel B p) (I : Sector)

def F (x : ℝ) := L.pot I x 1

open _root_.OAI.NumberTheory.Beal.LocalModel.BoseImpl.Radial

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Descent
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Probe
open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {a b : Plane} {P : Probe L I X} {F G : Probe L I Y}
variable (f : ∀ i, X i →+ Y i)

/-- If `P` is between floor tap and ceiling tap, and reading it is
free on assignments in the kernel of `f`, it descends along `f`. -/
theorem exists_descend (hp : tap a ≤ P) (hc : P ≤ tap b)
    (hab : ∀ r ∈ I, temp r a ≤ temp r b)
    (hk : ∀ (W : World L) (x : W.Val X), W.Has (tap a : Probe L I X) x →
      (∀ i w, f i (x i w) = 0) → W.Has P x) :
    ∃ F : Probe L I Y, tap a ≤ F ∧ F ≤ tap b ∧ F.pull a f = P := by
  refine exists_pull_interval f _ _ (tap_mono hab) ?_ ?_
  · simpa only [pull_tap]
  refine le_iff.mpr fun W x h => ?_
  obtain ⟨hx, hf⟩ := World.has_pull.mp h
  -- Lift the ceiling-tapped image as functions of it, leaving kernel remainder.
  let g := fun i => Function.invFun (f i)
  let z : W.Val X := fun i w => g i (f i (x i w))
  have hz : W.Has (tap b : Probe L I X) z :=
    World.has_tap.mpr ⟨hf.typed.map g, (World.has_tap.mp hf).2.map g⟩
  have hd := hk W (x-z) (hx.sub (hz.mono (tap_mono hab))) (by
    intro i w
    simp only [z, g, Pi.sub_apply, map_sub, sub_eq_zero]
    exact (Function.invFun_eq ⟨_, rfl⟩).symm)
  simpa only [sub_add_cancel] using hd.add (hz.mono hc)

end OAI.NumberTheory.Beal.ProbeCalculus.Probe
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_BoundedProbes
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

namespace BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {I J K : Sector} {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {P Q R : BProbe L I X} {F G : BProbe L I Y}
variable {W : World L} {x : W.Val X} {y : W.Val Y}
variable {κ : Type*} {s : Finset κ}

/-! ## Lattice -/

theorem raw_mono : Monotone (raw : BProbe L I X → _) :=
  fun _ _ => id

theorem raw_finset_sup (hne : s.Nonempty) (p : κ → BProbe L I X) :
    (s.sup p).raw = s.sup' hne (fun i => (p i).raw) := by
  rw [← Finset.sup'_eq_sup hne]
  exact map_finset_sup' (⟨raw, raw_sup⟩ : SupHom _ _) hne p

/-! ## Capacity -/

theorem cap_modular (P Q : BProbe L I X) :
    (P ⊔ Q).cap + (P ⊓ Q).cap = P.cap + Q.cap := by
  apply scale_inj u I
  simp only [map_add, scale_cap, raw_sup, raw_inf, Probe.len_sup_add_len_inf]

theorem cap_sup_le (P Q : BProbe L I X) : (P ⊔ Q).cap ≤ P.cap + Q.cap := by
  rw [← cap_modular]
  exact le_add_of_nonneg_right (cap_nonneg _)

theorem cap_finset_sup_le (s : Finset κ) (p : κ → BProbe L I X) :
    (s.sup p).cap ≤ ∑ i ∈ s, (p i).cap := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (cap_sup_le ..).trans (by gcongr)

theorem defect_raw (P Q : BProbe L I X) :
    P.raw.defect Q.raw = Asymptotic.const u (I.mass * P.defect Q) :=
  (scale_defect P Q).symm

theorem defect_of_ge (h : Q ≤ P) : P.defect Q = P.cap - Q.cap := by
  rw [defect, sup_eq_left.mpr h]

theorem cap_sub_le_defect (P Q : BProbe L I X) :
    P.cap - Q.cap ≤ P.defect Q :=
  sub_le_sub_right (cap_mono le_sup_left) _

theorem defect_triangle (P Q R : BProbe L I X) :
    P.defect R ≤ P.defect Q + Q.defect R := by
  rw [← scale_le u I, map_add, scale_defect, scale_defect, scale_defect]
  exact Probe.defect_triangle _ _ _

theorem defect_sup_right (P Q R : BProbe L I X) :
    (P ⊔ R).defect (Q ⊔ R) ≤ P.defect Q := by
  rw [← scale_le u I, scale_defect, scale_defect]
  exact Probe.defect_sup_right _ _ _

theorem defect_sup {P Q P' Q' : BProbe L I X} :
    (P ⊔ P').defect (Q ⊔ Q') ≤ P.defect Q + P'.defect Q' := by
  refine (defect_triangle _ (Q ⊔ P') _).trans (add_le_add (defect_sup_right _ _ _) ?_)
  rw [sup_comm, sup_comm Q Q']
  exact defect_sup_right _ _ _

theorem defect_finset_sup (s : Finset κ) (p q : κ → BProbe L I X) :
    (s.sup p).defect (s.sup q) ≤ ∑ i ∈ s, (p i).defect (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert, Finset.sup_insert]
    exact defect_sup.trans (by gcongr)

/-! ## Pull -/

section Pull
variable (f : ∀ i, X i →+ Y i)

theorem pull_mono (h : F ≤ G) : F.pull f ≤ G.pull f :=
  Probe.pull_mono f h

theorem defect_pull_le (F G : BProbe L I Y) :
    (F.pull f).defect (G.pull f) ≤ F.defect G := by
  rw [← scale_le u I, scale_defect, scale_defect]
  exact Probe.defect_pull_le _ _ _ _

theorem cap_pull_le (F : BProbe L I Y) : (F.pull f).cap ≤ F.cap := by
  simpa only [pull_bot, defect_bot] using defect_pull_le f F ⊥

theorem cap_pull (F : BProbe L I Y)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull f).cap = F.cap := by
  apply scale_inj u I
  rw [scale_cap, scale_cap, raw_pull]
  simpa only [Probe.cap_zero] using Probe.cap_pull_of_surjective f F.raw F.floor hf

theorem pull_loss_mono (h : F ≤ G) :
    F.cap - (F.pull f).cap ≤ G.cap - (G.pull f).cap := by
  rw [sub_le_sub_iff, add_comm, ← sub_le_sub_iff,
    ← defect_of_ge h, ← defect_of_ge (pull_mono f h)]
  exact defect_pull_le _ _ _

theorem cap_pull_sub (h : F ≤ G) (hs : (G.pull f).cap = G.cap) :
    (F.pull f).cap = F.cap :=
  le_antisymm (cap_pull_le ..)
    (sub_nonpos.mp (by simpa only [hs, sub_self] using pull_loss_mono f h))

end Pull

theorem pull_add_le (F : BProbe L I Y) (f g : ∀ i, X i →+ Y i) :
    F.pull (f + g) ≤ F.pull f ⊔ F.pull g := by
  refine le_iff.mpr fun W x hx => ?_
  rw [raw_sup, World.has_sup, has_pull, has_pull] at hx
  exact has_pull.mpr ⟨hx.1.1, hx.1.2.add hx.2.2⟩

/-! ## Ceilings -/

variable {t t' : ℝ}

theorem Ceil.of_le (h : Q.Ceil t) (hp : P ≤ Q) : P.Ceil t :=
  (raw_mono hp).trans h

/-! ## Cooling down to the floor -/

theorem cool_finset_sup (s : Finset κ) (p : κ → BProbe L I X) (t : ℝ) :
    (s.sup p).cool t = s.sup (fun i => (p i).cool t) :=
  through_sup (fun P => cool P t) (fun _ _ => cool_sup ..) (cool_bot _) s p

theorem shift_cool (P : BProbe L I X) (h : 0 ≤ t) :
    (P.cool t).raw.shift (up t) = P.raw ⊔ Probe.tap (up t) := by
  rw [raw_cool P h, Probe.shift_sup, Probe.shift_shift, neg_add_cancel, Probe.shift_zero,
    Probe.shift_tap, zero_add]

theorem defect_up (P : BProbe L I X) (h : 0 ≤ t) :
    P.raw.defect (Probe.tap (up t)) = scale u I (P.cool t).cap := by
  rw [Probe.defect, ← shift_cool P h, Probe.len_shift, add_sub_cancel_right, scale_cap]

end BProbe

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Radial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {a b t : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}

lemma Radial.sup (hf : Radial a f) (hg : Radial a g) :
    Radial a (fun r => max (f r) (g r)) :=
  max_self a ▸ hf.sup₂ hg

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Coefficients
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
variable {P Q : BProbe L I X}
variable {κ : Type*} {s : Finset κ}

namespace ProbeCalculus.BProbe

/-- Closed under pull by arbitrary sequences of scalars. -/
def Stable (P : BProbe L I X) : Prop :=
  ∀ c : ∀ i, X i, P.pull (fun i => .mulLeft (c i)) ≤ P

theorem Stable.sup (h : P.Stable) (h' : Q.Stable) : (P ⊔ Q).Stable :=
  fun c => (pull_sup ..).trans_le (sup_le_sup (h c) (h' c))

theorem stable_finset_sup {p : κ → BProbe L I X} (h : ∀ i ∈ s, (p i).Stable) :
    (s.sup p).Stable :=
  fun c => (pull_finset_sup ..).trans_le (Finset.sup_mono_fun fun i hi => h i hi c)

theorem Stable.pull {Y : ι → Type} [∀ i, CommRing (Y i)] [∀ i, Finite (Y i)]
    (h : P.Stable) (f : ∀ i, Y i →+* X i) :
    (P.pull (fun i => (f i).toAddMonoidHom)).Stable := by
  intro c
  refine le_trans ?_ (pull_mono _ (h fun i => f i (c i)))
  rw [pull_pull, pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun i x => map_mul (f i) _ _)).le

theorem Stable.pull_mul (h : P.Stable) (c : ∀ i, X i) :
    (P.pull (fun i => .mulLeft (c i))).Stable := by
  intro d
  refine le_trans ?_ (pull_mono _ (h d))
  rw [pull_pull, pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun _ _ => mul_left_comm ..)).le

end ProbeCalculus.BProbe

namespace Jets.Coeff
open ProbeCalculus.BProbe

variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {a b : R}

theorem star_mono (a : R) (h : P ≤ Q) : C.star a P ≤ C.star a Q :=
  pull_mono _ h

theorem star_le (h : P.Stable) (a : R) : C.star a P ≤ P :=
  h _

theorem stable_star (h : P.Stable) (a : R) : (C.star a P).Stable :=
  h.pull_mul _

theorem star_sup (a : R) (P Q : BProbe L I X) :
    C.star a (P ⊔ Q) = C.star a P ⊔ C.star a Q :=
  pull_sup ..

theorem star_finset_sup (a : R) (s : Finset κ) (p : κ → BProbe L I X) :
    C.star a (s.sup p) = s.sup (fun i => C.star a (p i)) :=
  pull_finset_sup ..

theorem cool_star (a : R) (P : BProbe L I X) (t : ℝ) :
    (C.star a P).cool t = C.star a (P.cool t) :=
  cool_pull ..

theorem star_mul (a b : R) (P : BProbe L I X) :
    C.star (a*b) P = C.star b (C.star a P) := by
  unfold star
  rw [pull_pull]
  refine pull_congr _ ?_
  filter_upwards [C.mul a b] with i h x
  rw [AddMonoidHom.coe_comp, Function.comp_apply, act_apply, act_apply, act_apply,
    h, mul_assoc]

theorem star_swap (a b : R) (P : BProbe L I X) :
    C.star a (C.star b P) = C.star b (C.star a P) := by
  rw [← star_mul, mul_comm, star_mul]

theorem star_anti (h : P.Stable) (hd : a ∣ b) : C.star b P ≤ C.star a P := by
  obtain ⟨_, rfl⟩ := hd
  rw [star_mul]
  exact C.star_le (C.stable_star h _) _

theorem kill_dvd (h : C.star a P = ⊥) (hd : a ∣ b) : C.star b P = ⊥ := by
  obtain ⟨_, rfl⟩ := hd
  rw [star_mul, h, star_bot]

theorem kill_down (h : P ≤ Q) (hk : C.star a Q = ⊥) : C.star a P = ⊥ :=
  le_bot_iff.mp ((C.star_mono a h).trans_eq hk)

theorem star_add (a b : R) (P : BProbe L I X) :
    C.star (a+b) P ≤ C.star a P ⊔ C.star b P := by
  refine (pull_congr _ ?_).trans_le (pull_add_le _ _ _)
  filter_upwards [C.add a b] with i h x
  simp [act_apply, h, add_mul]

theorem star_sum (s : Finset κ) (f : κ → R) (P : BProbe L I X) :
    C.star (∑ i ∈ s, f i) P ≤ s.sup (fun i => C.star (f i) P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (C.star_add _ _ _).trans (sup_le_sup le_rfl ih)

theorem kill_sum (s : Finset κ) (f : κ → R) (h : ∀ i ∈ s, C.star (f i) P = ⊥) :
    C.star (∑ i ∈ s, f i) P = ⊥ :=
  le_bot_iff.mp <| (C.star_sum _ _ _).trans (Finset.sup_le fun i hi => (h i hi).le)

theorem star_congr (h : C.star (a-b) P = ⊥) : C.star a P = C.star b P := by
  have aux (a b : R) (h : C.star (a-b) P = ⊥) : C.star a P ≤ C.star b P := by
    simpa only [sub_add_cancel, h, bot_sup_eq] using C.star_add (a-b) b P
  exact le_antisymm (aux a b h) (aux b a (C.kill_dvd h (by rw [← neg_sub a b, dvd_neg])))

/-! ## Kernel -/

theorem has_ker {W : World L} {x : W.Val X} :
    W.Has (C.ker a P).raw x ↔
      ∃ y : W.Val X, W.Has (Probe.tap 0 : Probe L I X) y ∧
        W.Has P.raw (fun i w => x i w - C.rep a i * y i w) :=
  World.has_transfer

theorem ker_le (a : R) (P : BProbe L I X) : C.ker a P ≤ P :=
  (C.le_ker.mp le_rfl).1

theorem ker_mono (a : R) (h : P ≤ Q) : C.ker a P ≤ C.ker a Q :=
  C.le_ker.mpr ⟨(C.ker_le _ _).trans h, C.kill_ker ..⟩

theorem ker_interval (hl : C.ker a Q ≤ P) (hu : P ≤ Q) :
    C.ker a P = C.ker a Q :=
  le_antisymm (C.ker_mono a hu) (C.le_ker.mpr ⟨hl, C.kill_ker ..⟩)

theorem ker_dvd (hd : a ∣ b) (P : BProbe L I X) : C.ker a P ≤ C.ker b P :=
  C.le_ker.mpr ⟨C.ker_le _ _, C.kill_dvd (C.kill_ker ..) hd⟩

/-! ## Loss -/

theorem cap_star (a : R) (P : BProbe L I X) : (C.star a P).cap = P.cap - C.loss a P :=
  (sub_sub_cancel ..).symm

theorem cap_ker (a : R) (P : BProbe L I X) :
    (C.ker a P).cap = C.loss a P := by
  unfold loss
  rw [← defect_bot (C.star a P)]
  apply scale_inj u I
  rw [map_sub, scale_cap, scale_cap, scale_defect]
  exact Probe.len_transfer _ _ le_rfl

theorem cap_add (a : R) (P : BProbe L I X) :
    (C.star a P).cap + (C.ker a P).cap = P.cap := by
  rw [cap_ker, loss, add_sub_cancel]

theorem loss_of_kill (h : C.star a P = ⊥) : C.loss a P = P.cap := by simp [loss, h]

theorem loss_eq_defect (a : R) (h : P.Stable) :
    C.loss a P = P.defect (C.star a P) :=
  (defect_of_ge (C.star_le h a)).symm

theorem loss_mul_eq (a b : R) (P : BProbe L I X) :
    C.loss (a*b) P = C.loss a P + C.loss b (C.star a P) := by
  rw [loss, loss, loss, star_mul, sub_add_sub_cancel]

theorem loss_mul (h : P.Stable) (a b : R) :
    C.loss (a*b) P ≤ C.loss a P + C.loss b P := by
  rw [loss_mul_eq]
  exact add_le_add le_rfl (pull_loss_mono _ (C.star_le h _))

theorem loss_mul_of_le (h : P.Stable) (hle : C.ker b P ≤ C.star a P) :
    C.loss (a*b) P = C.loss a P + C.loss b P := by
  rw [loss_mul_eq, ← cap_ker C b, C.ker_interval hle (C.star_le h _), cap_ker]

theorem loss_pow (h : P.Stable) (a : R) (n : ℕ) :
    C.loss (a^n) P ≤ n * C.loss a P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (C.loss_mul h ..).trans (add_le_add ih le_rfl)

theorem loss_finset_sup (s : Finset κ) (p : κ → BProbe L I X)
    (h : ∀ i ∈ s, (p i).Stable) (a : R) :
    C.loss a (s.sup p) ≤ ∑ i ∈ s, C.loss a (p i) := by
  rw [C.loss_eq_defect _ (stable_finset_sup h), star_finset_sup]
  exact (defect_finset_sup ..).trans_eq
    (Finset.sum_congr rfl fun i hi => (C.loss_eq_defect _ (h i hi)).symm)

/-! ## Full rank -/

/-- A nilpotent attaining full rank (morally, with all Jordan blocks
of maximal size). -/
structure Full (x : R) (n : ℕ) (P : BProbe L I X) : Prop where
  stable : P.Stable
  nilp : C.star (x^n) P = ⊥
  rank : P.cap = n * C.loss x P

namespace Full

variable {C} {x : R} {n : ℕ} (h : C.Full x n P)
variable {i j : ℕ}
include h

theorem loss_pow_eq (hi : i ≤ n) : C.loss (x^i) P = i * C.loss x P := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  apply le_antisymm (C.loss_pow h.stable ..)
  apply le_of_add_le_add_right (a := j * C.loss x P)
  rw [← add_mul, ← Nat.cast_add, ← h.rank, ← C.loss_of_kill h.nilp, pow_add]
  exact (C.loss_mul h.stable ..).trans (add_le_add le_rfl (C.loss_pow h.stable ..))

theorem ker_pow (hi : i ≤ n) : C.ker (x^i) P = C.star (x^(n-i)) P := by
  symm
  refine eq_of_cap_le (C.le_ker.mpr ⟨C.star_le h.stable _, ?_⟩) ?_
  · rw [← star_mul, ← pow_add, Nat.sub_add_cancel hi, h.nilp]
  rw [cap_ker, cap_star, h.loss_pow_eq hi, h.loss_pow_eq (Nat.sub_le ..),
    Nat.cast_sub hi, h.rank, sub_mul, sub_sub_cancel]

/-- In the lower half the kernel is contained in the image. -/
theorem ker_le_star (hi : 2*i ≤ n) : C.ker (x^i) P ≤ C.star (x^i) P := by
  rw [h.ker_pow (by omega : i ≤ n)]
  exact C.star_anti h.stable (pow_dvd_pow _ (by omega))

theorem loss_mul_eq_of_dvd (hi : 2*i ≤ n) (hd : a*b ∣ x^i) :
    C.loss (a*b) P = C.loss a P + C.loss b P :=
  C.loss_mul_of_le h.stable <| calc
    _ ≤ C.ker (x^i) P := C.ker_dvd (dvd_of_mul_left_dvd hd) _
    _ ≤ _ := (h.ker_le_star hi).trans (C.star_anti h.stable (dvd_of_mul_right_dvd hd))

theorem loss_prod_eq_of_dvd (hi : 2*i ≤ n) (s : Finset κ) (f : κ → R)
    (hd : (∏ i ∈ s, f i) ∣ x^i) :
    C.loss (∏ i ∈ s, f i) P = ∑ i ∈ s, C.loss (f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hk ih =>
    rw [Finset.prod_insert hk] at hd
    rw [Finset.prod_insert hk, Finset.sum_insert hk,
      h.loss_mul_eq_of_dvd hi hd, ih (dvd_of_mul_left_dvd hd)]

/-- Formula for the kernel of a factor. -/
theorem ker_factor (hi : 2*i ≤ n) (he : b*a = x^i) :
    C.ker a P = C.star (x^(n-i)*b) P := by
  have hi' : i ≤ n := by omega
  symm
  refine eq_of_cap_le (C.le_ker.mpr ⟨C.star_le h.stable _, ?_⟩) ?_
  · rw [← star_mul, mul_assoc, he, ← pow_add, Nat.sub_add_cancel hi', h.nilp]
  rw [cap_ker, cap_star, le_sub_iff_add_le', h.rank]
  refine (add_le_add (C.loss_mul h.stable ..) le_rfl).trans ?_
  rw [add_assoc, ← h.loss_mul_eq_of_dvd hi (dvd_of_eq he), he,
    h.loss_pow_eq hi', h.loss_pow_eq (Nat.sub_le ..), Nat.cast_sub hi',
    sub_mul, sub_add_cancel]

end Full

end Jets.Coeff

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Strip
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open Profile MeasureTheory Filter

variable {p : Nat.Primes}
variable {b : Budget p} {D D' : Band} {t r : ℝ}

namespace Strip

variable {f g k : Strip b}

/-! ## Support and energy -/

theorem On.mono (h : g.On D) (hle : D ≤ D') : g.On D' :=
  fun _ hr => h (mt (@hle _) hr)

theorem exists_on (g : Strip b) : ∃ D, g.On D := by
  obtain ⟨l, u, hl, hlu, hu⟩ := g.win.band.compactRange
  refine ⟨⟨l, u+1, hl, hlu.trans (lt_add_one _)⟩, on_of_pos fun r hr hd => ?_⟩
  by_contra h
  have hm := hu (a := r) ⟨hr, h⟩
  exact hd ⟨hm.1, hm.2.trans_lt (lt_add_one _)⟩

theorem Ceil.mono {u : ℝ} (h : g.Ceil t) (hle : t ≤ u) : g.Ceil u :=
  fun r hr => (h r hr).trans hle

theorem Low.mono {E E' : ℝ} (h : g.Low E) (hle : E ≤ E') : g.Low E' :=
  fun r hr => (h r hr).trans hle

theorem On.low (h : g.On D) (hc : g.Ceil t) : g.Low (D.hi * t) := by
  intro r hr
  by_cases hd : r ∈ D
  · exact mul_le_mul hd.2.le (hc r hr) (g.nonneg _) D.hi_pos.le
  · rw [h hd, mul_zero]
    exact mul_nonneg D.hi_pos.le hc.nonneg

/-! ## Lattice -/

theorem le_of_pos (h : ∀ r, 0 < r → f r ≤ g r) : f ≤ g := by
  refine le_def.mpr fun r => ?_
  rcases lt_or_ge 0 r with hr | hr
  · exact h r hr
  · rw [f.off hr, g.off hr]

theorem On.of_le (h : g.On D) (hle : f ≤ g) : f.On D :=
  fun {r} hr => ((hle r).trans_eq (h hr)).antisymm (f.nonneg r)

instance instLattice : Lattice (Strip b) :=
  Function.Injective.lattice val (fun _ _ => Strip.ext)
    .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem disjoint_iff : Disjoint f g ↔ ∀ r, f r = 0 ∨ g r = 0 := by
  rw [disjoint_iff_inf_le, le_def]
  exact forall_congr' fun r => by
    rw [inf_apply, bot_apply, min_le_iff, (f.nonneg r).ge_iff_eq',
      (g.nonneg r).ge_iff_eq']

theorem On.disjoint (h : f.On D) (h' : g.On D')
    (hd : Disjoint (D : Set ℝ) (D' : Set ℝ)) : Disjoint f g := by
  refine disjoint_iff.mpr fun r => ?_
  by_cases hr : r ∈ D
  · exact .inr (h' (Set.disjoint_left.mp hd hr))
  · exact .inl (h hr)

/-! ## Operations -/

/-- Construct from a window profile, enforcing the energy budget. -/
def clip (b : Budget p) (φ : ℝ → ℝ) (hφ : Window 0 φ) : Strip b where
  val r := if 0 < r then min (φ r) (b.energy / r) else 0
  win := hφ.of_le
    (Measurable.ite measurableSet_Ioi
      (hφ.measurable.min (measurable_const.div measurable_id')) measurable_const)
    (fun r hr => by
      rw [ite_eq_left hr]
      exact le_min (hφ.le hr) (div_nonneg b.pos.le hr.le))
    (fun r hr => by rw [ite_eq_left hr]; exact min_le_left ..)
  low hr := by rw [ite_eq_left hr, ← le_div_iff₀' hr]; exact min_le_right ..
  off hr := ite_eq_right hr.not_gt

theorem clip_apply {φ : ℝ → ℝ} {hφ : Window 0 φ} (hr : 0 < r) :
    clip b φ hφ r = min (φ r) (b.energy / r) := ite_eq_left hr

theorem clip_of_low {φ : ℝ → ℝ} {hφ : Window 0 φ} (hr : 0 < r)
    (h : r * φ r ≤ b.energy) :
    clip b φ hφ r = φ r := by
  rw [clip_apply hr, min_eq_left ((le_div_iff₀' hr).mpr h)]

/-- Rectangle on a band, with clipping. -/
def rect (b : Budget p) (D : Band) (t : ℝ) : Strip b :=
  clip b (D.up 0 t) (D.window_up ..)

theorem le_rect (ht : 0 ≤ t) :
    g ≤ rect b D t ↔ g.On D ∧ g.Ceil t := by
  constructor
  · intro h
    have le (r) (hr : 0 < r) : g r ≤ D.up 0 t r :=
      (h r).trans (by rw [rect, clip_apply hr]; exact min_le_left ..)
    constructor
    · refine on_of_pos fun r hr hd =>
        ((le r hr).trans_eq (D.up_of_notMem _ _ hd)).antisymm (g.nonneg r)
    · intro r hr
      refine (le r hr).trans ?_
      by_cases hd : r ∈ D
      · rw [D.up_of_mem _ _ hd, max_eq_right ht]
      · rwa [D.up_of_notMem _ _ hd]
  · rintro ⟨ho, hc⟩
    refine le_of_pos fun r hr => ?_
    rw [rect, clip_apply hr]
    refine le_min ?_ ((le_div_iff₀' hr).mpr (g.low hr))
    by_cases hd : r ∈ D
    · rw [D.up_of_mem _ _ hd, max_eq_right ht]
      exact hc r hr
    · rw [D.up_of_notMem _ _ hd, ho hd]

theorem rect_flat (ht : 0 ≤ t) (he : D.hi * t ≤ b.energy) :
    (rect b D t).Flat D t := by
  refine ⟨ht, fun r hr => clip_of_low hr ?_⟩
  by_cases hd : r ∈ D
  · rw [D.up_of_mem _ _ hd, max_eq_right ht]
    exact (mul_le_mul_of_nonneg_right hd.2.le ht).trans he
  · rw [D.up_of_notMem _ _ hd, mul_zero]
    exact b.pos.le

/-- Decrease height by t (if positive). -/
def cool (g : Strip b) (t : ℝ) : Strip b :=
  g.lower (fun r => max 0 (g r - max t 0))
    (measurable_const.max (g.measurable.sub measurable_const))
    (fun r _ => ⟨le_max_left .., max_le (g.nonneg r) (sub_le_self _ (le_max_right ..))⟩)
    (fun _ hr => by simp [g.off hr])

theorem cool_apply (g : Strip b) (ht : 0 ≤ t) (r : ℝ) :
    g.cool t r = max 0 (g r - t) := by
  simp [cool, lower, max_eq_left ht]

theorem tilt_le (g : Strip b) (t : ℝ) : g.tilt t ≤ g :=
  fun r => max_le (g.nonneg r) (sub_le_self _ (le_max_right ..))

theorem tilt_eq_bot (h : g.Low t) : g.tilt t = ⊥ := by
  have ht : 0 ≤ t := (mul_nonneg zero_le_one (g.nonneg 1)).trans (h 1 one_pos)
  refine ext_pos fun r hr => ?_
  rw [tilt_apply g ht hr, bot_apply, max_eq_left_iff, sub_nonpos, le_div_iff₀' hr]
  exact h r hr

/-! ## Partitions -/

def cut (g : Strip b) (D : Band) : Strip b :=
  g.lower ((D : Set ℝ).indicator g) (g.measurable.indicator D.measurableSet)
    (fun r _ => by
      by_cases hd : r ∈ (D : Set ℝ)
      · rw [Set.indicator_of_mem hd]; exact ⟨g.nonneg _, le_rfl⟩
      · rw [Set.indicator_of_notMem hd]; exact ⟨le_rfl, g.nonneg _⟩)
    (fun r hr => Set.indicator_of_notMem (fun hd => hr.not_gt (D.mem_pos hd)) _)

theorem cut_on (g : Strip b) (D : Band) : (g.cut D).On D :=
  fun _ hd => Set.indicator_of_notMem hd _

theorem cut_of_mem (g : Strip b) (hr : r ∈ D) : g.cut D r = g r :=
  Set.indicator_of_mem (show r ∈ (D : Set ℝ) from hr) _

theorem cut_le (g : Strip b) (D : Band) : g.cut D ≤ g := by
  intro r
  by_cases hd : r ∈ D
  · exact (g.cut_of_mem hd).le
  · exact (g.cut_on D hd).trans_le (g.nonneg _)

/-- Supported on a fundamental period. -/
def Simple (g : Strip b) : Prop := ∃ D, Period p D ∧ g.On D

def period (p : Nat.Primes) (l : ℝ) (hl : 0 < l) : Band :=
  ⟨l, p.val*l, hl, lt_mul_of_one_lt_left hl (prime_gt _)⟩

theorem On.simple (h : g.On D) (hD : D.hi ≤ p.val * D.lo) : g.Simple :=
  ⟨period p _ D.pos, rfl, h.mono (by exact Band.le_iff.mpr ⟨le_rfl, hD⟩)⟩

/-- Reduce a property respecting disjoint joins to simple support. -/
theorem induction_simple {motive : Strip b → Prop}
    (base : ∀ g : Strip b, g.Simple → motive g)
    (step : ∀ f g, Disjoint f g → motive f → motive g → motive (f ⊔ g))
    (g : Strip b) : motive g := by
  obtain ⟨D, hg⟩ := g.exists_on
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (D.hi / D.lo) (prime_gt p)
  rw [div_lt_iff₀ D.pos] at hn
  induction n generalizing D g with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (lt_asymm D.lt hn).elim
  | succ n ih =>
    rcases le_or_gt D.hi (p.val * D.lo) with h | h
    · exact base g (hg.simple h)
    let A := period p _ D.pos
    let B : Band := ⟨A.hi, D.hi, A.hi_pos, h⟩
    have he : g = g.cut A ⊔ g.cut B := by
      refine le_antisymm (fun r => ?_) (sup_le (cut_le _ _) (cut_le _ _))
      by_cases hd : r ∈ D
      · rw [sup_apply]
        rcases lt_or_ge r A.hi with hl | hr
        · exact le_max_of_le_left (g.cut_of_mem (D := A) ⟨hd.1, hl⟩).ge
        · exact le_max_of_le_right (g.cut_of_mem (D := B) ⟨hr, hd.2⟩).ge
      · exact (hg hd).trans_le (nonneg ..)
    rw [he]
    refine step _ _ ?_ (base _ ⟨A, rfl, cut_on _ _⟩) (ih _ _ (cut_on _ _) ?_)
    · exact (g.cut_on A).disjoint (g.cut_on B) <|
        Set.disjoint_left.mpr fun _ ha hb => ha.2.not_ge hb.1
    · rwa [pow_succ, mul_assoc] at hn

/-! ## Area -/

theorem integral (g : Strip b) : Integrable g logHaar := by
  simpa only [sub_zero] using g.win.logIntegrable

theorem Chord.area (h : Chord t f g k) :
    k.area = (1-t) * f.area + t * g.area := by
  unfold Strip.area
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (f.integral.const_mul _) (g.integral.const_mul _)]
  exact integral_congr_ae (logHaar_ae_pos.mono h.2)

theorem area_sup (h : Disjoint f g) : (f ⊔ g).area = f.area + g.area := by
  rw [area, area, area, ← integral_add f.integral g.integral]
  refine congrArg (fun l : ℝ → ℝ => ∫ r, l r ∂logHaar) <| funext fun r => ?_
  rw [sup_apply]
  rcases disjoint_iff.mp h r with hr | hr
  · rw [hr, zero_add, max_eq_right (g.nonneg _)]
  · rw [hr, add_zero, max_eq_left (f.nonneg _)]

/-! ## Interpolating with a complement -/

/-- Blend to a tiny rectangle. -/
theorem reflect (h : g.On D) {E : ℝ} (hE : 0 < E) :
    ∃ (f k : Strip b) (t u : ℝ), f.On D ∧ 0 < t ∧ Chord t f g k ∧
      k.Flat D u ∧ k.Low E := by
  let v := min E b.energy / D.hi
  have hv : 0 < v := div_pos (lt_min hE b.pos) D.hi_pos
  have ⟨hvE, hvb⟩ : D.hi * v ≤ E ∧ D.hi * v ≤ b.energy := by
    rw [← le_min_iff, mul_div_cancel₀ _ D.hi_pos.ne']
  let r := rect b D v
  have hr : r.Flat D v := rect_flat hv.le hvb
  obtain ⟨M, hM⟩ := g.win.bdd
  let a := v / max M 1
  have hm : 0 < max M 1 := lt_max_of_lt_right one_pos
  have ha : 0 < a := div_pos hv hm
  have ha1 : 0 < 1 + a := add_pos one_pos ha
  have ag (x : ℝ) (hx : 0 < x) : a * g x ≤ r x := by
    by_cases hd : x ∈ D
    · rw [hr.of_mem hd]
      refine (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 1)) ha.le).trans_eq ?_
      exact div_mul_cancel₀ _ hm.ne'
    · rw [h hd, mul_zero, hr.onBand hd]
  let f := r.lower (fun x => r x - a * g x)
    (r.measurable.sub (measurable_const.mul g.measurable))
    (fun x hx => ⟨sub_nonneg.mpr (ag x hx),
      sub_le_self _ (mul_nonneg ha.le (g.nonneg _))⟩)
    (fun _ hx => by rw [r.off hx, g.off hx, mul_zero, sub_zero])
  have hf : f.On D :=
    hr.onBand.of_le (fun _ => sub_le_self _ (mul_nonneg ha.le (g.nonneg _)))
  let k := r.lower (fun x => r x / (1+a))
    (r.measurable.div_const _)
    (fun x _ => ⟨div_nonneg (r.nonneg _) ha1.le,
      div_le_self (r.nonneg _) (le_add_of_nonneg_right ha.le)⟩)
    (fun _ hx => by rw [r.off hx, zero_div])
  let t := a / (1+a)
  have ht : 0 < t := div_pos ha ha1
  refine ⟨f, k, t, v / (1+a), hf, ht, ⟨⟨ht.le, (div_le_one ha1).mpr
    (le_add_of_nonneg_left zero_le_one)⟩, ?_⟩, ⟨(div_pos hv ha1).le, ?_⟩, ?_⟩
  · intro x _
    change r x / _ = (_ - a / _) * (r x - a * g x) + a / _ * g x
    field_simp
    ring
  · intro x _
    change r x / _ = _
    by_cases hd : x ∈ D
    · rw [D.up_of_mem _ _ hd, hr.of_mem hd, max_eq_right (div_pos hv ha1).le]
    · rw [D.up_of_notMem _ _ hd, hr.onBand hd, zero_div]
  · intro x hx
    refine le_trans ?_ ((hr.onBand.low hr.ceil).mono hvE x hx)
    exact mul_le_mul_of_nonneg_left
      (div_le_self (r.nonneg x) (le_add_of_nonneg_right ha.le)) hx.le

end Strip
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Curved
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Profile Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}

namespace ProbeCalculus.BProbe

variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]

/-- Reading a bounded probe on an atomic alphabet. -/
def read (P : BProbe L I X) (g : ∀ i, Z i → X i) :
    Read L (fun i => Env.atom I (Z i)) :=
  P.raw.read g

omit [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] in
theorem atom_typed {g : ∀ i, Z i → X i} :
    ∀ᶠ i in u, (Env.atom I (Z i)).Typed I (g i) :=
  Eventually.of_forall fun _ => Env.typed_atom

theorem sees_read {W : World L} {z : W.Val Z} {P : BProbe L I X} {g : ∀ i, Z i → X i} :
    W.Sees (P.read g) z ↔
      W.Assigns (fun i => Env.atom I (Z i)) z ∧ W.Has P.raw (fun i w => g i (z i w)) :=
  World.sees_read atom_typed

theorem cost_read_id (P : BProbe L I X) :
    (P.read (fun _ => id)).cost = scale u I P.cap := by
  simpa only [read, Probe.cost_read_id, raw_bot, defect_bot] using
    (scale_defect P ⊥).symm

theorem read_pull (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) (g : ∀ i, Z i → X i) :
    (P.pull f).read g = P.read (fun i z => f i (g i z)) := by
  refine Read.ext fun W z hz => ?_
  obtain ⟨ht, ha⟩ := World.assigns_atom.mp hz
  rw [sees_read, sees_read, has_pull, World.has_tap, and_iff_right (ht.map g),
    and_iff_right (ha.map g)]

end ProbeCalculus.BProbe

namespace Jets

open ProbeCalculus.BProbe

variable {p : Nat.Primes} {b : Budget p}
variable {D : Band} {t E : ℝ} {f g k : Strip b}

namespace Curved

variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Strip b → BProbe L I X}

theorem pull (h : Curved P) (e : ∀ i, Y i →+ X i) : Curved (fun g => (P g).pull e) := by
  intro t f g k hc Z _ _ z
  change Read.Interp t (read _ z) (read _ z) (read _ z)
  rw [read_pull, read_pull, read_pull]
  exact h hc _

theorem cap_convex (h : Curved P) (hc : Strip.Chord t f g k) :
    (P k).cap ≤ (1-t) * (P f).cap + t * (P g).cap := by
  rw [← scale_le u I, map_add, ← smul_eq_mul, map_smul, ← smul_eq_mul, map_smul,
    ← cost_read_id, ← cost_read_id, ← cost_read_id]
  exact (h hc _).cost hc.1

/-- If capacity is bounded by a multiple of area and saturates on
tiny rectangles covering a period, then it saturates on any profile
supported in a period. -/
theorem saturation (h : Curved P) (c : ℝ) (hE : 0 < E)
    (upper : ∀ g, (P g).cap ≤ c * g.area)
    (lower : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      c * g.area ≤ (P g).cap)
    (hs : g.Simple) : (P g).cap = c * g.area := by
  obtain ⟨D, hd, ho⟩ := hs
  obtain ⟨f, k, t, _, _, ht, hc, hf, hl⟩ := Strip.reflect ho hE
  apply (upper g).antisymm
  by_contra! hlt
  refine lt_irrefl (c * k.area) <| calc
    _ ≤ (P k).cap := lower _ hd hf hl
    _ ≤ _ := h.cap_convex hc
    _ < (1-t) * (c * f.area) + t * (c * g.area) :=
      add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (upper _) (sub_nonneg.mpr hc.1.2))
        (mul_lt_mul_of_pos_left hlt ht)
    _ = _ := by rw [hc.area]; ring

end Curved

variable {K : Type} [Field K] [NumberField K]
variable {P : Prism p K} (T : Frame L P b)

theorem cap_tap_prime (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (m : ℕ) (ht : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => ModO K (p.val ^ m))).cap =
      m * (Module.finrank ℚ K * (Real.log p.val * t)) := by
  rw [cap_tap ht, ModO.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  ring

namespace Frame

variable (I)

theorem stable_F (g : Strip b) : (T.F I g).Stable := T.stable I g

theorem F_sup (f g : Strip b) : T.F I (f ⊔ g) = T.F I f ⊔ T.F I g :=
  T.sup_F I (fun _ _ => rfl)

theorem F_mono : Monotone (T.F I) :=
  fun _ _ h => sup_eq_right.mp ((T.F_sup ..).symm.trans (congrArg _ (sup_eq_right.mpr h)))

theorem cap_split (hd : Disjoint f g) {A B : BProbe L I T.X}
    (ha : A ≤ T.F I f) (hb : B ≤ T.F I g) :
    (A ⊔ B).cap = A.cap + B.cap := by
  have hf := cap_modular (T.F I f) (T.F I g)
  rw [← F_sup, cap_F, cap_F, cap_F, Strip.area_sup hd, mul_add, mul_add,
    add_eq_left] at hf
  have := (cap_mono (inf_le_inf ha hb)).trans_eq hf
  rw [← cap_modular, this.antisymm (cap_nonneg _), add_zero]

theorem saturation {A : Strip b → BProbe L I T.X}
    (curved : Curved A)
    (sub : ∀ g, A g ≤ T.F I g) (sup : ∀ f g, A (f ⊔ g) = A f ⊔ A g)
    (c : ℝ) (hE : 0 < E)
    (upper : ∀ g, (A g).cap ≤ c * g.area)
    (lower : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      c * g.area ≤ (A g).cap)
    (g : Strip b) : (A g).cap = c * g.area := by
  refine Strip.induction_simple (fun _ => curved.saturation c hE upper lower) ?_ g
  intro f g hd hf hg
  rw [sup, T.cap_split I hd (sub _) (sub _), hf, hg, Strip.area_sup hd, mul_add]

theorem cap_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.ghost s I g).cap = g.area := by
  rw [← one_mul g.area]
  exact T.saturation I (T.interp_ghost hs I) (T.ghost_le hs I)
    (fun _ _ => T.sup_ghost hs I fun _ _ => rfl) 1
    (div_pos (log_prime_pos p) (pow_pos (one_pos.trans (prime_gt p)) s.1))
    (fun g => (T.cap_ghost_le hs I g).trans_eq (one_mul _).symm)
    (fun g _ _ hd hf hl => (one_mul _).trans_le (T.le_cap_ghost hs I g hd hf hl)) g

theorem F_cool (g : Strip b) (ht : 0 ≤ t) :
    (T.F I g).cool t = T.F I (g.cool t) :=
  T.cool_F I ht (fun _ _ => g.cool_apply ht _)

theorem star_F {c : P.R} (s : Slot p K) (hc : P.isTeich c) (hn : c ≠ 0)
    (g : Strip b) :
    T.C.star c (T.F I g) = T.F I (g.tilt (P.w s c)) :=
  T.teich I s hc hn (fun _ hr => g.tilt_apply (P.w_nonneg ..) hr)

/-- Literal map (additively). -/
def lit (i : ι) : ModO K (p.val ^ b.n) →+ T.X i :=
  (T.literal i).toAddMonoidHom

theorem cap_lit_F (hs : g.Simple) :
    ((T.F I g).pull T.lit).cap = (T.F I g).cap := by
  rw [cap_F, ← mul_assoc]
  apply Curved.saturation (Curved.pull (T.interp_F I) T.lit) _ (log_prime_pos p) _ _ hs
  · intro g
    rw [mul_assoc, ← T.cap_F I]
    exact cap_pull_le ..
  · intro f D t hd hf hl
    have he : (T.F I f).pull T.lit = _ := T.saturate I f hd hf hl
    rw [he, cap_tap_prime K p b.n hf.1, hf.area, hd.len, mul_assoc]

variable {I}

theorem cap_lit {A : BProbe L I T.X} (hs : g.Simple) (ha : A ≤ T.F I g) :
    (A.pull T.lit).cap = A.cap :=
  cap_pull_sub _ ha (T.cap_lit_F I hs)

theorem lit_star (a : 𝓞 K) (A : BProbe L I T.X) :
    (T.C.star (P.of a) A).pull T.lit =
      (A.pull T.lit).pull (fun _ => .mulLeft (modO _ a)) := by
  rw [Coeff.star, pull_pull, pull_pull]
  refine pull_congr _ ?_
  filter_upwards [T.compatible a] with i h x
  change T.C.rep (P.of a) i * T.literal i x = T.literal i (modO _ a * x)
  rw [map_mul, h]

end Frame
end Jets
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_FullRank
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.atShift_ξ _root_.OAI.NumberTheory.Beal.Jets.Fontaine.bracket_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.frob_br _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Beal.Jets.Fontaine.θ_param _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

/-! ## Reduction -/

variable {I : Sector}
section Reduction

variable {m n : ℕ}

theorem surj_reduce (h : m ∣ n) :
    Function.Surjective (reduce (K := K) h) := by
  intro y
  obtain ⟨x, rfl⟩ := modO_surjective y
  exact ⟨_, reduce_modO h x⟩

theorem surj_down (h : m ∣ n) :
    ∀ᶠ (i : ι) in u, Function.Surjective (down (K := K) h i) :=
  Eventually.of_forall fun _ => surj_reduce h

variable {t : ℝ}

theorem tap_pull_le {A B C : Type} [Finite A] [Finite B] [Finite C]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (ht : 0 ≤ t) (f : A →+ B) (g : A →+ C)
    (h : ∀ x : A, g x = 0 → f x = 0) :
    (tap t).pull (fun _ => f) ≤
      ((tap t).pull (fun _ => g) : BProbe L I (fun _ => A)) := by
  refine le_iff.mpr fun W x hx => ?_
  rw [has_pull, raw_tap ht] at hx ⊢
  let r := Function.invFun g
  have eq (x) : f (r (g x)) = f x := by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (by rw [map_sub, sub_eq_zero]; exact Function.invFun_eq ⟨_, rfl⟩)
  exact ⟨hx.1, by simpa only [eq] using tap_map hx.2 (fun _ y => f (r y))⟩

variable [NumberField K]

/-- Tapping through multiplication. -/
theorem tap_mul [NeZero m] [NeZero n] (ht : 0 ≤ t) (hd : m ∣ n)
    (c : ℕ) (hc : n = c*m) :
    (tap t).pull (fun _ => .mulLeft (modO n c)) =
      ((tap t).pull (down hd) : BProbe L I (fun _ => ModO K n)) := by
  have hz : (c : 𝓞 K) ≠ 0 := by
    exact_mod_cast (left_ne_zero_of_mul (hc ▸ NeZero.ne n))
  have hk (x : ModO K n) : modO n c * x = 0 ↔ reduce hd x = 0 := by
    obtain ⟨y, rfl⟩ := modO_surjective x
    rw [← map_mul, reduce_modO, modO_eq_zero, modO_eq_zero, hc, Nat.cast_mul,
      mul_dvd_mul_iff_left hz]
  exact le_antisymm (tap_pull_le ht _ (reduce hd).toAddMonoidHom fun x => (hk x).mpr)
    (tap_pull_le ht (reduce hd).toAddMonoidHom _ fun x => (hk x).mp)

end Reduction

/-! ## Teichmüller term -/

theorem cp_norm_p (p : Nat.Primes) : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

variable [NumberField K] {b : Budget p} {P : Prism p K} {g : Strip b}

namespace Frame

variable (T : Frame L P b) (I)

theorem teich_p_pow (m d : ℕ) (g : Strip b) :
    T.C.star ((P.teich m p.val)^d) (T.F I g) =
      T.F I (g.tilt (d * threshold p m)) := by
  let s : Slot p K := (m, Classical.ofNonempty)
  have he : P.ev s (P.teich m p.val) = p.val :=
    P.ev_teich m s.2 _ (by rw [cp_norm_p]; exact inv_le_one_of_one_le₀ (prime_gt p).le)
  have hw : P.w s (P.teich m p.val) = threshold p m := by
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]; rfl
  rw [T.star_F I s (P.teich_pow (P.isTeich_teich ..) _) ?_, P.w_pow, hw]
  intro h0
  have := congrArg (P.ev s) h0
  rw [map_zero, map_pow, he] at this
  exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero) this

theorem kill_teich_p_pow (m d : ℕ) (hl : g.Low (d * threshold p m)) :
    T.C.star ((P.teich m p.val)^d) (T.F I g) = ⊥ := by
  rw [teich_p_pow, Strip.tilt_eq_bot hl, F_bot]

variable {m : ℕ}

theorem kill_p_sub_xi (hl : g.Low (threshold p m)) :
    T.C.star (p.val - P.xi m) (T.F I g) = ⊥ := by
  rw [P.xi_def, sub_sub_cancel]
  simpa using T.kill_teich_p_pow I m 1 (by simpa using hl)

theorem star_p (hl : g.Low (threshold p m)) {A : BProbe L I T.X} (ha : A ≤ T.F I g) :
    T.C.star p.val A = T.C.star (P.xi m) A :=
  T.C.star_congr (T.C.kill_down ha (T.kill_p_sub_xi I hl))

/-! ## Nilpotence -/

theorem nilp_p (A : BProbe L I T.X) :
    T.C.star ((p.val : P.R)^b.n) A = ⊥ := by
  apply T.C.star_zero_of
  filter_upwards [T.compatible ((p.val ^ b.n : ℕ) : 𝓞 K)] with i h
  rwa [map_natCast, Nat.cast_pow, map_natCast, ModO.cast_self, map_zero] at h

theorem nilp (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.star (P.xi m ^ b.n) (T.F I g) = ⊥ := by
  obtain ⟨d, hd, he, hdvd⟩ := b.enough
  have hl : g.Low (d * threshold p m) := by
    refine fun _ hr => (g.low hr).trans ?_
    rw [threshold, ← mul_div_assoc, le_div_iff₀' (pow_pos (one_pos.trans (prime_gt p)) m)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le hm) b.pos.le).trans he
  rw [P.xi_def, sub_eq_neg_add, add_pow]
  refine T.C.kill_sum _ _ fun i _ => ?_
  rcases le_or_gt d i with hi | hi
  · refine T.C.kill_dvd (T.kill_teich_p_pow I m d hl) ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd (by simp) _)) _) _
  · refine T.C.kill_dvd (T.nilp_p I _) ?_
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ _
    have hh := Nat.cast_dvd_cast (α := P.R) (dvd_choose hi.le hd hdvd)
    rw [Nat.cast_pow] at hh
    exact dvd_trans (by rw [← pow_add, Nat.sub_add_cancel (hi.le.trans hd)])
      (mul_dvd_mul dvd_rfl hh)

/-! ## Full rank -/

variable {D : Band} {t : ℝ}

theorem lit_xi_pow (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p m))
    (i j : ℕ) (h : b.n = i + j) :
    (T.C.star (P.xi m ^ i) (T.F I g)).pull T.lit =
      (tap t).pull (down (pow_dvd_pow p.val (by omega : j ≤ b.n))) := by
  have hp : T.C.star ((p.val : P.R)^i) (T.F I g) = _ :=
    T.C.star_congr (T.C.kill_dvd (T.kill_p_sub_xi I hl) (sub_dvd_pow_sub_pow ..))
  have he : (T.F I g).pull T.lit = tap t :=
    T.saturate I _ hd hf (hl.mono (threshold_le ..))
  rw [← hp, ← Nat.cast_pow, ← map_natCast P.of, T.lit_star, he]
  exact tap_mul hf.1 _ _ (by rw [h, pow_add])

theorem loss_xi_ge (hm : m ≤ b.shifts) (g : Strip b) :
    Module.finrank ℚ K * g.area ≤ T.C.loss (P.xi m) (T.F I g) := by
  have hb : 0 < b.n := Nat.lt_of_lt_of_le (by decide) b.big
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : (0 : ℝ) < b.n)
  rw [← T.cap_F I, ← T.C.loss_of_kill (T.nilp I hm g)]
  exact T.C.loss_pow (T.stable_F I g) _ _

theorem cap_star_xi (hm : m ≤ b.shifts) (g : Strip b) :
    (T.C.star (P.xi m) (T.F I g)).cap =
      ((b.n : ℝ)-1) * Module.finrank ℚ K * g.area := by
  refine T.saturation I (A := fun g => T.C.star (P.xi m) (T.F I g))
    (Curved.pull (T.interp_F I) _) (fun g => T.C.star_le (T.stable_F I _) _)
    (fun f g => by rw [F_sup, Coeff.star_sup]) _ (threshold_pos p m) ?_ ?_ g
  · intro g
    rw [T.C.cap_star, cap_F, mul_assoc, sub_mul, one_mul]
    exact sub_le_sub_left (T.loss_xi_ge I hm g) _
  · intro g D t hd hf hl
    have hb : 1 ≤ b.n := le_trans (by decide) b.big
    have he := T.lit_xi_pow I hd hf hl 1 (b.n-1) (by omega)
    rw [pow_one] at he
    refine le_trans ?_ (cap_pull_le T.lit _)
    rw [he, cap_pull _ _ (surj_down _), cap_tap_prime K p _ hf.1, hf.area,
      hd.len, Nat.cast_sub hb, Nat.cast_one, mul_assoc]

theorem loss_xi (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.loss (P.xi m) (T.F I g) = Module.finrank ℚ K * g.area := by
  rw [Coeff.loss, cap_F, T.cap_star_xi I hm, mul_assoc, sub_mul, one_mul, sub_sub_cancel]

theorem full (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.Full (P.xi m) b.n (T.F I g) :=
  ⟨T.stable_F I g, T.nilp I hm g, by rw [T.loss_xi I hm, cap_F]⟩

/-! ## Each branch contributes -/

variable {s : Slot p K}

theorem ghost_le_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.ghost s I g ≤ T.C.ker (P.eta s) (T.F I g) :=
  T.C.le_ker.mpr ⟨T.ghost_le hs I g, T.ghost_killed hs I g⟩

theorem loss_eta_ge (hs : s.1 ≤ b.shifts) (g : Strip b) :
    g.area ≤ T.C.loss (P.eta s) (T.F I g) := by
  rw [← T.cap_ghost I hs, ← Coeff.cap_ker]
  exact cap_mono (T.ghost_le_ker I hs g)

theorem loss_eta (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.C.loss (P.eta s) (T.F I g) = g.area := by
  obtain ⟨m, σ⟩ := s
  have hi : 2*1 ≤ b.n := le_trans (by decide) b.big
  have he : ∑ _ : (K →+* ℂ_[p]), g.area =
      ∑ τ, T.C.loss (P.eta (m,τ)) (T.F I g) := by
    rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
      ← (T.full I (m := m) hs g).loss_prod_eq_of_dvd hi _ _ (by rw [pow_one, P.xi_eq_prod]),
      ← P.xi_eq_prod, T.loss_xi I hs]
  exact ((Finset.sum_eq_sum_iff_of_le (fun τ _ => T.loss_eta_ge I (s := (m,τ)) hs g)).mp
    he σ (Finset.mem_univ _)).symm

theorem ghost_eq_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.ghost s I g = T.C.ker (P.eta s) (T.F I g) :=
  eq_of_cap_le (T.ghost_le_ker I hs g)
    (by rw [Coeff.cap_ker, T.loss_eta I hs, T.cap_ghost I hs])

end Frame

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Jet
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.atShift_ξ _root_.OAI.NumberTheory.Beal.Jets.Fontaine.bracket_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.frob_br _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Beal.Jets.Fontaine.θ_param _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

namespace Frame

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}

/-! ## Blocks -/

theorem stable_block (m j : ℕ) (g : Strip b) : (T.block I m j g).Stable :=
  T.C.stable_star (T.stable_F I g) _

theorem block_le (m j : ℕ) (g : Strip b) : T.block I m j g ≤ T.F I g :=
  T.C.star_le (T.stable_F I g) _

theorem block_mono (m j : ℕ) : Monotone (T.block I m j) :=
  fun _ _ h => T.C.star_mono _ (T.F_mono I h)

theorem cancel_block (m : ℕ) (g : Strip b) :
    T.C.star (P.xi m) (T.block I m 2 g) = T.block I m 1 g := by
  rw [block, ← Coeff.star_mul, ← pow_succ,
    show b.n-2+1 = b.n-1 by have := b.big; omega, block]

theorem block_teich (m j : ℕ) (s : Slot p K) {z : P.R} (hz : P.isTeich z) (hn : z ≠ 0)
    (g : Strip b) :
    T.C.star z (T.block I m j g) = T.block I m j (g.tilt (P.w s z)) := by
  rw [block, Coeff.star_swap, T.star_F I s hz hn, block]

theorem block_eq_ker (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.block I m j g = T.C.ker (P.xi m ^ j) (T.F I g) :=
  ((T.full I hm g).ker_pow (by have := b.big; omega)).symm

theorem cap_block (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    (T.block I m j g).cap = j * (Module.finrank ℚ K * g.area) := by
  rw [T.block_eq_ker I hm hj, Coeff.cap_ker,
    (T.full I hm g).loss_pow_eq (by have := b.big; omega), T.loss_xi I hm]

theorem lit_block {D : Band} (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p m))
    (hj : j ≤ b.n) :
    (T.block I m j g).pull T.lit = (tap t).pull (down (pow_dvd_pow p.val hj)) :=
  T.lit_xi_pow I hd hf hl _ _ (Nat.sub_add_cancel hj).symm

/-! ## Jets -/

theorem stable_jet (s : Slot p K) (j : ℕ) (g : Strip b) : (T.jet I s j g).Stable :=
  T.C.stable_star (T.stable_block I _ _ _) _

theorem jet_le_block (s : Slot p K) (j : ℕ) (g : Strip b) :
    T.jet I s j g ≤ T.block I s.1 j g :=
  T.C.star_le (T.stable_block I _ _ _) _

theorem jet_le (s : Slot p K) (j : ℕ) (g : Strip b) :
    T.jet I s j g ≤ T.F I g :=
  (T.jet_le_block _ _ _ _).trans (T.block_le _ _ _ _)

theorem jet_mono (s : Slot p K) (j : ℕ) : Monotone (T.jet I s j) :=
  fun _ _ h => T.C.star_mono _ (T.block_mono I _ _ h)

theorem ceil_jet (s : Slot p K) (j : ℕ) (hc : g.Ceil t) :
    (T.jet I s j g).Ceil t :=
  (T.ceil_F I g hc).of_le (T.jet_le _ _ _ _)

theorem jet_cool (s : Slot p K) (j : ℕ) (g : Strip b) (ht : 0 ≤ t) :
    (T.jet I s j g).cool t = T.jet I s j (g.cool t) := by
  simp only [jet, block, Coeff.cool_star, T.F_cool I _ ht]

theorem cancel (s : Slot p K) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s 2 g) = T.jet I s 1 g := by
  rw [jet, ← Coeff.star_mul, sq, mul_assoc, P.coeta_mul, mul_comm, Coeff.star_mul,
    cancel_block, jet, pow_one]

theorem one_le_two (s : Slot p K) (g : Strip b) : T.jet I s 1 g ≤ T.jet I s 2 g := by
  rw [← cancel]
  exact T.C.star_le (T.stable_jet I _ _ _) _

theorem jet_teich (s : Slot p K) (j : ℕ) {z : P.R} (hz : P.isTeich z) (hn : z ≠ 0)
    (g : Strip b) :
    T.C.star z (T.jet I s j g) = T.jet I s j (g.tilt (P.w s z)) := by
  rw [jet, Coeff.star_swap, T.block_teich I _ _ s hz hn, jet]

theorem jet_eq_ker (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.jet I s j g = T.C.ker (P.eta s ^ j) (T.F I g) := by
  rw [jet, block, ← Coeff.star_mul]
  exact ((T.full I hs g).ker_factor (by have := b.big; omega : 2*j ≤ b.n)
    (by rw [← mul_pow, P.coeta_mul])).symm

theorem kill_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by
  rw [T.jet_eq_ker I hs hj, Coeff.kill_ker]

theorem star_congr (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) {a c : P.R}
    (hd : P.eta s ^ j ∣ a - c) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.C.star c (T.jet I s j g) :=
  T.C.star_congr (T.C.kill_dvd (T.kill_jet I hs hj g) hd)

theorem one_eq_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.jet I s 1 g = T.C.ker (P.eta s) (T.F I g) := by
  rw [T.jet_eq_ker I hs (by decide), pow_one]

theorem one_eq_ghost (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.jet I s 1 g = T.ghost s I g := by
  rw [T.one_eq_ker I hs, T.ghost_eq_ker I hs]

theorem kill_one (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s 1 g) = ⊥ := by
  rw [T.one_eq_ker I hs, Coeff.kill_ker]

theorem cap_one (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.jet I s 1 g).cap = g.area := by
  rw [T.one_eq_ghost I hs, T.cap_ghost I hs]

theorem cap_mixed (hs : s.1 ≤ b.shifts) (hg : g ≤ f) :
    (T.jet I s 1 f ⊔ T.jet I s 2 g).cap = f.area + g.area := by
  have hf := T.one_eq_ker I hs f
  rw [← T.C.cap_add (P.eta s), T.C.ker_interval (hf.symm.trans_le le_sup_left) ?_,
    ← hf, Coeff.star_sup, T.kill_one I hs, cancel, bot_sup_eq,
    T.cap_one I hs, T.cap_one I hs, add_comm]
  exact sup_le (T.jet_le _ _ _ _) ((T.jet_le _ _ _ _).trans (T.F_mono I hg))

theorem cap_two (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.jet I s 2 g).cap = 2 * g.area := by
  rw [two_mul, ← T.cap_mixed I hs le_rfl, sup_eq_right.mpr (T.one_le_two _ _ _)]

theorem jet_zero (hs : s.1 ≤ b.shifts) (g : Strip b) : T.jet I s 0 g = ⊥ := by
  simpa using T.kill_jet I hs (by decide : 0 ≤ 2) g

theorem cap_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    (T.jet I s j g).cap = j * g.area := by
  interval_cases j
  · simp [T.jet_zero I hs]
  · rw [T.cap_one I hs, Nat.cast_one, one_mul]
  · rw [T.cap_two I hs, Nat.cast_ofNat]

/-- First-layer pull sees the valuation of a coefficient. -/
theorem one_scalar (hs : s.1 ≤ b.shifts) {a : P.R} (ha : P.ev s a ≠ 0)
    (g : Strip b) :
    T.C.star a (T.jet I s 1 g) = T.jet I s 1 (g.tilt (P.w s a)) := by
  let z := P.teich s.1 (P.ev s a)
  have he : P.ev s z = P.ev s a :=
    P.ev_teich _ s.2 _ (P.norm_ev_le_one ..)
  have hw : P.w s z = P.w s a := by rw [Prism.w, he, Prism.w]
  have hn : z ≠ 0 := fun h => ha (by rw [← he, h, map_zero])
  have hd : P.eta s ^ 1 ∣ a - z := by
    rw [pow_one, ← P.ker, map_sub, he, sub_self]
  rw [T.star_congr I hs (by decide) hd, T.jet_teich I _ _ (P.isTeich_teich ..) hn, hw]

theorem cap_star_two (hs : s.1 ≤ b.shifts) (a : P.R) (g : Strip b) :
    2 * (T.C.star a (T.jet I s 1 g)).cap ≤ (T.C.star a (T.jet I s 2 g)).cap := by
  conv_rhs => rw [← T.C.cap_add (P.eta s), Coeff.star_swap, cancel]
  rw [two_mul]
  refine add_le_add le_rfl (cap_mono (T.C.le_ker.mpr
    ⟨T.C.star_mono _ (T.one_le_two _ _ _), ?_⟩))
  rw [Coeff.star_swap, T.kill_one I hs, Coeff.star_bot]

theorem le_cap_star_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2)
    {a : P.R} (ha : P.ev s a ≠ 0) (g : Strip b) :
    j * (g.tilt (P.w s a)).area ≤ (T.C.star a (T.jet I s j g)).cap := by
  rw [← T.cap_one I hs, ← T.one_scalar I hs ha]
  interval_cases j
  · simpa only [Nat.cast_zero, zero_mul] using cap_nonneg _
  · rw [Nat.cast_one, one_mul]
  · rw [Nat.cast_ofNat]; exact T.cap_star_two I hs ..

theorem jet_unit (hs : s.1 ≤ b.shifts) (hj : j ≤ 2)
    {a : P.R} (ha : ‖P.ev s a‖ = 1) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.jet I s j g := by
  have hn : P.ev s a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
  refine eq_of_cap_le (T.C.star_le (T.stable_jet I _ _ _) _) ?_
  refine le_trans ?_ (T.le_cap_star_jet I hs hj hn g)
  simp [T.cap_jet I hs hj, Prism.w, ha]

end Frame
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Aligned
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.atShift_ξ _root_.OAI.NumberTheory.Beal.Jets.Fontaine.bracket_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.frob_br _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Beal.Jets.Fontaine.θ_param _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}
variable {D : Band} {α : Type*}

namespace Strip
open Profile MeasureTheory

/-- Supported on the band with at least the given energy there. -/
def High (g : Strip b) (D : Band) (t : ℝ) : Prop :=
  g.On D ∧ ∀ r ∈ D, t ≤ r * g r

theorem High.mono (h : g.High D t) {v : ℝ} (hle : v ≤ t) : g.High D v :=
  ⟨h.1, fun r hr => hle.trans (h.2 r hr)⟩

theorem tilt_energy (g : Strip b) (ht : 0 ≤ t) {r : ℝ} (hr : 0 < r) :
    r * g.tilt t r = max 0 (r * g r - t) := by
  rw [tilt_apply g ht hr, mul_max_of_nonneg _ _ hr.le, mul_zero,
    mul_sub, mul_div_cancel₀ _ hr.ne']

theorem High.tilt {v : ℝ} (h : g.High D (v+t)) (ht : 0 ≤ t) :
    (g.tilt t).High D v := by
  refine ⟨h.1.of_le (g.tilt_le t), fun r hr => ?_⟩
  rw [tilt_energy g ht (D.mem_pos hr)]
  exact le_max_of_le_right (le_sub_iff_add_le.mpr (h.2 r hr))

theorem On.area_eq (h : g.On D) :
    g.area = ∫ r in D, g r ∂logHaar :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

theorem On.area_sub (h : g.On D) (hf : f.On D) :
    g.area - f.area = ∫ r in D, g r - f r ∂logHaar := by
  rw [h.area_eq, hf.area_eq,
    integral_sub g.integral.integrableOn f.integral.integrableOn]

theorem area_sub_tilt_le (h : g.On D) (ht : 0 ≤ t) :
    g.area - (g.tilt t).area ≤ t * D.width := by
  rw [h.area_sub (h.of_le (g.tilt_le t)), ← D.integral_inv, ← integral_const_mul]
  refine setIntegral_mono_on (g.integral.sub (g.tilt t).integral).integrableOn
    (D.integrable_inv.const_mul _) D.measurableSet ?_
  intro r hr
  change g r - g.tilt t r ≤ _
  rw [tilt_apply g ht (D.mem_pos hr), ← div_eq_mul_inv, sub_le_comm]
  exact le_max_right ..

theorem area_sub_tilt_eq (h : g.High D t) (ht : 0 ≤ t) :
    g.area - (g.tilt t).area = t * D.width := by
  rw [h.1.area_sub (h.1.of_le (g.tilt_le t)), ← D.integral_inv, ← integral_const_mul]
  refine setIntegral_congr_fun D.measurableSet fun r hr => ?_
  rw [tilt_apply g ht (D.mem_pos hr), max_eq_right (sub_nonneg.mpr
    ((div_le_iff₀' (D.mem_pos hr)).mpr (h.2 r hr))), sub_sub_cancel, div_eq_mul_inv]

end Strip

variable {S : Finset α} {σ : α → Slot p K} {a : P.R}

namespace Prism

variable (P)

/-- Loss parameter associated with a coefficient. -/
def charge (j : ℕ) (S : Finset α) (σ : α → Slot p K) (a : P.R) : ℝ :=
  j * ∑ i ∈ S, P.w (σ i) a

theorem charge_nonneg (j : ℕ) (S : Finset α) (σ : α → Slot p K) (a : P.R) :
    0 ≤ P.charge j S σ a :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => P.w_nonneg ..)

variable [LinearOrder α]

/-- Sum of pair contacts (the order indicates where to evaluate). -/
def contacts (S : Finset α) (σ : α → Slot p K) : ℝ :=
  ∑ i ∈ S, ∑ k ∈ S.filter (· < i), P.w (σ i) (P.eta (σ k))

theorem contacts_nonneg (S : Finset α) (σ : α → Slot p K) :
    0 ≤ P.contacts S σ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => P.w_nonneg ..

@[simp] theorem contacts_empty (σ : α → Slot p K) :
    P.contacts ∅ σ = 0 := by simp [contacts]

theorem contacts_insert (σ : α → Slot p K) {x : α} (h : ∀ i ∈ S, x < i) :
    P.contacts (insert x S) σ =
      P.contacts S σ + ∑ i ∈ S, P.w (σ i) (P.eta (σ x)) := by
  have hx : x ∉ S := fun hx => lt_irrefl _ (h x hx)
  have he : (insert x S).filter (· < x) = ∅ := by
    ext k
    simp
    exact fun hk => hk.elim (by rintro rfl; exact le_rfl) (fun hk => (h _ hk).le)
  rw [contacts, Finset.sum_insert hx, he, Finset.sum_empty, zero_add, contacts,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.filter_insert, ite_eq_left (h i hi), Finset.sum_insert
    (fun hm => hx (Finset.mem_filter.mp hm).1), add_comm]

theorem contacts_charge (σ : α → Slot p K) {x : α} (h : ∀ i ∈ S, x < i) (j : ℕ) :
    (j:ℝ)^2 * P.contacts (insert x S) σ =
      (j:ℝ)^2 * P.contacts S σ + P.charge j S σ (P.eta (σ x)^j) := by
  rw [P.contacts_insert σ h, charge]
  simp_rw [w_pow, ← Finset.mul_sum]
  rw [mul_add, sq, mul_assoc (j:ℝ) _ (∑ i ∈ S, _)]

end Prism

namespace Frame

/-- Several jets aligned under a single profile. -/
def joint (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) : BProbe L I T.X :=
  S.sup fun i => T.jet I (σ i) j g

theorem joint_le (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) :
    T.joint I j S σ g ≤ T.F I g :=
  Finset.sup_le fun _ _ => T.jet_le _ _ _ _

theorem stable_joint (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) :
    (T.joint I j S σ g).Stable :=
  stable_finset_sup fun _ _ => T.stable_jet I _ _ _

theorem loss_jet_le (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (ha : P.ev s a ≠ 0)
    (hg : g.On D) : T.C.loss a (T.jet I s j g) ≤ D.width * (j * P.w s a) := by
  rw [Coeff.loss, T.cap_jet I hs hj]
  refine (sub_le_sub_left (T.le_cap_star_jet I hs hj ha g) _).trans ?_
  rw [← mul_sub, mul_comm D.width, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Strip.area_sub_tilt_le hg (P.w_nonneg ..))
    (Nat.cast_nonneg _)

theorem loss_joint_le (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : j ≤ 2)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.On D) :
    T.C.loss a (T.joint I j S σ g) ≤ D.width * P.charge j S σ a := by
  rw [Prism.charge, Finset.mul_sum, Finset.mul_sum]
  exact (T.C.loss_finset_sup S _ (fun _ _ => T.stable_jet I _ _ _) a).trans
    (Finset.sum_le_sum fun i hi => T.loss_jet_le I (hs i hi) hj (ha i hi) hg)

/-- Clear a scalar simultaneously modulo every branch power. -/
theorem exists_complement (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) :
    ∃ c : P.R, (∀ i ∈ S, P.ev (σ i) c ≠ 0) ∧
      P.charge j S σ a + P.charge j S σ c = j * (S.card * P.charge j S σ a) ∧
      ∀ g, T.C.star (a*c) (T.joint I j S σ g) =
        T.joint I j S σ (g.tilt (P.charge j S σ a)) := by
  obtain ⟨z, c, hz, hn, hw, hd⟩ := P.common_teich S σ j a ha
  have dvd i (hi : i ∈ S) : P.eta (σ i) ^ j ∣ z - a*c :=
    (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i => P.eta (σ i)) hi) j).trans hd
  have eq i (hi : i ∈ S) : P.ev (σ i) z = P.ev (σ i) (a*c) := by
    rw [← sub_eq_zero, ← map_sub, P.ker]
    exact (dvd_pow_self _ (by omega : j ≠ 0)).trans (dvd i hi)
  have hc i (hi : i ∈ S) : P.ev (σ i) c ≠ 0 := by
    have := P.teich_ne hz hn (σ i)
    rw [eq i hi, map_mul] at this
    exact right_ne_zero_of_mul this
  refine ⟨c, hc, ?_, ?_⟩
  · rw [Prism.charge, Prism.charge, ← mul_add, ← Finset.sum_add_distrib,
      ← nsmul_eq_mul S.card, ← Finset.sum_const]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← P.w_mul (ha i hi) (hc i hi), Prism.w, ← eq i hi]
    exact hw _
  · intro g
    rw [joint, Coeff.star_finset_sup, joint]
    refine Finset.sup_congr rfl fun i hi => ?_
    rw [← T.star_congr I (hs i hi) hj (dvd i hi), T.jet_teich I _ _ hz hn, hw, Prism.charge]

/-- Suppose we know joint capacity on high profiles. Then, on higher
profiles, the scalar loss bound is attained. -/
theorem loss_joint_of (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (ht : 0 ≤ t)
    (cap : ∀ g : Strip b, g.High D t →
      (T.joint I j S σ g).cap = j * (S.card * g.area) - D.width * t)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.High D (t + P.charge j S σ a)) :
    T.C.loss a (T.joint I j S σ g) = D.width * P.charge j S σ a := by
  obtain ⟨c, hc, eq, star⟩ := T.exists_complement I hs hj₀ hj ha
  have hn := P.charge_nonneg j S σ a
  apply (T.loss_joint_le I hs hj ha hg.1).antisymm
  apply le_of_add_le_add_right (a := D.width * P.charge j S σ c)
  calc
    _ = T.C.loss (a*c) (T.joint I j S σ g) := by
      rw [← mul_add, eq, Coeff.loss, star,
        cap _ (hg.mono (le_add_of_nonneg_right hn)), cap _ (hg.tilt hn),
        sub_sub_sub_cancel_right, ← mul_sub, ← mul_sub,
        Strip.area_sub_tilt_eq (hg.mono (le_add_of_nonneg_left ht)) hn]
      ring
    _ ≤ _ := (T.C.loss_mul (T.stable_joint I _ _ _ _) ..).trans
      (add_le_add le_rfl (T.loss_joint_le I hs hj hc hg.1))

theorem peel [DecidableEq α] {x : α}
    (hx : (σ x).1 ≤ b.shifts) (hj : j ≤ 2) (S : Finset α) (g : Strip b) :
    (T.joint I j (insert x S) σ g).cap =
      (T.C.star (P.eta (σ x)^j) (T.joint I j S σ g)).cap + j * g.area := by
  have he : T.joint I j (insert x S) σ g =
      T.jet I (σ x) j g ⊔ T.joint I j S σ g := Finset.sup_insert
  rw [← T.C.cap_add (P.eta (σ x)^j), T.C.ker_interval ?_ (T.joint_le _ _ _ _ _),
    ← T.jet_eq_ker I hx hj, T.cap_jet I hx hj, he,
    Coeff.star_sup, T.kill_jet I hx hj, bot_sup_eq]
  rw [he, ← T.jet_eq_ker I hx hj]
  exact le_sup_left

variable [LinearOrder α]

/-- Joint capacity on a high enough profile. -/
theorem cap_joint (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (hg : g.High D ((j:ℝ)^2 * P.contacts S σ)) :
    (T.joint I j S σ g).cap =
      j * (S.card * g.area) - D.width * ((j:ℝ)^2 * P.contacts S σ) := by
  induction S using Finset.induction_on_min generalizing g with
  | empty => simp [joint]
  | insert x S hx ih =>
    have sub := Finset.subset_insert x S
    have mx := Finset.mem_insert_self x S
    have nx : x ∉ S := fun h => lt_irrefl _ (hx x h)
    have shifts := fun i hi => hs i (sub hi)
    have ih' g := @ih g shifts (inj.mono sub)
    have nz i (hi : i ∈ S) : P.ev (σ i) (P.eta (σ x)^j) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (P.ev_eta_ne (fun he => (hx i hi).ne (inj mx (sub hi) he.symm)))
    rw [P.contacts_charge σ hx j] at hg ⊢
    have pos := mul_nonneg (sq_nonneg (j:ℝ)) (P.contacts_nonneg S σ)
    rw [T.peel I (hs x mx) hj, Coeff.cap_star,
      T.loss_joint_of I shifts hj₀ hj pos ih' nz hg,
      ih' _ (hg.mono (le_add_of_nonneg_right (P.charge_nonneg ..))),
      Finset.card_insert_of_notMem nx, Nat.cast_add, Nat.cast_one]
    ring

end Frame
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Gate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

namespace ProbeCalculus.World

variable {c : Cut} {W : World L}

section
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : BProbe L c.J X} {F : BProbe L c.J Y}
variable {x x' : W.Val X}

/-- Supplied through a cut (focused with floor zero). -/
def Supplies (W : World L) (c : Cut) (P : BProbe L c.J X) (x : W.Val X) : Prop :=
  W.Has (P.raw.focus c.I 0) x

@[simp] theorem supplies_full {I : Sector} {P : BProbe L I X} :
    W.Supplies (.full I) P x ↔ W.Has P.raw x := by
  change W.Has (P.raw.focus I 0) x ↔ _
  rw [Probe.focus_self]

theorem Supplies.mono (hx : W.Supplies c P x) (h : Q ≤ P) : W.Supplies c Q x :=
  Has.mono hx (Probe.focus_mono c.le h)

theorem Supplies.congr (hx : W.Supplies c P x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Supplies c P x' :=
  Has.congr hx h

theorem Supplies.add (hx : W.Supplies c P x) (hx' : W.Supplies c P x') :
    W.Supplies c P (x+x') :=
  Has.add hx hx'

theorem supplies_bot :
    W.Supplies c ⊥ x ↔ W.Has (Probe.tap 0 : Probe L c.I X) x := by
  rw [Supplies, raw_bot, Probe.focus_tap _ c.le]

theorem supplies_pull {f : ∀ i, X i →+ Y i} :
    W.Supplies c (F.pull f) x ↔ W.Supplies c ⊥ x ∧
      W.Supplies c F (fun i w => f i (x i w)) := by
  rw [supplies_bot, Supplies, raw_pull, ← Probe.pull_focus _ _ _ c.le,
    has_pull, Supplies]

theorem Supplies.image {f : ∀ i, X i →+ Y i} (hx : W.Supplies c (F.pull f) x) :
    W.Supplies c F (fun i w => f i (x i w)) :=
  (supplies_pull.mp hx).2

theorem supplies_sup : W.Supplies c (P ⊔ Q) x ↔ W.Supplies c P x ∧ W.Supplies c Q x := by
  simp only [Supplies, raw_sup, Probe.focus_sup _ _ _ c.le, has_sup]

end

variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {P : BProbe L c.J X} {x : W.Val X}

theorem Supplies.mul_const (hx : W.Supplies c P x) (h : P.Stable) (d : ∀ i, X i) :
    W.Supplies c P (fun i w => d i * x i w) :=
  (hx.mono (h d)).image

theorem supplies_bot_mul {I J : Sector} (hi : I ≤ c.I) (hj : J ≤ c.I)
    {y : W.Val X}
    (hx : W.Has (Probe.tap 0 : Probe L I X) x)
    (hy : W.Has (Probe.tap 0 : Probe L J X) y) :
    W.Supplies c ⊥ (x * y) :=
  supplies_bot.mpr (has_tap.mpr ⟨(hx.typed.mono hi).mul (hy.typed.mono hj),
    (has_tap.mp hx).2.mul (has_tap.mp hy).2⟩)

end ProbeCalculus.World

namespace Jets

/-- Gate output cut. -/
abbrev output (a : Angle) : Cut := ⟨a.all, a.mid, a.mid_le⟩

namespace Frame

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) {s : Slot p K} {f g k : Strip b}
variable {I : Sector} {c : Cut} {a : Angle}

def etaVal (W : World L) (s : Slot p K) : W.Val T.X :=
  fun i _ => T.C.rep (P.eta s) i

variable {W : World L} {x y : W.Val T.X}

theorem supply_eta {A : BProbe L c.J T.X}
    (hx : W.Supplies c (T.C.star (P.eta s) A) x) :
    W.Supplies c A (T.etaVal W s * x) :=
  World.Supplies.image hx

theorem correct (hs : s.1 ≤ b.shifts) (hx : W.Has (T.jet I s 1 f).raw x) :
    ∃ x' e, W.Has (T.F I f).raw x' ∧ W.Has (Probe.tap 0 : Probe L I _) e ∧
      x = x' + T.etaVal W s * e := by
  rw [T.one_eq_ker I hs, Coeff.has_ker] at hx
  obtain ⟨e, h, hx⟩ := hx
  exact ⟨x - T.etaVal W s * e, e, hx, h, (sub_add_cancel ..).symm⟩

theorem gate_F (h : Strip.Gate a f g k)
    (hx : W.Has (T.F a.left f).raw x)
    (hy : W.Has (T.F a.right g).raw y) :
    W.Supplies (output a) (T.F a.mid k) (x*y) :=
  T.gate a h hx hy

theorem mul_expand {d x' y' e z : W.Val T.X}
    (hx : x = x' + d*e) (hy : y = y' + d*z) :
    x*y = x'*y' + d*(e*y + x'*z) := by rw [hx, hy]; ring

theorem gate_one (hs : s.1 ≤ b.shifts) (h : Strip.Gate a f g k)
    (hx : W.Has (T.jet a.left s 1 f).raw x)
    (hy : W.Has (T.jet a.right s 1 g).raw y) :
    W.Supplies (output a) (T.jet a.mid s 1 k) (x*y) := by
  obtain ⟨x', e, hx', he, ex⟩ := T.correct hs hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.correct hs hy
  rw [T.mul_expand ex ey]
  refine ((T.gate_F h hx' hy').mono (T.jet_le _ _ _ _)).add (T.supply_eta ?_)
  rw [T.kill_one _ hs]
  exact (World.supplies_bot_mul (c := output a) a.left_le a.right_le he
    (hy.mono (floor _))).add (World.supplies_bot_mul a.left_le a.right_le
      (hx'.mono (floor _)) hz)

theorem gate_two (hs : s.1 ≤ b.shifts)
    (hf : Strip.Gate a f ⊥ k) (hg : Strip.Gate a ⊥ g k)
    (hx : W.Has (T.jet a.left s 1 f).raw x)
    (hy : W.Has (T.jet a.right s 1 g).raw y) :
    W.Supplies (output a) (T.jet a.mid s 2 k) (x*y) := by
  obtain ⟨x', e, hx', he, ex⟩ := T.correct hs hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.correct hs hy
  rw [T.mul_expand ex ey]
  have yz : W.Has (T.F a.right ⊥).raw y' := by
    rw [F_bot]
    exact hy'.mono (floor _)
  refine ((T.gate_F hf hx' yz).mono (T.jet_le _ _ _ _)).add (T.supply_eta ?_)
  rw [cancel]
  refine (T.gate_one hs hg (by rw [jet_bot]; exact he) hy).add
    ((T.gate_F hf hx' ?_).mono (T.jet_le _ _ _ _))
  rw [F_bot]
  exact hz

end Frame
end Jets
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Pack
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

variable {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}
variable {I J : Sector}

namespace Read

variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable (R S : ∀ i, Read (L i) (A i))

def pack (R : ∀ i, Read (L i) (A i)) :
    Read (Series.pack u L) (fun z => A z.1 z.2) :=
  Internal.Read.pack u R

end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Lower
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open Cone ProbeCalculus NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

theorem emb_apply (v : FinPlace K) (τ : Gal(K/ℚ)) (x : K) :
    emb v τ x = v.embedding (τ⁻¹ x) := rfl

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}

/-- Lower jet interface. -/
def Lower (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ v : FinPlace K, ∃ P, Available v P

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Laws
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] {W : World Z.series}
variable {I J : Sector} {c : Cut} {S T V : Shape}
variable {a b t : ℝ} {f g h : ℝ → ℝ}

lemma view_mono₂ (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b)
    (h : ∀ r, 0 < r → f r ≤ g r) :
    Z.view c S a f ≤ Z.view c S b g :=
  view_mono_ae hf hg hab (logHaar_ae_pos.mono h)

lemma view_mono (hf : Radial a f) (hg : Radial a g)
    (h : ∀ r, 0 < r → f r ≤ g r) :
    Z.view c S a f ≤ Z.view c S a g :=
  view_mono₂ hf hg le_rfl h

/-! ## Capacity and defect -/

lemma win_defect (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => max (f r - g r) 0) logHaar) :
    (Z.win I S a f).defect (Z.win I S a g) =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, max (f r - g r) 0 ∂logHaar) := by
  have e : (fun r => max (f r - g r) 0) = (fun r => max (f r) (g r) - g r) := by
    ext r
    rw [← max_sub_sub_right, sub_self]
  rw [e] at hi ⊢
  rw [Probe.defect, win_sup hf hg, win_len_sub (hf.sup hg) hg hi]

lemma view_defect (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => max (f r - g r) 0) logHaar) :
    (Z.view c S a f).defect (Z.view c S a g) =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, max (f r - g r) 0 ∂logHaar) := by
  rw [view, view, Probe.defect_focus _ _ _ c.le, win_defect hf hg hi]

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_ProfileClosure
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
open Filter

namespace ScaledModel.RealizesProfile
variable {L} {W : World L.series} {c : Cut}
variable {x y : W.Val (fun _ => 𝓞 K)} {f g : ℝ → ℝ}

variable [WindowLaws L]

theorem mono (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (hg : Radial 0 g)
    (h : ∀ r, 0 < r → g r ≤ f r) : L.RealizesProfile W c g x :=
  ⟨hx.typed, hx.floor, hx.has.mono (view_mono hg hf h)⟩

end ScaledModel.RealizesProfile
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Bridge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

/-! ## Choosing the budget -/

/-- Our interface with realized frames. -/
structure Ready (T : Frame L.series P b) : Prop where
  pos : 0 < κ
  real : Realized T

/-! ## Embeddings -/

theorem emb_norm (v : FinPlace K) (τ : Gal(K/ℚ)) (x : K) :
    ‖emb v τ x‖ = v.abv (τ⁻¹ x) := by simp [emb_apply]

theorem discr_norm (v : FinPlace K) :
    ‖(discr K : ℂ_[v.resPrime])‖ = v.abv (discr K) := by
  simpa using emb_norm v 1 (discr K)

theorem emb_inj (v : FinPlace K) : Function.Injective (emb v) := by
  intro σ τ h
  rw [← inv_inj]
  ext x
  apply (emb v 1).injective
  simpa [emb_apply] using DFunLike.congr_fun h x

/-! ## Global values -/

variable {c : Cut} {A : BProbe L.series c.J T.X}

namespace Frame

def global (T : Frame L.series P b) (i : L.ι) : 𝓞 K →+* T.X i :=
  (T.literal i).comp (modO _)

def push (T : Frame L.series P b) (W : World L.series) :
    W.Val (fun _ => 𝓞 K) →+* W.Val T.X where
  toFun x i w := T.global i (x i w)
  map_zero' := funext fun i => funext fun _ => map_zero (T.global i)
  map_one' := funext fun i => funext fun _ => map_one (T.global i)
  map_mul' _ _ := funext fun i => funext fun _ => map_mul (T.global i) _ _
  map_add' _ _ := funext fun i => funext fun _ => map_add (T.global i) _ _

theorem push_smul (T : Frame L.series P b) (x : W.Val (fun _ => 𝓞 K)) (a : 𝓞 K) :
    T.push W (a • x) = fun i w => T.global i a * T.push W x i w :=
  funext fun i => funext fun _ => map_mul (T.global i) _ _

theorem supply_smul (h : A.Stable) (hx : W.Supplies c A (T.push W x)) (a : 𝓞 K) :
    W.Supplies c A (T.push W (a • x)) := by
  rw [push_smul]
  exact hx.mul_const h _

theorem supply_star {a : 𝓞 K} (hx : W.Supplies c (T.C.star (P.of a) A) (T.push W x)) :
    W.Supplies c A (T.push W (a • x)) := by
  rw [push_smul]
  exact hx.image.congr <| (T.compatible a).mono fun i hi =>
    funext fun w => congrArg (· * T.push W x i w) hi

theorem supply_exact {t : ℝ} (hc : A.Ceil t) (hx : W.HasTapMod c t 0 x) :
    W.Supplies c A (T.push W x) :=
  (hx.send_exact (fun i => (T.global i).toAddMonoidHom)).mono (Probe.focus_mono c.le hc)

theorem supply_lit (ht : W.Typed c.I x) (hf : W.At 0 x)
    (hx : W.Supplies c A (T.push W x)) :
    W.Supplies c (A.pull T.lit) (fun i w => modO _ (x i w)) :=
  World.supplies_pull.mpr
    ⟨World.supplies_bot.mpr (World.has_tap.mpr ⟨ht.map _, hf.map _⟩), hx⟩

end Frame

/-! ## Shifted frequencies -/

def freq (v : FinPlace K) (κ : ℝ) (m : ℕ) : ℝ :=
  κ * v.resPrime.val ^ m

@[simp] theorem freq_zero : freq v κ 0 = κ := by simp [freq]

theorem freq_pos (hk : 0 < κ) {m : ℕ} : 0 < freq v κ m :=
  mul_pos hk (pow_pos (one_pos.trans (prime_gt _)) _)

theorem scaled_win (hk : 0 < κ) (m : ℕ) (g : Strip b) :
    Window 0 (fun r => g (r / freq v κ m)) := by
  simpa only [div_eq_inv_mul] using g.win.dilate (inv_pos.mpr (freq_pos (v := v) (m := m) hk))

namespace Ready

variable (h : Ready T)
variable {m : ℕ} {τ : Gal(K/ℚ)} {g : Strip b} {f : ℝ → ℝ}
include h

theorem iff_realizesProfile (hm : m ≤ b.shifts) (ht : W.Typed c.I x) (hf : W.At 0 x) :
    W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) ↔
      L.RealizesProfile W c (fun r => g (r / freq v κ m)) (τ⁻¹ • x) := by
  rw [T.one_eq_ghost c.J (s := (m,_)) hm]
  exact h.real hm τ g c x ht hf

omit h in
theorem typed (hx : L.RealizesProfile W c f (τ⁻¹ • x)) : W.Typed c.I x := by
  rw [← smul_inv_smul τ x]
  exact hx.typed.map fun _ x => τ • x

omit h in
theorem floor (hx : L.RealizesProfile W c f (τ⁻¹ • x)) : W.At 0 x := by
  rw [← smul_inv_smul τ x]
  exact hx.floor.map fun _ x => τ • x

variable [Profiles]

theorem of_realizesProfile (hm : m ≤ b.shifts) (hx : L.RealizesProfile W c f (τ⁻¹ • x)) (hw : Window 0 f)
    (le : ∀ r, 0 < r → g r ≤ f (freq v κ m * r)) :
    W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) := by
  apply (h.iff_realizesProfile hm (typed hx) (floor hx)).mpr
  apply hx.mono hw.toRadial (scaled_win h.pos m g).toRadial
  intro r hr
  refine (le _ (div_pos hr (freq_pos h.pos))).trans ?_
  rw [mul_div_cancel₀ _ (freq_pos h.pos).ne']

end Ready
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Spectral
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable {K : Type} [Field K] [NumberField K]

namespace Input

variable (s : Input K)

def Bound : Prop :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) ≤
  s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)

end Input

/-- The spectral inequality interface. -/
def SpectralInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : Input K), s.Bound

end OAI.NumberTheory.Beal.Spectral
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Folding
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

open Filter MeasureTheory Spectral Profile

variable {p : Nat.Primes} {I D : Band} {m : ℕ} {r : ℝ}

def tile (p : Nat.Primes) (D : Band) (m : ℕ) : Band := D.scale (factor p m) (factor_pos p m)

def base (p : Nat.Primes) (I : Band) : Band := Strip.period p I.lo I.pos

structure Fold (p : Nat.Primes) (I : Band) where
  parts : Finset Band
  sub : ∀ D ∈ parts, D ≤ base p I
  cover : ∀ r ∈ base p I, ∃ D ∈ parts, r ∈ D
  disjoint : (parts : Set Band).PairwiseDisjoint (fun D => (D : Set ℝ))
  shifts : Band → Finset ℕ
  iff_mem : ∀ D ∈ parts, ∀ r ∈ D, ∀ m, factor p m * r ∈ I ↔ m ∈ shifts D

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Clear
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

/-- Hot and cold coefficients in the row of the slot. -/
def hot (s : Input K) (v : FinPlace K) (τ : Gal(K/ℚ)) : 𝓞 K :=
  (s.flag v).pivot (s.L (s.slot τ))

def cold (s : Input K) (v : FinPlace K) (τ : Gal(K/ℚ)) : 𝓞 K :=
  (s.flag v).cross (s.L (s.slot τ))

/-- Slot in prism for frequency shift m. -/
def branch (v : FinPlace K) (m : ℕ) (τ : Gal(K/ℚ)) : Slot v.resPrime K :=
  (m, emb v τ)

def Prism.AtLeast {p : Nat.Primes} (P : Prism p K) (x : P.R) (c : ℝ) : Prop :=
  P.isTeich x ∧ (x ≠ 0 → ∀ i, c ≤ P.w i x)

structure Clearing (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K) (m : ℕ) where
  Z : ℝ
  nonneg : 0 ≤ Z
  shift : 0 ≤ Z + (s.flag v).d
  /-- Common pivot coefficient, after clearing once. -/
  a : P.R
  a_ne σ : P.ev (m,σ) a ≠ 0
  a_w σ : P.w (m,σ) a = (Z + s.δ v) / factor v.resPrime m
  /-- Clearing Teichmüller representative. -/
  z : P.R
  teich : P.isTeich z
  ne : z ≠ 0
  w i : P.w i z = Z / factor v.resPrime m
  /-- Cleared slope jet t₀+ξ t₁. -/
  t₀ : P.R
  t₁ : P.R
  value : P.AtLeast t₀ ((Z + (s.flag v).c) / factor v.resPrime m)
  deriv : P.AtLeast t₁ ((Z + (s.flag v).d) / factor v.resPrime m)
  alpha τ : P.eta (branch v m τ) ^ 2 ∣ z^2 * P.of (hot s v τ) - a*z
  beta τ : P.eta (branch v m τ) ^ 2 ∣
    z^2 * P.of (cold s v τ) - a*(t₀ + P.xi m * t₁)

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Envelope
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

variable {m : ℕ} (c : Clearing s v P m)
variable (T : Frame L P b) (I : Sector)

namespace Frame

def envelope (g : Strip b) : BProbe L I T.X :=
  T.C.star c.a (T.joint I 2 Finset.univ (fun σ => (m,σ)) g)

end Frame

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Lowering
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

variable {I : Sector} {t : ℝ}

namespace ProbeCalculus.BProbe

variable {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

theorem exists_descend (ht : 0 ≤ t) {P : BProbe L I X} (hp : P.Ceil t)
    (f : ∀ i, X i →+ Y i) (hf : ∀ᶠ i in u, Function.Surjective (f i))
    (d : ∀ i, X i →+ X i) (kill : P.pull d = ⊥)
    (hk : ∀ i x, f i x = 0 → ∃ z, d i z = x) :
    ∃ Q : BProbe L I Y, Q.pull f = P ∧ Q.Ceil t := by
  obtain ⟨F, hF, hc, he⟩ := Probe.exists_descend f P.floor hp
    (by intro r _; simpa) (by
      intro W x hx hz
      let g := fun i => Function.invFun (d i)
      have hy : W.Has (P.pull d).raw (fun i w => g i (x i w)) := by
        rw [kill]
        exact tap_map hx g
      exact (has_pull.mp hy).2.congr (Eventually.of_forall fun i => funext fun w =>
        Function.invFun_eq (hk i _ (hz i w))))
  have eq := Probe.cap_pull_of_surjective f F hF hf
  rw [Probe.cap_zero, Probe.cap_zero, he] at eq
  obtain ⟨r, hr⟩ := P.bd
  exact ⟨⟨F, hF, r, eq.symm.trans_le hr⟩, raw_injective he, hc⟩

end ProbeCalculus.BProbe

namespace Jets

/-- Multiplication by a global integer on residue alphabets. -/
def mulBy (a : 𝓞 K) {n : ℕ} (_ : ι) : ModO K n →+ ModO K n :=
  .mulLeft (modO n a)

theorem down_ker {m n : ℕ} (h : m ∣ n) (i : ι) (x : ModO K n) (hx : down h i x = 0) :
    ∃ z, mulBy (m : 𝓞 K) i z = x := by
  obtain ⟨x, rfl⟩ := modO_surjective x
  rw [down_modO, modO_eq_zero] at hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨modO n y, (map_mul (modO n) _ y).symm⟩

variable [NumberField K]

namespace Frame

variable {b : Budget p} {P : Prism p K} {T : Frame L P b} {A : BProbe L I T.X}

theorem lit_mulBy (A : BProbe L I T.X) (a : 𝓞 K) :
    (A.pull T.lit).pull (mulBy a) = (T.C.star (P.of a) A).pull T.lit :=
  (T.lit_star a A).symm

theorem lower {m : ℕ} [NeZero m] (hd : m ∣ p.val ^ b.n)
    (ha : A.Ceil t) (ht : 0 ≤ t)
    (kill : T.C.star m A = ⊥) :
    ∃ Q : BProbe L I (fun _ => ModO K m), Q.pull (down hd) = A.pull T.lit ∧ Q.Ceil t :=
  exists_descend ht (ha.pull ht _) _ (surj_down hd) (mulBy _)
    (by rw [lit_mulBy, map_natCast, kill, pull_bot])
    (down_ker hd)

end Frame

theorem down_mulBy {m n : ℕ} [NeZero m] [NeZero n] (hd : m ∣ n)
    (Q : BProbe L I (fun _ => ModO K m)) (a : 𝓞 K) :
    (Q.pull (down hd)).pull (mulBy a) = (Q.pull (mulBy a)).pull (down hd) := by
  rw [pull_pull, pull_pull]
  refine pull_congr _ (Eventually.of_forall fun i x => ?_)
  change reduce hd (modO n a * x) = modO m a * reduce hd x
  rw [map_mul, reduce_modO]

end Jets

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Optimization
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open Filter MeasureTheory Spectral Profile

variable {p : Nat.Primes} {D : Band}

structure Design (b : Budget p) (D : Band) (m : ℕ) (f : Flag) (A U Z H B : ℝ) where
  /-- Hot profile. -/
  g : Strip b
  h₁ : Strip b
  h₂ : Strip b
  /-- Extra profile on β. -/
  extra : Strip b
  /-- Its free part. -/
  free : Strip b
  high : g.High D H
  target : Strip.rect b D U ≤ g.tilt (2*Z / factor p m)
  order : h₂ ≤ h₁
  shorter : h₁ ≤ g.tilt B
  free_le : free ≤ extra
  cold : free.Ceil (A - f.w/2)
  alpha : (h₁.tilt (Z / factor p m)).Ceil (A + f.w/2)
  beta₁ : h₁.tilt ((Z+f.c) / factor p m) ≤ extra
  beta₂ : (h₂.tilt ((Z+f.c) / factor p m)).Ceil (A - f.w/2)
  deriv : h₂.tilt ((Z+f.d) / factor p m) ≤ extra
  net : 2*g.area - (h₁.area+h₂.area) + (extra.area-free.area) =
    2*(U-A)*D.len + 2*Z / factor p m * D.width - f.psi (tile p D m)

/-- Filter of sufficiently large budgets. -/
def ample (p : Nat.Primes) : Filter (Budget p) :=
  .comap (fun b => (b.energy, b.shifts, b.n)) atTop

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Separation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

variable {α β : Type*} {S : Finset α} {I : Sector}

namespace ProbeCalculus.BProbe

variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

theorem additive_down {A B : α → BProbe L I X}
    (h : (S.sup B).cap = ∑ i ∈ S, (B i).cap) (hle : ∀ i ∈ S, A i ≤ B i) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  apply (cap_finset_sup_le ..).antisymm
  rw [← sub_le_sub_iff_left (S.sup B).cap]
  calc
    _ ≤ (S.sup B).defect (S.sup A) := cap_sub_le_defect ..
    _ ≤ _ := defect_finset_sup ..
    _ = _ := by
      rw [h, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi => defect_of_ge (hle i hi)

theorem additive_fiberwise [Fintype β] [DecidableEq β]
    (A : α → BProbe L I X) (f : α → β) (B : β → BProbe L I X)
    (hle : ∀ i ∈ S, A i ≤ B (f i))
    (h : (Finset.univ.sup B).cap = ∑ j, (B j).cap)
    (hf : ∀ j, ((S.filter (fun i => f i = j)).sup A).cap =
      ∑ i ∈ S with f i = j, (A i).cap) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  let F j := S.filter (fun i => f i = j)
  have he : Finset.univ.sup (fun j => (F j).sup A) = S.sup A := by
    refine le_antisymm (Finset.sup_le fun _ _ =>
      Finset.sup_mono (Finset.filter_subset ..)) (Finset.sup_le fun i hi => ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ (f i))
      (Finset.le_sup (Finset.mem_filter.mpr ⟨hi, rfl⟩))
  rw [← he, additive_down h, ← Finset.sum_fiberwise S f]
  · exact Finset.sum_congr rfl fun j _ => hf j
  · refine fun j _ => Finset.sup_le fun i hi => ?_
    obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp hi
    exact hle i hm

end ProbeCalculus.BProbe

namespace Jets

variable {b : Budget p}

namespace Strip

instance instDistribLattice : DistribLattice (Strip b) where
  le_sup_inf _ _ _ _ := le_sup_inf

end Strip

namespace Frame

variable [NumberField K] {P : Prism p K} (T : Frame L P b)
variable {m j : ℕ}

theorem le_F_sup (g : α → Strip b) (A : α → BProbe L I T.X)
    (hle : ∀ i ∈ S, A i ≤ T.F I (g i)) :
    S.sup A ≤ T.F I (S.sup g) :=
  Finset.sup_le fun i hi => (hle i hi).trans (T.F_mono I (Finset.le_sup hi))

theorem additive_split (g : α → Strip b) (A : α → BProbe L I T.X)
    (hle : ∀ i ∈ S, A i ≤ T.F I (g i))
    (hd : (S : Set α).Pairwise fun i k => Disjoint (g i) (g k)) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hd
    have h₀ := fun k hk => hle k (Finset.mem_insert_of_mem hk)
    have disj : Disjoint (g i) (S.sup g) :=
      Finset.disjoint_sup_right.mpr fun _ hk =>
        (hd.2 _ hk (by rintro rfl; exact hi hk)).1
    rw [Finset.sum_insert hi, Finset.sup_insert,
      T.cap_split I disj (hle i (Finset.mem_insert_self ..)) (T.le_F_sup g A h₀), ih h₀ hd.1]

variable (hu : ‖(discr K : ℂ_[p])‖ = 1) (hm : m ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
include hu hm hj₀ hj

theorem additive_unram (I : Sector) (g : Strip b) :
    (T.joint I j Finset.univ (fun σ => (m,σ)) g).cap =
      ∑ σ, (T.jet I (m,σ) j g).cap := by
  let : LinearOrder (K →+* ℂ_[p]) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨D, hd⟩ := g.exists_on
  have hc : P.contacts Finset.univ (fun σ => (m,σ)) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ hτ => ?_
    rw [Prism.w, P.contact_unram hu m (Finset.mem_filter.mp hτ).2.ne',
      Real.log_one, neg_zero, zero_div]
  rw [T.cap_joint I (fun _ _ => hm)
    (show Function.Injective (fun σ : K →+* ℂ_[p] => (m,σ)) from
      fun _ _ he => congrArg Prod.snd he).injOn hj₀ hj (D := D),
    hc, mul_zero, mul_zero, sub_zero, mul_left_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  · exact Finset.sum_congr rfl fun σ _ => (T.cap_jet I hm hj g).symm
  · rw [hc, mul_zero]
    exact ⟨hd, fun r hr => mul_nonneg (D.mem_pos hr).le (g.nonneg _)⟩

theorem additive_slots (σ : α → (K →+* ℂ_[p])) (g : α → Strip b)
    (A : α → BProbe L I T.X)
    (hle : ∀ i ∈ S, A i ≤ T.jet I (m,σ i) j (g i))
    (hd : (S : Set α).Pairwise fun i k => σ i = σ k → Disjoint (g i) (g k)) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  classical
  refine additive_fiberwise A σ (fun i => T.jet I (m,i) j (S.sup g))
    (fun i hi => (hle i hi).trans (T.jet_mono I _ _ (Finset.le_sup hi)))
    (T.additive_unram hu hm hj₀ hj I _) ?_
  refine fun _ => T.additive_split g A ?_ ?_
  · exact fun i hi => (hle i (Finset.mem_filter.mp hi).1).trans (T.jet_le _ _ _ _)
  · intro i hi k hk hik
    obtain ⟨him, hie⟩ := Finset.mem_filter.mp hi
    obtain ⟨hkm, hke⟩ := Finset.mem_filter.mp hk
    exact hd him hkm hik (hie.trans hke.symm)

end Frame
end Jets
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Mark
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

/-! ## Preliminaries -/

variable {I : Sector}

variable (F : Fold v.resPrime s.band)

/-! ## Marker -/

namespace Frame

variable (T : Frame L P b)

def entry (i : s.Rows) (k) : (s.Rows → b.alphabet K) →+ T.X k :=
  (T.lit k).comp (Pi.evalAddMonoidHom _ i)

/-- Marker of depth j. A profile for each folded piece. -/
def mark (I : Sector) (j : ℕ) (g : Band → Strip b) :
    BProbe L I (fun _ => s.Rows → b.alphabet K) :=
  F.parts.sup fun D =>
    (F.shifts D).sup fun m =>
      Finset.univ.sup fun τ =>
        (T.jet I (branch v m τ) j (g D)).pull (T.entry (s.slot τ))

end Frame

/-! ## Regrouping by rows -/

namespace Fold

/-- Channels occupying a row on a folded piece. -/
def group (D : Band) (i : s.Rows) : Finset (ℕ × Gal(K/ℚ)) :=
  ((F.shifts D) ×ˢ Finset.univ).filter fun k => s.slot k.2 = i

def channel (v : FinPlace K) (k : ℕ × Gal(K/ℚ)) : Slot v.resPrime K :=
  branch v k.1 k.2

def collisions (P : Prism v.resPrime K) (D : Band) (i : s.Rows) : ℝ :=
  letI : LinearOrder (ℕ × Gal(K/ℚ)) := IsWellOrder.linearOrder WellOrderingRel
  P.contacts (F.group D i) (channel v)

/-- Contact loss at scale 1, depth 1. -/
def loss (P : Prism v.resPrime K) : ℝ :=
  ∑ D ∈ F.parts, D.width * ∑ i, F.collisions P D i

end Fold

namespace Frame

variable (T : Frame L P b)

def batch (I : Sector) (j : ℕ) (g : Band → Strip b) (D : Band) (i : s.Rows) :
    BProbe L I T.X :=
  T.joint I j (F.group D i) (Fold.channel v) (g D)

end Frame

/-! ## Height and budget thresholds -/

namespace Fold

structure Active (P : Prism v.resPrime K) (j : ℕ) (g : Band → Strip b)
    (t x : ℝ) (hx : 0 < x) : Prop where
  pos : 0 ≤ t
  shifts_ok D : D ∈ F.parts → ∀ m ∈ F.shifts D, m ≤ b.shifts
  flat D : D ∈ F.parts → (g D).Flat (D.scale x hx) t
  high D : D ∈ F.parts → ∀ i, (g D).High (D.scale x hx) ((j:ℝ)^2 * F.collisions P D i)

end Fold

/-! ## Capacity -/

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Savings
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable {I : Sector}

/-! ## Linear combinations with coefficients -/

namespace Coeff

variable {X : ι → Type} [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable (f g : ∀ i, Y i →+ X i)

/-- Linear combination. -/
def row (x y : R) (i) : Y i →+ X i :=
  (C.act x i).comp (f i) + (C.act y i).comp (g i)

end Coeff

namespace Frame

variable (T : Frame L P b)

/-! ## Tile request -/

variable (α β : ∀ i, Y i →+ T.X i)

/-- Requests on the linear rows of the slots. -/
def requests (I : Sector) (s : Input K) (D : Band) (m : ℕ) (U : ℝ) : BProbe L I Y :=
  Finset.univ.sup fun τ =>
    (T.jet I (branch v m τ) 2 (Strip.rect b D U)).pull
      (T.C.row α β (P.of (hot s v τ)) (P.of (cold s v τ)))

variable {m : ℕ} {D : Band} {A U H B : ℝ} (c : Clearing s v P m)

/-- Common argument. -/
def common := T.C.row α β c.z (c.t₀ + P.xi m * c.t₁)

/-- Supply frame probes on a form up to height t. -/
def Covers (G : BProbe L I Y) (t : ℝ) : Prop :=
  ∀ Q : BProbe L I T.X, Q.Ceil t → Q.pull α ≤ G

variable {α β} {G : BProbe L I Y}
variable (R : Design b D m (s.flag v) A U c.Z H B)

/-- Extra first-layer request on β. -/
def extra (β : ∀ i, Y i →+ T.X i) : BProbe L I Y :=
  (T.block I m 1 R.extra).pull β

/-- Two shorter profiles. -/
def shorter : BProbe L I T.X :=
  T.block I m 1 R.h₁ ⊔ T.block I m 2 R.h₂

end Frame

/-! ## Net tile price -/

/-- Price of the slot requests after flag taps, for one frequency band. -/
def remainder (s : Input K) (v : FinPlace K) (A U : ℝ) (D : Band) : ℝ :=
  Module.finrank ℚ K * (2*(U-A)*D.len - (s.flag v).psi D - 2 * s.δ v * D.width)
    + 2 * Real.log (v.abv (discr K)) * D.width

/-- Condition for a budget, uniformly in the frame. -/
def Priced (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    (b : Budget v.resPrime) (A U : ℝ) (D : Band) (m : ℕ) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b)
    {I : Sector} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {α β : ∀ i, Y i →+ T.X i} {G : BProbe L I Y},
    T.Covers α G (A+(s.flag v).w/2) →
    T.Covers β G (A-(s.flag v).w/2) →
    (T.requests α β I s D m U).defect G ≤ remainder s v A U (tile v.resPrime D m)

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_OverlapMeet
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

namespace FlagOverlap
open ScaledModel (overlapCoords)

variable {I : Sector} {A U : ℝ} {F : Fold v.resPrime s.band}

/-! ## Coordinates and taps -/

abbrev Coord (s : Input K) (b : Budget v.resPrime) :=
  overlapCoords s → b.alphabet K

def entry (r : s.Rows) : Coord s b →+ b.alphabet K :=
  Pi.evalAddMonoidHom _ (.inl r)

def rows : Coord s b →+ (s.Rows → b.alphabet K) :=
  AddMonoidHom.pi entry

def cipher (r : s.Rows) : Coord s b →+ b.alphabet K where
  toFun x := x (.inl r) - ∑ i, modO _ (s.L r i) * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel

def flag (f : Fin 2 → ℤ) : Coord s b →+ b.alphabet K where
  toFun x := ∑ i, (f i : b.alphabet K) * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

abbrev alpha (s : Input K) (b : Budget v.resPrime) : Coord s b →+ b.alphabet K :=
  flag (s.flag v).α

abbrev beta (s : Input K) (b : Budget v.resPrime) : Coord s b →+ b.alphabet K :=
  flag (s.flag v).β

def listen (t : ℝ) (f : Coord s b →+ b.alphabet K) : BProbe L I (fun _ => Coord s b) :=
  (tap t).pull (fun _ => f)

def taps (A U : ℝ) : BProbe L I (fun _ => Coord s b) :=
  Finset.univ.sup (fun r => listen U (cipher r)) ⊔
  (listen (A + (s.flag v).w/2) (alpha s b) ⊔ listen (A - (s.flag v).w/2) (beta s b))

/-! ## Markers -/

variable (T : Frame L P b)

def lit (f : Coord s b →+ b.alphabet K) (i) : Coord s b →+ T.X i :=
  (T.lit i).comp f

def want (I : Sector) (U : ℝ) (D : Band) (m : ℕ) (τ : Gal(K/ℚ)) :
    BProbe L I (fun _ => Coord s b) :=
  (T.jet I (branch v m τ) 2 (Strip.rect b D U)).pull (lit T (entry (s.slot τ)))

def marker (F : Fold v.resPrime s.band) (I : Sector) (U : ℝ) :=
  F.parts.sup fun D => (F.shifts D).sup fun m => Finset.univ.sup (want (s := s) T I U D m)

/-- The overlap meet over the high-precision alphabet, at floor zero. -/
def meet (F : Fold v.resPrime s.band) (I : Sector) (A U : ℝ) :=
  marker T F I U ⊓ taps A U

/-! ## Defect -/

/-- Target overlap. -/
def gain (s : Input K) (v : FinPlace K) (A loss : ℝ) : ℝ :=
  Module.finrank ℚ K * (2 * s.band.len * A + (s.flag v).psi s.band +
    2 * s.band.width * s.δ v) -
    2 * s.band.width * Real.log (v.abv (discr K)) - 4 * loss

end FlagOverlap
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_OverlapDescent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

namespace FlagOverlap
open ScaledModel (overlapCoords)

variable {I : Sector} {A U : ℝ} {F : Fold v.resPrime s.band}

section
omit [NumberField K]

def lower {n n' : ℕ} {α : Type} (h : n ∣ n') (i : ι) :
    (α → ModO K n') →+ (α → ModO K n) :=
  AddMonoidHom.pi (fun k => (down h i).comp (Pi.evalAddMonoidHom _ k))

end

def mulAll (n : ℕ) (i : ι) : Coord s b →+ Coord s b :=
  AddMonoidHom.pi (fun k => (mulBy (n : 𝓞 K) i).comp (Pi.evalAddMonoidHom _ k))

end FlagOverlap
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_MarkerReadings
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Profile Filter

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {s : Slot K} {t : ℝ}

namespace ScaledModel.Feeds

variable {c : Cut} {x y : W.Val (fun _ => 𝓞 K)}

variable {α : Type*} {z : α → W.Val (fun _ => 𝓞 K)} {d : Finset α}

theorem typed (hx : L.Feeds W c s t x) : W.Typed c.I x := by
  induction hx with
  | exact hx => exact hx.typed
  | add _ _ ih jh => exact ih.add jh
  | smul _ a ih => exact ih.map fun _ z => a * z
  | @mul a s _ _ x y _ hx hy =>
    rw [← smul_inv_smul s.σ x, ← smul_inv_smul s.σ y]
    exact ((hx.typed.map fun _ z => s.σ • z).mono a.left_le).mul
          ((hy.typed.map fun _ z => s.σ • z).mono a.right_le)

theorem floor (hx : L.Feeds W c s t x) : W.At 0 x := by
  induction hx with
  | exact hx => exact hx.floor
  | add _ _ ih jh => exact ih.add jh
  | smul _ a ih => exact ih.map fun _ z => a * z
  | @mul a s _ _ x y _ hx hy =>
    rw [← smul_inv_smul s.σ x, ← smul_inv_smul s.σ y]
    exact (hx.floor.map fun _ z => s.σ • z).mul (hy.floor.map fun _ z => s.σ • z)

end ScaledModel.Feeds

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Requests
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.atShift_ξ _root_.OAI.NumberTheory.Beal.Jets.Fontaine.bracket_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.frob_br _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Beal.Jets.Fontaine.θ_param _root_.OAI.NumberTheory.Beal.Jets.Prism.contacts_empty _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {q t l u : ℝ} {D : Band} {a : Angle}

namespace Strip

section
variable {p : Nat.Primes} {b : Budget p} {g f f' : Strip b}

/-- Jet profile on a band through height t (at the given
relative-to-absolute frequency conversion factor). -/
def Wants (g : Strip b) (q : ℝ) (D : Band) (t : ℝ) : Prop :=
  g.Ceil t ∧ ∀ r, 0 < r → q*r ∉ D → g r = 0

/-- Maximal leaf request, clipped to the budget. -/
def leaf (b : Budget p) (hq : 0 < q) (a : Angle) (D : Band) (t : ℝ) : Strip b :=
  clip b _ (((a.leaf D).window_up 0 t).dilate hq)

theorem leaf_le (hq : 0 < q) (r : ℝ) (hr : 0 < r) :
    leaf b hq a D t r ≤ (a.leaf D).up 0 t (q*r) := by
  rw [leaf, clip_apply hr]
  exact min_le_left ..

theorem ratio_pos (a : Angle) : 0 < (1-a.η)/2 := by linarith [a.small]

def Lit (a : Angle) (f : Strip b) (q : ℝ) (D : Band) (t : ℝ) : Prop :=
  ∀ {r r' : ℝ}, 0 < r → q*r ∈ D →
    r' ∈ Set.Icc ((1-a.η)/2*r) ((1+a.η)/2*r) →
    min (r * ((1-a.η)/2*t)) b.energy ≤ r' * f r'

theorem lit_bot : Lit a (⊥ : Strip b) q D 0 := by
  intro r r' _ _ _
  rw [bot_apply, mul_zero, mul_zero, mul_zero]
  exact min_le_left ..

theorem lit_leaf (hq : 0 < q) (ht : 0 ≤ t) :
    Lit a (leaf b hq a D t) q D t := by
  intro r r' hr hd h
  have hr' := (mul_pos (ratio_pos a) hr).trans_le h.1
  have hleaf : q*r' ∈ a.leaf D := by
    constructor
    · rw [Angle.leaf_lo]
      exact (mul_le_mul_of_nonneg_left hd.1 (ratio_pos a).le).trans
        ((mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left h.1 hq.le))
    · rw [Angle.leaf_hi]
      refine (mul_le_mul_of_nonneg_left h.2 hq.le).trans_lt ?_
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left hd.2 (by linarith [a.pos])
  rw [leaf, clip_apply hr', (a.leaf D).up_of_mem _ _ hleaf, max_eq_right ht,
    mul_min_of_nonneg _ _ hr'.le, mul_div_cancel₀ _ hr'.ne',
    mul_left_comm r, ← mul_assoc]
  exact min_le_min (mul_le_mul_of_nonneg_right h.1 ht) le_rfl

theorem Wants.gate (hg : g.Wants q D t) (ht : t ≤ (1-a.η)/2 * (l+u))
    (hl : Lit a f q D l) (hu : Lit a f' q D u) :
    Gate a f f' g := by
  intro r₁ r₂ r hr _ h₁ h₂
  have n₁ : 0 ≤ r₁ * f r₁ :=
    mul_nonneg ((mul_pos (ratio_pos a) hr).trans_le h₁.1).le (f.nonneg _)
  have n₂ : 0 ≤ r₂ * f' r₂ :=
    mul_nonneg ((mul_pos (ratio_pos a) hr).trans_le h₂.1).le (f'.nonneg _)
  by_cases hd : q*r ∈ D
  · rcases min_le_iff.mp (hl hr hd h₁) with h | h
    · rcases min_le_iff.mp (hu hr hd h₂) with h' | h'
      · refine le_trans ?_ (add_le_add h h')
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((hg.1 r hr).trans ht) hr.le
      · exact (g.low hr).trans (h'.trans (le_add_of_nonneg_left n₁))
    · exact (g.low hr).trans (h.trans (le_add_of_nonneg_right n₂))
  · rw [hg.2 r hr hd, mul_zero]
    exact add_nonneg n₁ n₂

end
end Strip

namespace Ready

variable [Profiles] (h : Ready T)
variable {m : ℕ} {τ : Gal(K/ℚ)} {g : Strip b}

include h

theorem leaf {I : Sector} (hm : m ≤ b.shifts)
    (hx : L.RealizesProfile W (.full I) ((a.leaf D).up 0 t) (τ⁻¹ • x)) :
    W.Has (T.jet I (m,emb v τ) 1
      (Strip.leaf b (freq_pos (v := v) (m := m) h.pos) a D t)).raw (T.push W x) :=
  World.supplies_full.mp (h.of_realizesProfile hm hx ((a.leaf D).window_up ..) (Strip.leaf_le _))

section
variable (hm : m ≤ b.shifts)
variable (hx : L.RealizesProfile W (.full a.left) ((a.leaf D).up 0 l) (τ⁻¹ • x))
variable (hy : L.RealizesProfile W (.full a.right) ((a.leaf D).up 0 u) (τ⁻¹ • y))
variable (hl : 0 ≤ l) (hu : 0 ≤ u) (hg : g.Wants (freq v κ m) D t)
include hm hx hy hl hu hg

theorem mul_one (ht : t ≤ (1-a.η)/2 * (l+u)) :
    W.Supplies a.cut (T.jet a.mid (m,emb v τ) 1 g) (T.push W (x*y)) := by
  rw [map_mul]
  refine T.gate_one (s := (m,_)) hm ?_ (h.leaf hm hx) (h.leaf hm hy)
  exact hg.gate ht (Strip.lit_leaf _ hl) (Strip.lit_leaf _ hu)

theorem mul_two (ht : t ≤ (1-a.η)/2 * min l u) :
    W.Supplies a.cut (T.jet a.mid (m,emb v τ) 2 g) (T.push W (x*y)) := by
  rw [map_mul]
  rw [mul_min_of_nonneg _ _ (Strip.ratio_pos a).le, le_min_iff] at ht
  refine T.gate_two (s := (m,_)) hm ?_ ?_ (h.leaf hm hx) (h.leaf hm hy)
  · refine hg.gate ?_ (Strip.lit_leaf _ hl) Strip.lit_bot
    simpa using ht.1
  · refine hg.gate ?_ Strip.lit_bot (Strip.lit_leaf _ hu)
    simpa using ht.2

end

theorem feeds (hm : m ≤ b.shifts) {c : Cut} {s : OAI.NumberTheory.Beal.Slot K}
    (hx : L.Feeds W c s t x) (hg : g.Wants (freq v κ m) s.band t) :
    W.Supplies c (T.jet c.J (m,emb v s.σ) 2 g) (T.push W x) := by
  induction hx with
  | exact hx => exact Frame.supply_exact (T.ceil_jet _ _ _ hg.1) hx
  | add _ _ ih jh => rw [map_add]; exact (ih hg).add (jh hg)
  | smul _ z ih => exact Frame.supply_smul (T.stable_jet _ _ _ _) (ih hg) z
  | @mul a s t u x y ht hx hy =>
    have hu : 0 ≤ u := le_trans (mul_nonneg (by norm_num) hg.1.nonneg) ht
    apply h.mul_two hm hx hy hu hu hg
    rw [min_self]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (by linarith [a.small] : (1:ℝ)/4 ≤ _) hu)
    linarith

end Ready
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Extraction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace FlagOverlap
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open ScaledModel (overlapCoords)

variable {c : Cut} {d : ℝ}

/-! ## Supply above the basal height -/

section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : BProbe L c.J X} {G : BProbe L c.J Y} {x : W.Val X}

def Gets (W : World L) (c : Cut) (d : ℝ) (P : BProbe L c.J X) (x : W.Val X) : Prop :=
  W.Has ((P.raw.shift (up d)).focus c.I 0) x

variable {K : Type} [Field K] [NumberField K]
variable {α : Type} {x : α → W.Val (fun _ => 𝓞 K)}

def reduceTuple (n : ℕ) (W : World L) (x : α → W.Val (fun _ => 𝓞 K)) :
    W.Val (fun _ => α → ModO K n) :=
  fun i w j => modO n (x j i w)

end

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b}

variable {s : Spectral.Input K} {F : Fold v.resPrime s.band}
variable {A U : ℝ} {x : overlapCoords s → W.Val (fun _ => 𝓞 K)}

/-! ## Taps -/

/-! ## Markers -/

structure Sized (F : Fold v.resPrime s.band) (b : Budget v.resPrime) (d U : ℝ) : Prop where
  shifts D : D ∈ F.parts → ∀ m ∈ F.shifts D, m ≤ b.shifts
  flat D : D ∈ F.parts → (Strip.rect b D (d+U)).Flat D (d+U)

end FlagOverlap
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Frobenius
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {c : Cut} {f : ℝ → ℝ}

variable [IsGalois ℚ K]

/-- Twisting the slot to multiply frequency by p. -/
def twist (v : FinPlace K) (τ : Gal(K/ℚ)) : Gal(K/ℚ) :=
  τ * (frob v)⁻¹

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Tile
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

variable {I : Sector} {t : ℝ}

namespace ProbeCalculus.BProbe

variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable (g : ∀ i, Y i → X i)

theorem read_bot : (⊥ : BProbe L I X).read g = ⊥ := by
  rw [read, raw_bot, Probe.read_tap atom_typed, Read.tap_zero]

theorem read_sup (P Q : BProbe L I X) : (P ⊔ Q).read g = P.read g ⊔ Q.read g :=
  Probe.read_sup atom_typed ..

theorem read_finset_sup {α : Type*} (S : Finset α) (p : α → BProbe L I X) :
    (S.sup p).read g = S.sup (fun i => (p i).read g) :=
  through_sup (fun p => read p g) (read_sup g) (read_bot g) ..

theorem cost_read_sub (P Q : BProbe L I X) :
    (P.read g).cost - (Q.read g).cost ≤ scale u I (P.defect Q) := by
  rw [sub_le_iff_le_add', scale_defect]
  exact (Probe.read_ub atom_typed ..).cost

theorem cost_read_le (P : BProbe L I X) : (P.read g).cost ≤ scale u I P.cap := by
  simpa only [read_bot, Read.cost_bot, sub_zero, defect_bot] using cost_read_sub g P ⊥

theorem cost_read_eq_of_le {P Q : BProbe L I X} (h : P ≤ Q)
    (he : (Q.read g).cost = scale u I Q.cap) :
    (P.read g).cost = scale u I P.cap :=
  (cost_read_le _ _).antisymm (by
    simpa only [he, defect_of_ge h, map_sub, sub_le_sub_iff_left] using cost_read_sub g Q P)

/-- Paying above a tap floor is equivalent to paying for the cooled probe. -/
theorem raise_cool (P : BProbe L I X) (ht : 0 ≤ t) :
    ((P.cool t).read g).raise t =
      (Read.tap (up t) (fun _ => id)) ⊔ P.read g := by
  refine Read.ext fun W y hy => ?_
  have yt := (World.assigns_atom.mp hy).1
  rw [World.sees_sup, World.sees_tap, sees_read, and_iff_right hy, and_iff_right hy,
    World.sees_raise ht, sees_read, World.assigns_atom, World.shift_typed,
    and_iff_right yt, World.shift_at, zero_sub, neg_neg, raw_cool P ht, World.has_sup,
    World.has_shift, World.has_tap, World.shift_typed, World.shift_at, zero_sub, neg_neg]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, yt.map g, h.1.map g⟩⟩

end ProbeCalculus.BProbe

namespace Jets

variable {b : Budget p}

/-- Read cost saturation extends from tiny rectangles. -/
theorem Curved.cost_sat {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] {A : Strip b → BProbe L I X}
    (h : Curved A) (c : ℝ) (hc : ∀ g, (A g).cap = c * g.area)
    (y : ∀ i, Y i → X i)
    {E : ℝ} (hE : 0 < E)
    (tiny : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      ((A g).read y).cost = scale u I (A g).cap)
    {g : Strip b} (hs : g.Simple) : ((A g).read y).cost = scale u I (A g).cap := by
  obtain ⟨D, hd, ho⟩ := hs
  obtain ⟨f, k, t, _, _, ht, chord, hf, hl⟩ := Strip.reflect ho hE
  have eq : ((A k).read y).cost =
      (1-t) • scale u I (A f).cap + t • scale u I (A g).cap := by
    rw [tiny k hd hf hl, hc, hc, hc, ← map_smul, ← map_smul, ← map_add,
      chord.area, smul_eq_mul, smul_eq_mul]
    congr 1
    ring
  apply (cost_read_le _ _).antisymm
  by_contra! lt
  exact lt_irrefl _ <| calc
    ((A k).read y).cost ≤
        (1-t) • ((A f).read y).cost + t • ((A g).read y).cost :=
      (h chord y).cost chord.1
    _ < ((A k).read y).cost := by
      rw [eq]
      exact add_lt_add_of_le_of_lt
        (smul_le_smul_of_nonneg_left (cost_read_le _ _) (sub_nonneg.mpr chord.1.2))
        (smul_lt_smul_of_pos_left lt ht)

namespace Frame

variable [NumberField K] {P : Prism p K} (T : Frame L P b)
variable {m j : ℕ} {g : Strip b}

/-- Saturation on lifted tiles. -/
theorem cost_tile (hm : m ≤ b.shifts) (hj : j ≤ 2)
    (y : ModO K (p.val ^ j) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x)
    (hs : g.Simple) {A : BProbe L I T.X} (ha : A ≤ T.block I m j g) :
    ((A.pull T.lit).read (fun _ x => modO _ (y x))).cost = scale u I A.cap := by
  rw [read_pull]
  refine cost_read_eq_of_le _ ha ?_
  have curved : Curved (T.block I m j) := Curved.pull (T.interp_F I) _
  refine Curved.cost_sat curved (j * Module.finrank ℚ K)
    (fun f => (T.cap_block I hm hj f).trans (mul_assoc ..).symm)
    _ (threshold_pos p m) ?_ hs
  intro f D t hd hf hl
  have jb : j ≤ b.n := by have := b.big; omega
  have e (i : ι) : (fun x => down (pow_dvd_pow p.val jb) i (modO _ (y x))) = id :=
    funext fun x => (down_modO ..).trans (hy x)
  rw [← read_pull, T.lit_block I hd hf hl jb, read_pull, funext e,
    cost_read_id, cap_tap_prime K p j hf.1, T.cap_block I hm hj,
    hf.area, hd.len]

end Frame
end Jets
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Sweep
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

section

variable {p : Nat.Primes}

/-! ## Rectangles -/

variable {κ : ℝ} {D B : Band} {t u H : ℝ}
variable {b : Budget p} {g : Strip b}

theorem Strip.Flat.cool (hf : g.Flat D t) {d : ℝ} (hd : 0 ≤ d) :
    (g.cool d).Flat D (max (t-d) 0) := by
  refine ⟨le_max_right .., fun r _ => ?_⟩
  rw [g.cool_apply hd]
  by_cases hr : r ∈ D
  · rw [hf.of_mem hr, D.up_of_mem _ _ hr, max_eq_right (le_max_right ..), max_comm]
  · rw [hf.onBand hr, D.up_of_notMem _ _ hr, max_eq_left (sub_nonpos.mpr hd)]

theorem Strip.cool_mono {f g : Strip b} (h : f ≤ g) {d : ℝ} (hd : 0 ≤ d) :
    f.cool d ≤ g.cool d := by
  intro r
  rw [f.cool_apply hd, g.cool_apply hd]
  exact max_le_max le_rfl (sub_le_sub_right (h r) _)

/-- Chart for taking rectangles in a simple absolute band. -/
structure Chart (b : Budget p) (κ : ℝ) (B : Band) (H : ℝ) : Prop where
  pos : 0 < κ
  short : B.hi ≤ p.val * B.lo
  height : 0 ≤ H
  room : need κ B H ≤ b.energy

namespace Chart
variable (C : Chart b κ B H)

def rel (C : Chart b κ B H) (D : Band) : Band := D.scale _ (inv_pos.mpr C.pos)

theorem mem {r : ℝ} : r ∈ C.rel D ↔ κ*r ∈ D := by
  rw [rel, Band.mem_scale, div_inv_eq_mul, mul_comm]

theorem rel_mono : Monotone C.rel :=
  fun _ _ h _ hr => C.mem.mpr (h (C.mem.mp hr))

theorem simple (h : g.On (C.rel B)) : g.Simple :=
  h.simple (by
    rw [rel, Band.hi_scale, Band.lo_scale, mul_left_comm (p.val:ℝ)]
    exact mul_le_mul_of_nonneg_left C.short (inv_pos.mpr C.pos).le)

@[simp] theorem len : (C.rel D).len = D.len := Band.len_scale ..

def rect (C : Chart b κ B H) (D : Band) (t : ℝ) : Strip b :=
  Strip.rect b (C.rel D) t

theorem flat (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (C.rect D t).Flat (C.rel D) t :=
  Strip.rect_flat ht ((mul_le_mul (Band.le_iff.mp (C.rel_mono hd)).2 ht' ht
    (C.rel B).hi_pos.le).trans C.room)

theorem full : (C.rect B H).Simple :=
  C.simple (C.flat le_rfl C.height le_rfl).onBand

theorem mono {D' : Band} (h : D ≤ D') (ht : 0 ≤ t) (hle : t ≤ u) :
    C.rect D t ≤ C.rect D' u :=
  let ⟨ho, hc⟩ := (Strip.le_rect ht).mp (le_refl (C.rect D t))
  (Strip.le_rect (ht.trans hle)).mpr ⟨ho.mono (C.rel_mono h), hc.mono hle⟩

theorem wants (ht : 0 ≤ t) : (C.rect D t).Wants κ D t :=
  let ⟨ho, hc⟩ := (Strip.le_rect ht).mp (le_refl (C.rect D t))
  ⟨hc, fun _ _ hn => ho (mt C.mem.mp hn)⟩

theorem area (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (C.rect D t).area = D.len * t := by rw [(C.flat hd ht ht').area, C.len]

theorem area_cool (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H)
    {d : ℝ} (hd' : 0 ≤ d) :
    ((C.rect D t).cool d).area = D.len * max (t-d) 0 := by
  rw [((C.flat hd ht ht').cool hd').area, C.len]

end Chart

end

/-! ## Sweep pack -/

open OAI.NumberTheory.Transcendence.Arith

namespace Sweep

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable (T : Frame L.series P b) {x y : W.Val (fun _ => 𝓞 K)}

variable {B : Band} {H : ℝ} (C : Chart b κ B H) (c : Cut)
variable {i : OAI.NumberTheory.Beal.Slot K} {t d : ℝ}

def jet (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) : BProbe L.series c.J T.X :=
  T.jet c.J (0,emb v i.σ) 2 (C.rect i.band t)

/-- On literals. -/
def probe (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) := (jet T C c i t).pull T.lit

theorem cap (hi : i.band ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (probe T C c i t).cap = 2 * (i.band.len * t) := by
  rw [probe, T.cap_lit C.full, jet, T.cap_two _ (s := (0,_)) (Nat.zero_le _),
    C.area hi ht ht']
  exact (T.jet_le _ _ _ _).trans (T.F_mono _ (C.mono hi ht ht'))

theorem defect (hi : i.band ≤ B) (hd : 0 ≤ d) (ht : d ≤ t) (ht' : t ≤ H) :
    (probe T C c i t).defect (probe T C c i d) = 2 * (i.band.len * (t-d)) := by
  rw [defect_of_ge, cap T C c hi (hd.trans ht) ht', cap T C c hi hd (ht.trans ht'),
    mul_sub, mul_sub]
  exact pull_mono _ (T.jet_mono _ _ _ (C.mono le_rfl hd ht))

variable {s : Finset (OAI.NumberTheory.Beal.Slot K)}

def cooled (s : Finset (OAI.NumberTheory.Beal.Slot K)) (d : ℝ) : BProbe L.series c.J T.X :=
  s.sup fun i => (jet T C c i H).cool d

theorem cooled_le (inB : ∀ i ∈ s, i.band ≤ B) (d : ℝ) :
    cooled T C c s d ≤ T.block c.J 0 2 (C.rect B H) :=
  Finset.sup_le fun i hi => (cool_le _ _).trans <|
    (T.jet_le_block _ _ _ _).trans (T.block_mono _ _ _ (C.mono (inB i hi) C.height le_rfl))

section
variable (hu : v.abv (discr K) = 1)
variable (inB : ∀ i ∈ s, i.band ≤ B)
variable (apart : (s : Set (OAI.NumberTheory.Beal.Slot K)).Pairwise fun i j => i.σ = j.σ →
  Disjoint (i.band : Set ℝ) (j.band : Set ℝ))
variable (hd : 0 ≤ d) (hd' : d ≤ H)
include hu inB apart hd hd'

theorem cap_cooled :
    (cooled T C c s d).cap = 2 * ((∑ i ∈ s, i.band.len) * (H-d)) := by
  rw [cooled, T.additive_slots ((discr_norm v).trans hu) (Nat.zero_le _)
    (by decide : 1 ≤ 2) le_rfl (fun i => emb v i.σ) (fun i => C.rect i.band H)]
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [jet, T.jet_cool _ _ _ _ hd, T.cap_two _ (s := (0,_)) (Nat.zero_le _),
      C.area_cool (inB i hi) C.height le_rfl hd, max_eq_left (sub_nonneg.mpr hd')]
  · exact fun _ _ => cool_le _ _
  · intro i hi j hj h eq
    exact (C.flat (inB i hi) C.height le_rfl).onBand.disjoint
      (C.flat (inB j hj) C.height le_rfl).onBand
      (Set.disjoint_left.mpr fun _ h₁ h₂ =>
        Set.disjoint_left.mp (apart hi hj h (emb_inj v eq))
          (C.mem.mp h₁) (C.mem.mp h₂))

theorem joint (y : ScaledModel.sweepTile v → 𝓞 K) (hy : ∀ z, modO _ (y z) = z) :
    let tap : Read L.series (fun _ => Env.atom c.J (ScaledModel.sweepTile v)) :=
      Read.tap (up d) (fun _ => id)
    (tap ⊔ s.sup (fun i => (probe T C c i H).read (fun _ z => modO _ (y z)))).cost =
      tap.cost + Asymptotic.const L.U (c.J.mass * 2 * (∑ i ∈ s, i.band.len) * (H-d)) := by
  have he : ((s.sup (fun i => probe T C c i H)).cool d) =
      (cooled T C c s d).pull T.lit := by
    simp only [probe, cooled, cool_finset_sup, cool_pull, pull_finset_sup]
  dsimp only
  rw [← read_finset_sup, ← raise_cool _ _ hd, Read.cost_raise _ hd, he,
    T.cost_tile (Nat.zero_le _) le_rfl y hy C.full (cooled_le T C c inB d),
    cap_cooled T C c hu inB apart hd hd', add_comm, scale_apply]
  simp only [mul_assoc]

end

theorem stable (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) : (probe T C c i t).Stable :=
  (T.stable_jet _ _ _ _).pull T.literal

def pack [Profiles] (C : Chart b κ B H) (c : Cut) (h : Ready T)
    (hu : v.abv (discr K) = 1) : L.SweepPack c B H where
  N := v.resPrime.val ^ b.n
  jet i t := (probe T C c i t).raw
  floor _ _ _ _ _ := floor _
  ceil _ _ _ ht _ := (T.ceil_jet _ _ _ (C.wants ht).1).pull ht _
  stable i _ a _ _ _ := stable T C c i _ (fun _ => a)
  supply _ _ _ hx _ ht _ :=
    Frame.supply_lit (c := c) hx.typed hx.floor
      (h.feeds (Nat.zero_le _) hx (by rw [freq_zero]; exact C.wants ht))
  defect i _ _ hi hd ht ht' := by
    rw [defect_raw, defect T C c hi hd ht ht']
    simp only [mul_assoc]
  joint y hy inB apart hd hd' := joint T C c hu inB apart hd hd' y hy

end Sweep

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Taper
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.atShift_ξ _root_.OAI.NumberTheory.Beal.Jets.Fontaine.bracket_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.frob_br _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Beal.Jets.Fontaine.θ_param _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

-- Kept abstract to help kernel replay performance.
theorem Coeff.star_merge {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {R : Type} [CommRing R] {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
    {I : Sector} (C : Coeff u R X) {m x y z : BProbe L I X} {a : R}
    (hm : m = x ⊔ y) (hx : C.star a x = ⊥) (hy : C.star a y = z) :
    C.star a m ≤ z := by apply le_of_eq; rw [hm, C.star_sup, hx, hy, bot_sup_eq]

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

structure Taper (T : Frame L.series P b) (a : Angle) (D : Band) (H : ℝ) (N : ℕ) : Prop where
  ready : Ready T
  C : Chart b κ D H
  low : H * D.hi ≤ κ * Real.log v.resPrime.val
  dvd : v.resPrime.val ^ 2 ∣ N
  good : v.abv (discr K) = 1

namespace Taper

variable {a : Angle} {D : Band} {H : ℝ} {N : ℕ}
variable (S : Taper T a D H N)
variable (τ : Gal(K/ℚ)) {t u : ℝ}

def layer (j : ℕ) (t : ℝ) :=
  T.jet a.mid (0,emb v τ) j (S.C.rect D t)

/-- Request height t in the first jet, u in both. -/
def mixed (t u : ℝ) : BProbe L.series a.mid T.X :=
  S.layer τ 1 t ⊔ S.layer τ 2 u

theorem stable (t u : ℝ) : (S.mixed τ t u).Stable :=
  (T.stable_jet _ _ _ _).sup (T.stable_jet _ _ _ _)

theorem mixed_le (fit : Fits H t u) : S.mixed τ t u ≤ S.layer τ 2 H :=
  sup_le
    ((T.one_le_two _ _ _).trans (T.jet_mono _ _ _
      (S.C.mono le_rfl (fit.1.trans fit.2.1) fit.2.2)))
    (T.jet_mono _ _ _ (S.C.mono le_rfl fit.1 (fit.2.1.trans fit.2.2)))

theorem ceiling (fit : Fits H t u) : (S.mixed τ t u).Ceil t :=
  (T.ceil_jet _ _ _ (S.C.wants (fit.1.trans fit.2.1)).1).sup
    (T.ceil_jet _ _ _ ((S.C.wants fit.1).1.mono fit.2.1))

theorem full_low : (S.C.rect D H).Low (threshold v.resPrime 0) := by
  have hf := S.C.flat le_rfl S.C.height le_rfl
  refine (hf.onBand.low hf.ceil).mono ?_
  rw [Chart.rel, Band.hi_scale, threshold_zero, mul_assoc, inv_mul_le_iff₀ S.C.pos, mul_comm]
  exact S.low

theorem wrap (fit : Fits H t u) :
    T.C.star v.resPrime.val (S.mixed τ t u) ≤ S.layer τ 1 u := by
  rw [T.star_p _ S.full_low ((S.mixed_le τ fit).trans (T.jet_le _ _ _ _))]
  refine (T.C.star_anti (S.stable τ _ _) (P.eta_dvd_xi (0,emb v τ))).trans ?_
  exact T.C.star_merge rfl (T.kill_one _ (s := (0,_)) (Nat.zero_le _) _) (T.cancel ..)

theorem killed (fit : Fits H t u) :
    T.C.star ((v.resPrime.val : P.R)^2) (S.mixed τ t u) = ⊥ := by
  rw [sq, Coeff.star_mul]
  refine T.C.kill_down (S.wrap τ fit) ?_
  have h : S.layer τ 1 u ≤ S.layer τ 2 H :=
    (T.one_le_two _ _ _).trans (le_sup_right.trans (S.mixed_le τ fit))
  rw [T.star_p _ S.full_low (h.trans (T.jet_le _ _ _ _))]
  exact T.C.kill_dvd (T.kill_one _ (s := (0,_)) (Nat.zero_le _) _) (P.eta_dvd_xi (0,emb v τ))

theorem unit (c : 𝓞 K) (hc : v.abv (τ⁻¹ (c:K)) = 1) (t u : ℝ) :
    T.C.star (P.of c) (S.mixed τ t u) = S.mixed τ t u := by
  have he : ‖P.ev (0,emb v τ) (P.of c)‖ = 1 := by
    rw [P.ev_of]
    exact (emb_norm v τ _).trans hc
  rw [mixed, layer, layer, Coeff.star_sup, T.jet_unit _ _ _ he, T.jet_unit _ _ _ he]
  all_goals first | exact Nat.zero_le _ | decide

/-! ## Lowering precision -/

theorem two_dvd (v : FinPlace K) (b : Budget v.resPrime) :
    v.resPrime.val ^ 2 ∣ v.resPrime.val ^ b.n :=
  pow_dvd_pow _ (le_trans (by decide) b.big)

def lowProbe (t u : ℝ) : BProbe L.series a.mid (fun _ => ModO K (v.resPrime.val^2)) :=
  Classical.epsilon fun Q =>
    Q.pull (down (two_dvd v b)) = (S.mixed τ t u).pull T.lit ∧ Q.Ceil t

theorem low_spec (fit : Fits H t u) :
    (S.lowProbe τ t u).pull (down (two_dvd v b)) = (S.mixed τ t u).pull T.lit ∧
      (S.lowProbe τ t u).Ceil t :=
  Classical.epsilon_spec <| Frame.lower (two_dvd v b) (S.ceiling τ fit) (fit.1.trans fit.2.1)
    (by rw [Nat.cast_pow]; exact S.killed τ fit)

variable [NeZero N]

def probe (t u : ℝ) := (S.lowProbe τ t u).pull (down S.dvd)

theorem ceil_probe (fit : Fits H t u) : (S.probe τ t u).Ceil t :=
  (S.low_spec τ fit).2.pull (fit.1.trans fit.2.1) _

theorem stable_probe (fit : Fits H t u) (c : 𝓞 K) :
    (S.probe τ t u).pull (mulBy c) ≤ S.probe τ t u := by
  rw [probe, down_mulBy]
  apply pull_mono
  rw [← pull_le_iff _ (surj_down (two_dvd v b)), ← down_mulBy, (S.low_spec τ fit).1,
    Frame.lit_mulBy]
  exact pull_mono _ (T.C.star_le (S.stable τ _ _) _)

theorem unit_probe (fit : Fits H t u) (c : 𝓞 K) (hc : v.abv (τ⁻¹ (c:K)) = 1) :
    (S.probe τ t u).pull (mulBy c) = S.probe τ t u := by
  rw [probe, down_mulBy, pull_inj _ (surj_down S.dvd),
    ← pull_inj _ (surj_down (two_dvd v b)), ← down_mulBy,
    (S.low_spec τ fit).1, Frame.lit_mulBy, S.unit τ c hc]

theorem supply_probe (fit : Fits H t u) (ht : W.Typed a.all x) (hf : W.At 0 x)
    (hx : W.Supplies a.cut (S.mixed τ t u) (T.push W x)) :
    W.Supplies a.cut (S.probe τ t u) (fun i w => modO N (x i w)) := by
  have hi : W.Supplies a.cut ((S.lowProbe τ t u).pull (down (two_dvd v b)))
      (fun i w => modO _ (x i w)) := by
    rw [(S.low_spec τ fit).1]
    exact Frame.supply_lit ht hf hx
  have lo := hi.image
  refine World.supplies_pull.mpr ?_
  rw [World.supplies_bot]
  simp only [down_modO] at lo ⊢
  exact ⟨World.has_tap.mpr ⟨ht.map _, hf.map _⟩, lo⟩

/-! ## Gate supply -/

-- q852 port: OpenAI's ProbeCalculus.Definitions hides these bodies from importers (module system); this proof relies on that
seal OAI.NumberTheory.Beal.ProbeCalculus.Probe OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice OAI.NumberTheory.Beal.ProbeCalculus.Probe.len OAI.NumberTheory.Beal.ProbeCalculus.Probe.pi OAI.NumberTheory.Beal.ProbeCalculus.Probe.prod OAI.NumberTheory.Beal.ProbeCalculus.Probe.pull OAI.NumberTheory.Beal.ProbeCalculus.Probe.read OAI.NumberTheory.Beal.ProbeCalculus.Probe.res OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq OAI.NumberTheory.Beal.ProbeCalculus.Probe.tapSeq OAI.NumberTheory.Beal.ProbeCalculus.Probe.transfer OAI.NumberTheory.Beal.ProbeCalculus.Read OAI.NumberTheory.Beal.ProbeCalculus.Read.comap OAI.NumberTheory.Beal.ProbeCalculus.Read.cost OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup OAI.NumberTheory.Beal.ProbeCalculus.Read.Interp OAI.NumberTheory.Beal.ProbeCalculus.Read.raise OAI.NumberTheory.Beal.ProbeCalculus.Read.tapSeq OAI.NumberTheory.Beal.ProbeCalculus.Read.UB OAI.NumberTheory.Beal.ProbeCalculus.Samples OAI.NumberTheory.Beal.ProbeCalculus.World OAI.NumberTheory.Beal.ProbeCalculus.World.Assigns OAI.NumberTheory.Beal.ProbeCalculus.World.AtSeq OAI.NumberTheory.Beal.ProbeCalculus.World.Has OAI.NumberTheory.Beal.ProbeCalculus.World.Sees OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq OAI.NumberTheory.Beal.ProbeCalculus.World.Typed in
theorem supply [Profiles] {l r : ℝ} (c : 𝓞 K)
    (hx : L.RealizesProfile W (.full a.left) ((a.leaf D).up 0 l) (τ⁻¹ • x))
    (hy : L.RealizesProfile W (.full a.right) ((a.leaf D).up 0 r) (τ⁻¹ • y))
    (fit : Fits H t u) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (gate : (t ≤ (1-a.η)/2 * (l+r) ∧ u ≤ (1-a.η)/2 * min l r) ∨
      ((v.resPrime.val : 𝓞 K) ∣ c ∧ u ≤ (1-a.η)/2 * (l+r))) :
    W.Supplies a.cut (S.probe τ t u) (fun i w => modO N ((c • (x*y)) i w)) := by
  refine S.supply_probe τ fit ?_ ?_ ?_
  · exact (((Ready.typed hx).mono a.left_le).mul
      ((Ready.typed hy).mono a.right_le)).map (fun _ z => c*z)
  · exact ((Ready.floor hx).mul (Ready.floor hy)).map (fun _ z => c*z)
  have hw (s : ℝ) (hs : 0 ≤ s) :
      (S.C.rect D s).Wants (freq v κ 0) D s := by rw [freq_zero]; exact S.C.wants hs
  rcases gate with gate | gate
  · refine Frame.supply_smul (S.stable τ t u) ?_ c
    exact World.supplies_sup.mpr
      ⟨S.ready.mul_one (Nat.zero_le _) hx hy hl hr (hw t (fit.1.trans fit.2.1)) gate.1,
       S.ready.mul_two (Nat.zero_le _) hx hy hl hr (hw u fit.1) gate.2⟩
  · refine Frame.supply_star ((S.ready.mul_one (Nat.zero_le _) hx hy hl hr
      (hw u fit.1) gate.2).mono ?_)
    exact (T.C.star_anti (S.stable τ t u) (by
      simpa using map_dvd P.of gate.1)).trans (S.wrap τ fit)

/-! ## Joint capacities -/

variable {s : Finset Gal(K/ℚ)} {d : ℝ}

omit [NeZero N] in
theorem cap_cool (fit : Fits H t u) (hd : 0 ≤ d) :
    ((S.mixed τ t u).cool d).cap = D.len * (max (t-d) 0 + max (u-d) 0) := by
  rw [mixed, cool_sup, layer, layer, T.jet_cool _ _ _ _ hd, T.jet_cool _ _ _ _ hd,
    T.cap_mixed _ (s := (0,_)) (Nat.zero_le _),
    S.C.area_cool le_rfl (fit.1.trans fit.2.1) fit.2.2 hd,
    S.C.area_cool le_rfl fit.1 (fit.2.1.trans fit.2.2) hd, mul_add]
  exact Strip.cool_mono (S.C.mono le_rfl fit.1 fit.2.1) hd

theorem cap_joint (t u : Gal(K/ℚ) → ℝ) (fit : ∀ τ ∈ s, Fits H (t τ) (u τ))
    (hd : 0 ≤ d) :
    ((s.sup (fun τ => S.probe τ (t τ) (u τ))).cool d).cap =
      D.len * ∑ τ ∈ s, (max (t τ - d) 0 + max (u τ - d) 0) := by
  have he : (s.sup fun τ => S.lowProbe τ (t τ) (u τ)).pull (down (two_dvd v b)) =
      (s.sup fun τ => S.mixed τ (t τ) (u τ)).pull T.lit := by
    rw [pull_finset_sup, pull_finset_sup]
    exact Finset.sup_congr rfl fun τ h => (S.low_spec τ (fit τ h)).1
  unfold probe
  rw [← pull_finset_sup, cool_pull, cap_pull _ _ (surj_down S.dvd),
    ← cap_pull _ _ (surj_down (two_dvd v b)),
    ← cool_pull, he, cool_pull, cool_finset_sup, T.cap_lit S.C.full,
    T.additive_slots ((discr_norm v).trans S.good) (Nat.zero_le _) (by decide : 1 ≤ 2)
      le_rfl (emb v) (fun _ => S.C.rect D H),
    Finset.mul_sum]
  · exact Finset.sum_congr rfl fun τ h => S.cap_cool τ (fit τ h) hd
  · exact fun τ h => (cool_le _ _).trans (S.mixed_le τ (fit τ h))
  · exact fun _ _ _ _ h eq => False.elim (h (emb_inj v eq))
  · exact Finset.sup_le fun τ h => (cool_le _ _).trans
      ((S.mixed_le τ (fit τ h)).trans (T.jet_le _ _ _ _))

def pack [Profiles] (S : Taper T a D H N) : L.TaperPack a D H N where
  jet τ t u := (S.probe τ t u).raw
  floor _ _ _ _ _ _ := floor _
  ceil τ _ _ hu h ht := S.ceil_probe τ ⟨hu, h, ht⟩
  stable τ _ _ c hu h ht := by
    obtain ⟨c, rfl⟩ := modO_surjective c
    exact S.stable_probe τ ⟨hu, h, ht⟩ c
  unit τ _ _ c hc hu h ht := congrArg raw (S.unit_probe τ ⟨hu, h, ht⟩ c hc)
  supply τ _ _ _ _ c _ _ hx hy hu h ht hl hr gate :=
    S.supply τ c hx hy ⟨hu, h, ht⟩ hl hr gate
  joint hne t u _ fit hd := by
    rw [← raw_finset_sup hne, defect_up _ hd, S.cap_joint t u fit hd, scale_apply,
      Angle.mass_mid, mul_assoc]

end Taper

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_Sieve
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair

/-! ### Combinators and bit operations -/

/-! ### Initial masks -/

/-! ### Exact test -/

def finish (i j Z : Nat) (read : Nat → Int) : Nat → Bool :=
  allBits (fun t => reject i j Z (read t)) 20 0

/-! ### Direct sieve -/

/-- Search one row on the interval `y = t - bias`, `0 ≤ t < count`. -/
def direct (i j k : Nat) (mods : List Nat) (bias count z : Nat) : Bool :=
  let Z := z^k
  let m := sift (fun q => basic i j (max 1 q) 1 bias count Z) mods (initial bias count z)
  finish i j Z (fun t => (t : Int) - bias) m

end OAI.NumberTheory.Beal.Pair
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveBoxes
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search the boxes

At fixed z, take 201×201 bits for the full (x,y) square; test vanishing
of q(x,y,z) modulo p by a p×p tile. At survivors try extracting a
Solution. See BoxGoal for what this means.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair

namespace Boxes

/-! ### Modular sieve -/

/-! ### Exact test -/

/-! ### Run -/

def checkPlane (b : Box) (z : ℤ) : Bool :=
  allBits
    (fun i => reject b ⟨coord (i%width), coord (i/width), z⟩)
    16 0 (sieve b.A z)

def check (b : Box) : Bool :=
  loop width fun i => checkPlane b (coord i)

def Run : Prop := tasks check boxes

end Boxes
end OAI.NumberTheory.Beal.Klein.Sieve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveSyzygy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sieve the syzygy

Our small-invariant box contains about 850 million choices of (q,h,t).
At fixed (q,h), we take a row of 262144 bits for the full t range.

* Apply the local masks mod 4,5,9.
* Test whether the syzygy RHS is a square modulo each sieve modulus p.
* Compute integer square roots for any survivors; look up the results
  in the candidate/exception tables.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair

namespace Syzygy

/-! ### Local masks -/

/-! ### Square sieve -/

/-! ### Candidate lookup

Rightmost leaf of each left subtree serves as a pivot. No correctness of
the key order or uniqueness is needed; test for equality at the leaf.
-/

/-! ### Run -/

def checkRow (q h : ℤ) : Bool :=
  allBits (fun i => exactTest q h (tval i)) 18 0 (sieve q h)

def checkQ (k : ℕ) : Bool :=
  loop 249 fun i => checkRow ((k : ℤ) - 6) ((i : ℤ) - 124)

def Run : Prop := tasks checkQ (List.range 13)

end Syzygy
end OAI.NumberTheory.Beal.Klein.Sieve
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Gauge_NF
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges over number fields

* `Place K` as a Gauge system.
* Interface (`MinkowskiLaws`) for adelic minima and counts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

universe u v

variable {K : Type u} [Field K] [NumberField K]

variable {V : Type v}

/-- Points in the adelic ball, with log dilation `t` at infinity. -/
def ball (g : Place K → V → ℝ) (t : ℝ) : Set V :=
  {x | ∀ w, g w x ≤ exp (arch w t)}

/-- `Rounds g E` budgets the possible loss from rounding finite norms **up**
to the value group. Examples: `E=0` for lattice norms. -/
structure Rounds (g : Place K → V → ℝ) (E : Place K → ℝ) : Prop where
  light : Light E
  nonneg (w) : 0 ≤ E w
  up (w : Place K) (hw : ¬ w.IsInf) (x : V) :
    ∃ a : K, g w x ≤ w.abv a ∧ w.abv a ≤ exp (E w) * g w x

variable [AddCommGroup V] [Module K V]

/-- Projective-height successive minimum (starting at index zero). -/
abbrev minHeight (g : Place K → V → ℝ) : ℕ → ℝ := minimum K Set.univ (height g)

variable (K)

variable {K}

/-- Error per dimension. -/
def loss (n : ℕ) (E : Place K → ℝ) : ℝ :=
  fieldLoss K + mean E + 4 * log ((n : ℝ) + 1)

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Infinity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.extension_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Infinite-place completions, orienting by a square root of -1

* Bridge `Place.inf` completions to Mathlib's `InfinitePlace` completions.
* Real normed-algebra structure, equivalences with ℝ or ℂ as appropriate.
* When `K` contains a square root of -1 (specified using `RootI`),
  `RootI.embedding` and `RootI.equiv` are oriented embeddings to ℂ.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace RootI
open NumberField.InfinitePlace

variable (i : RootI K) (v : InfinitePlace K)
include i

lemma exists_equiv : ∃ e : (Place.inf v).Completion ≃ₐ[ℝ] ℂ, Isometry e ∧
    e (algebraMap K _ i.val) = Complex.I := by
  let e := Place.Infinity.equivComplex (i.isComplex v)
  let z := algebraMap K (Place.inf v).Completion i.val
  have he : Isometry e := Place.Infinity.isometry_equivComplex _
  have h : e z ^ 2 = Complex.I ^ 2 := by rw [← map_pow]; simp [z, ← map_pow, i.sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨e, he, h⟩
  · refine ⟨e.trans Complex.conjAe, Complex.conjLIE.isometry.comp he, ?_⟩
    change (starRingEnd ℂ) (e z) = _
    simp [h]

def algEquiv : (Place.inf v).Completion ≃ₐ[ℝ] ℂ :=
  (i.exists_equiv v).choose

def equiv : (Place.inf v).Completion ≃+* ℂ :=
  (i.algEquiv v).toRingEquiv

def embedding : K →+* ℂ :=
  (i.equiv v).toRingHom.comp (algebraMap K _)

@[simp] lemma embedding_val : i.embedding v i.val = Complex.I :=
  (i.exists_equiv v).choose_spec.2

@[simp] lemma equiv_algebraMap (x : K) :
    i.equiv v (algebraMap K _ x) = i.embedding v x := rfl

@[simp] lemma equiv_algebraMap_real (x : ℝ) :
    i.equiv v (algebraMap ℝ _ x) = x :=
  (i.algEquiv v).commutes x

end RootI

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

/-- Fractional ideal of a box. The input should have finite support. -/
def idealOfBox (R : FinPlace K → ℝ) : FracIdeal K :=
  ∏ᶠ w : FinPlace K, (w.asIdeal : FracIdeal K) ^ (- w.floorLog (R w))

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Gauge_Minkowski
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Minkowski bounds over a number field

We work directly over the field (the target centers in the field itself).
A log-radius will be assumed exact at finite places, not falling strictly
between two values. The homogeneous problem is Minkowski's theorem on a
convex body in a fractional ideal. Multiplying one such small element by
a bounded basis gives the inhomogeneous and counting versions.

For an adelic gauge, we deduce the following (the assembly node `MinkowskiLaws`):
* A representative of each line with good control at every place, and discreteness
  of costs.
* Asymptotic lower bound for counts in terms of the cost: induct by quotienting
  by a line. This uses inhomogeneous scalar counting in fibers. It avoids any
  calculation of a high-rank adelic volume.
* Upper bound by successive minima by parity splitting (as in real GoN).
* Lower bound by successive minima by combining independent vectors.
* Sum of minima estimate by comparing the asymptotic counts.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

open Filter NumberField

variable {K : Type*} [Field K] [NumberField K]

open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal

/-! ## Finiteness -/

variable {V : Type*}
variable {g : Place K → V → ℝ} {E : Place K → ℝ}

variable [AddCommGroup V] [Module K V]

/-! ## Many scalar multiples -/

/-- Basic cost in the counting argument (leaving slack). -/
def baseLoss (E : Place K → ℝ) : ℝ := fieldLoss K + mean E - 40

/-! ## Counting in fibers -/

/-! ## Asymptotic lower count -/

def logCount (g : Place K → V → ℝ) (t : ℝ) : ℝ :=
  log (ball g t).ncard / finrank ℚ K

variable [FiniteDimensional K V]

/-! ## Parity upper bound -/

def profile (g : Place K → V → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (finrank K V), max 0 (t - minHeight g i)

/-! ## Counting for all radii -/

/-! ## Sum of minima -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_LocalBoxes
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral

section mean

/-- A function supported at finite places in `S`. -/
def finitePart (S : Finset (FinPlace K)) (f : FinPlace K → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin v => if v ∈ S then f v else 0

/-- A function supported over `P`. -/
def primePart (P : Finset Nat.Primes) (f : Nat.Primes → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin v => if v.resPrime ∈ P then f v.resPrime else 0

end mean

variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ))

/-- Local permitted row at a denominator place. -/
def Loose (v : FinPlace K) (x : Row K) : Prop :=
  ∃ (a : K) (b : Row K), v.abv a ≤ exp (2 * log v.resPrime.val) ∧
    (∀ i, v.abv (b i) ≤ 1) ∧ ∀ i, x i = a * s.L (s.slot (φ v)) i + b i

variable (S : Finset (FinPlace K)) (D : Band)

/-- The local requirements on an auxiliary row at a finite place. -/
structure Local (v : FinPlace K) (x : Row K) : Prop where
  flag : v ∈ S → (flagBox (s.flag v) D).Contains v x
  integral : v ∉ S → v.resPrime ∉ denominators s.band D → ∀ i, v.abv (x i) ≤ 1
  loose : v ∉ S → Loose s φ v x

/-- The requirements, with discount `d` at infinity. -/
structure Admits (d : ℝ) (D : Band) (x : Row K) : Prop where
  ne : x ≠ 0
  small : ∀ (v : InfinitePlace K) i, v (x i) ≤ exp (-D.hi * d)
  fin : ∀ v, Local s φ S D v x

def denRate : Place K → ℝ :=
  primePart (denominators s.band D) (fun p => 2 * log p.val)

def flagTotal : ℝ := ∑ v ∈ S, v.place.weight * ((s.flag v).w / 2)

def flagPart : Place K → ℝ := finitePart S (fun v => (s.flag v).w / 2)

open scoped Topology

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Coercive
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral
open scoped Topology

def rowHeight (x : Row K) : ℝ := height (Gauge.sup (P := Place K)) x

variable {s : Input K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
  {d : ℝ} {D : Band} {x : Row K}

variable (s φ S)

/-- A good band: there is a basis of admissible rows. -/
def HasBasis (d : ℝ) (D : Band) : Prop :=
  ∃ b : Module.Basis (Fin 2) K (Row K), ∀ i, Admits s φ S d D (b i)

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Auxiliary
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Spectral
open scoped Topology

variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ)) (S : Finset (FinPlace K))

/-- Auxiliary bands and rows for discount `d`, covering a period. -/
structure Aux (d : ℝ) (p : Nat.Primes) (m : ℕ) where
  D : Fin m → Band
  cover : Covers p D
  χ : Fin m → Module.Basis (Fin 2) K (Row K)
  admits : ∀ i j, Admits s φ S d (D i) (χ i j)

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Syntax
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice

namespace Signals

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J : Type} (Y : Signals K A J) (s : Spectral.Input K)

def Large : Prop :=
  (∀ j, s.band.width ≤ Y.t j) ∧ (∀ j v, (s.flag v).w / 2 ≤ Y.t j)

variable [Fintype J]

/-- The exact taps, lowered by a common offset `d`. -/
def taps (d : ℝ) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.arg j i) (Y.t j - d)

end Signals
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Star
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Cone WindowPrice Spectral

namespace Signals

variable {X : Type} {A : Env X} {J : Type} (Y : Signals K A J)

/-- Reading on an auxiliary row; `τ` controls the drop at infinity. -/
def rowWin (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ) :
    Win K A where
  cut := Y.cut
  x a := ∑ i, (clearRow χ).num i * (σ • Y.y j a i)
  typed := (Y.typed j).post (fun v => ∑ i, (clearRow χ).num i * (σ • v i))
  d := (clearRow χ).d
  ne := (clearRow χ).ne
  tau := τ
  nonneg := hτ

variable {s : Input K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
  {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s φ S d p m) (hd : 0 ≤ d) {κ : ℝ}

def auxWin (hd : 0 ≤ d) (i : Fin m) (k : Fin 2) (j : J) (σ : Gal(K/ℚ)) : Win K A :=
  Y.rowWin j σ (a.χ i k) ((a.D i).hi * d) (mul_nonneg (a.D i).hi_pos.le hd)

variable [Fintype J]

/-- The readings on auxiliary rows. -/
def star (hd : 0 ≤ d) (hκ : 0 < κ) : Test K A :=
  ∑ i, ∑ k, ∑ j, ∑ σ,
    Test.win (Y.auxWin a hd i k j σ) ((a.D i).scale κ hκ) (Y.t j)

open scoped Topology

end Signals
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_RowRealization
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut}

/-- The row `χ` applied to `y` realizes the specified profile after clearing denominators. -/
@[expose] def RealizesRow (W : World L.series) (c : Cut) (D : Band) (t : ℝ) (χ : Row K)
    (y : Fin 2 → W.Val (fun _ => 𝓞 K)) : Prop :=
  L.RealizesProfile W c (D.lid 0 t (κ * -log (v.abv (clearRow χ).d)))
    (fun j ω => ∑ i, (clearRow χ).num i * y i j ω)

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_TestPrice
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price oracles

The price of a test is a single number. Note: although tests add, their price
is emphatically *not* additive. One pays a marginal cost.

`TestPrice.Transfer` packages transfer of affine inequalities: if they hold for
certain oracles (typically obtained by evaluating in individual laboratories),
they hold for this oracle too. It lets us hide averaging.
-/

section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone

namespace TestPrice
variable {K : Type} [Field K] {b b' : TestPrice K}

/-- Affine expressions in prices. -/
inductive Aff : (TestPrice K → ℝ) → Prop where
  | const (c : ℝ) : Aff (fun _ => c)
  | cost {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
      Aff (fun b => b.cost t)
  | add {f g} : Aff f → Aff g → Aff (fun b => f b + g b)
  | const_mul (c : ℝ) {f} : Aff f → Aff (fun b => c * f b)

/-- The oracle can be simulated (for affine inequalities) by the specified
family of oracles. -/
structure Transfer (b : TestPrice K) {ι : Sort*} (c : ι → TestPrice K) : Prop where
  le {f g} : Aff f → Aff g → (∀ i, f (c i) ≤ g (c i)) → f b ≤ g b

variable {f g : TestPrice K → ℝ}

variable {ι : Sort*} {c : ι → TestPrice K}

theorem Transfer.eq (h : Transfer b c) (hf : Aff f) (hg : Aff g)
    (he : ∀ i, f (c i) = g (c i)) : f b = g b :=
  le_antisymm (h.le hf hg fun i => (he i).le) (h.le hg hf fun i => (he i).ge)

theorem transfer_of_eq (i : ι) (e : b = c i) : Transfer b c :=
  ⟨fun _ _ h => e.symm ▸ h i⟩

theorem Transfer.trans {ι' : Sort*} {d : ι' → TestPrice K} (h : Transfer b c)
    (h' : ∀ i, Transfer (c i) d) : Transfer b d :=
  ⟨fun hf hg e => h.le hf hg fun i => (h' i).le hf hg e⟩

/-- Agreement on all windowless tests. -/
def SameTaps (b b' : TestPrice K) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}, t.Taps →
    b.cost t = b'.cost t

end TestPrice
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Read
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice
variable {X : Type} {A : Env X}

variable [Finite X] [Nonempty X]

namespace Test

theorem read_tap (t : Tap K A) (h : ℝ) : (tap t h).read L = t.read L h := by simp

theorem read_win (w : Win K A) (D : Band) (h : ℝ) :
    (win w D h).read L = w.read L D h (w.slope v κ) := by simp

end Test
end WindowPrice

/-- Charge for a test according to the cost of the corresponding reading.
We apply `st` here; we'll show later that these costs are standard. -/
def ScaledModel.testPrice : WindowPrice.TestPrice K where
  cost t := Asymptotic.st (t.read L).cost

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A tactic for transferring price inequalities
-/

namespace OAI.NumberTheory.Beal.WindowPrice.TestPrice

variable {K : Type} [Field K] {b : TestPrice K}
variable {ι : Sort*} {c : ι → TestPrice K}

/-- Helper with a uniform explicit initial telescope. -/
theorem transferLE (ht : Transfer b c) (f g : TestPrice K → ℝ)
    (hf : Aff f) (hg : Aff g) :
    (∀ i, f (c i) ≤ g (c i)) → f b ≤ g b := ht.le hf hg

theorem transferEq (ht : Transfer b c) (f g : TestPrice K → ℝ)
    (hf : Aff f) (hg : Aff g) :
    (∀ i, f (c i) = g (c i)) → f b = g b := ht.eq hf hg

open Lean Meta Elab _root_.Lean.Meta.Tactic _root_.Lean.Elab.Tactic
end OAI.NumberTheory.Beal.WindowPrice.TestPrice
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_System
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith

/-- Affine simulation by labs at a given place and temperature. -/
abbrev TestPrice.At {K : Type} [Field K] [NumberField K] (b : TestPrice K)
    (v : FinPlace K) (κ : ℝ) : Prop :=
  b.Transfer (fun L : ScaledModel v κ => L.testPrice)

/-- Our pricing system. -/
structure System (K : Type) [Field K] [NumberField K] where
  /-- Cold prices -/
  C : TestPrice K
  /-- Warm prices by place and temperature (meaningful for `κ > 0`) -/
  W (v : FinPlace K) (κ : ℝ) : TestPrice K
  /-- Base place -/
  v₀ : FinPlace K
  /-- Cold simulation. Even by labs agreeing *exactly* on tap-only tests. -/
  C_transfer' : C.Transfer
    (fun L : {L : ScaledModel v₀ 0 // L.testPrice.SameTaps C} => L.val.testPrice)
  /-- Warm simulation -/
  W_transfer (v : FinPlace K) {κ} (h : 0 < κ) : (W v κ).At v κ
  /-- Positive homogeneity -/
  C_scale {X : Type} [Finite X] [Nonempty X] {A : Env X} {g : ℝ}
      (hg : 0 < g) (t : Test K A) :
    C.cost (t.scale g) = g * C.cost t
  /-- Domination -/
  dom {X : Type} [Finite X] [Nonempty X] {A : Env X} (v : FinPlace K)
      {κ} (h : 0 < κ) {t : Test K A} (ht : t.Pure) :
    (W v κ).cost t ≤ C.cost t
  /-- Product formula -/
  pf {X : Type} [Finite X] [Nonempty X] {A : Env X} {κ} (h : 0 < κ)
      {s : Finset (FinPlace K)} {t : Test K A} (ht : t.Covered s) :
    ∑ v ∈ s, v.place.weight * (C.cost t - (W v κ).cost t) ≤
      C.cost (t.discount κ) - C.cost t + κ * t.fee

variable {K : Type} [Field K] [NumberField K] {κ : ℝ}

theorem _root_.OAI.NumberTheory.Beal.ScaledModel.testPrice_at {v : FinPlace K} (L : ScaledModel v κ) : L.testPrice.At v κ :=
  TestPrice.transfer_of_eq L rfl

end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Rule
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice ProbeCalculus Filter

variable {K : Type} [Field K] [NumberField K]

def Supply (s : Spectral.Input K) {X J : Type} [Finite X] [Nonempty X] [Fintype J]
    {A : Env X} (Y : Signals K A J) (T : Test K A) {κ : ℝ} (hk : 0 < κ)
    (δ : ℝ) (v : FinPlace K) : Prop :=
  ∀ (a : ℝ), 0 < a → a ≤ 1 →
  ∀ (L : ScaledModel v κ) (W : World L.series) (x : W.Val (fun _ => X)),
    W.Sees (((T + Y.taps 0).scale a).read L) x →
    ∀ j τ, L.Feeds W Y.cut ⟨τ, s.band.scale κ hk⟩ (a * (Y.t j + δ))
      (fun i w => ∑ k, s.L (s.slot τ) k * Y.y j (x i w) k)

/-- The product-formula inequality in which the exact taps on `Y` can
be replaced locally by `flagTaps`, and at cold by discounted exact taps.
Such a substitution is available given matching jet readings. -/
def Rule (P : System K) (s : Spectral.Input K) : Prop :=
  ∀ {X J : Type} [Finite X] [Nonempty X] [Fintype J] {A : Env X}
    (Y : Signals K A J) (T : Test K A),
  Y.Large s → T.Pure →
  ∀ {κ : ℝ} (hk : 0 < κ) {δ : ℝ}, 0 < δ → (∀ᶠ v in cofinite, Supply s Y T hk δ v) →
  ∀ (S H : Finset (FinPlace K)), (∀ v, (s.flag v).w ≠ 0 → v ∈ S) → Disjoint S H →
    ∑ v ∈ S, v.place.weight *
      (P.C.cost (T + Y.taps 0) - (P.W v κ).cost (T + Y.flagTaps (s.flag v))) +
    ∑ v ∈ H, v.place.weight *
      (P.C.cost (T + Y.taps 0) - (P.W v κ).cost (T + Y.taps 0)) ≤
    P.C.cost (T + Y.taps s.band.width) - P.C.cost (T + Y.taps 0) + κ * T.fee

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Tuples
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

section Prod

variable {X Y : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {z : W.Val (fun i => X i × Y i)}

@[expose] def Read.prod (R : Read L A) (S : Read L B) :
    Read L (fun i => (A i).prod (B i)) :=
  R.left B ⊔ S.right A

end Prod
section Pi

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
variable [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
variable {A : ∀ j i, Env (X j i)}

@[expose] def Read.pi (R : ∀ j, Read L (A j)) :
    Read L (fun i => Env.pi (fun j => A j i)) :=
  Finset.univ.sup (fun j => (R j).comap (fun _ x => x j))

end Pi

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Local
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice.Win
open Filter

variable [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable (w : Win K A) {D E : Band} {h s h' s' : ℝ}

theorem read_mono_band (le : D ≤ E) (ht : ∀ r ∈ D, h + s/r ≤ h' + s'/r) :
    w.read L D h s ≤ w.read L E h' s' := by
  refine Probe.read_mono w.glob_typed <| L.view_mono (D.window_lid ..).toRadial
    (E.window_lid ..).toRadial fun r hr => ?_
  by_cases hd : r ∈ D
  · rw [D.lid_of_mem _ _ _ hd, E.lid_of_mem _ _ _ (le hd)]
    exact max_le_max_left _ (ht _ hd)
  · rw [D.lid_of_notMem _ _ _ hd]
    exact (E.window_lid ..).le hr

theorem read_mono_top (ht : ∀ r ∈ D, h + s/r ≤ h' + s'/r) :
    w.read L D h s ≤ w.read L D h' s' :=
  w.read_mono_band L le_rfl ht

theorem read_mono (hh : h ≤ h') (hs : s ≤ s') :
    w.read L D h s ≤ w.read L D h' s' :=
  w.read_mono_top L fun _ hr =>
    add_le_add hh (div_le_div_of_nonneg_right hs (D.mem_pos hr).le)

open MeasureTheory

/-- Capacity bound. Excess height is bounded by `a + b/r` over this band. -/
theorem read_ub_excess {a b : ℝ} (h₀ : ∀ r ∈ D, 0 ≤ a + b/r)
    (ht : ∀ r ∈ D, h + s/r ≤ (h' + s'/r) + (a + b/r)) :
    (w.read L D h s).UB (w.read L D h' s')
      (Asymptotic.const L.U (w.cut.J.mass * (D.len * a + b * D.width))) := by
  refine (Probe.read_ub w.glob_typed _ _).weaken ?_
  let f := D.lid 0 h s
  let g := D.lid 0 h' s'
  have hf : Window 0 f := D.window_lid ..
  have hg : Window 0 g := D.window_lid ..
  have hi : Integrable (fun r => max (f r - g r) 0) logHaar := by
    have hf' : Integrable f logHaar := by simpa using hf.logIntegrable
    have hg' : Integrable g logHaar := by simpa using hg.logIntegrable
    exact (hf'.sub hg').sup (integrable_zero ..)
  rw [L.view_defect hf.toRadial hg.toRadial hi, Shape.card_id, Nat.cast_one, one_mul,
    Asymptotic.const_le]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [show D.len * a + b * D.width = ∫ r, D.lid 0 a b r - 0 ∂logHaar by
    rw [D.integral_lid _ _ _ h₀, sub_zero]]
  refine integral_mono hi (D.window_lid ..).logIntegrable fun r => ?_
  by_cases hr : r ∈ D
  · simp only [f, g, sub_zero, D.lid_of_mem _ _ _ hr]
    rw [max_eq_right (h₀ _ hr)]
    exact max_le (sub_le_iff_le_add'.mpr (max_le
        (add_nonneg (le_max_left ..) (h₀ _ hr))
        ((ht _ hr).trans (add_le_add_left (le_max_right ..) _))))
      (h₀ _ hr)
  · simp [f, g, D.lid_of_notMem _ _ _ hr]

theorem read_ub_bot (hh : 0 ≤ h) (hs : 0 ≤ s) :
    (w.read L D h s).UB ⊥
      (Asymptotic.const L.U (w.cut.J.mass * (D.len * h + s * D.width))) := by
  rw [← w.read_zero L (D := D)]
  exact w.read_ub_excess L (fun _ hr => add_nonneg hh (div_nonneg hs (D.mem_pos hr).le))
    (by simp)

end WindowPrice.Win

namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem Tap.read_le_tap (t : Tap K A) (h : ℝ) :
    t.read L h ≤ Read.tap (up h) (fun _ => t.x) :=
  Read.tapMod_le_tap t.typed

end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Standard
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- A uniform bound over all labs at a given place and temperature. -/
theorem Test.exists_ub (t : Test K A) (v : FinPlace K) (κ : ℝ) :
    ∃ c, ∀ (L : ScaledModel v κ) [L.WindowLaws], (t.read L).UB ⊥ (Asymptotic.const L.U c) := by
  induction t using Test.induct2 with
  | zero =>
    refine ⟨0, fun L _ => ?_⟩
    rw [map_zero, read_zero]
    exact Read.ub_refl _
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c+d, fun L _ => by simpa using (hc L).sup (hd L)⟩
  | tap x h =>
    refine ⟨x.cut.I.width (fun _ => max h 0) * Real.log (Set.range x.x).ncard,
      fun L _ => ?_⟩
    rw [read_tap]
    refine Read.UB.mono ?_ (x.read_le_tap L h) le_rfl
    simpa [Asymptotic.mk_const] using Read.tap_ub (A := fun _ => A) (L := L.series) (up h) 0
      (.of_forall fun _ => x.typed)
  | win w D h =>
    refine ⟨w.cut.J.mass * (D.len * max h 0 + max (w.slope v κ) 0 * D.width), fun L _ => ?_⟩
    rw [read_win]
    exact (w.read_ub_bot L (le_max_right h _) (le_max_right (w.slope v κ) _)).mono
      (w.read_mono L (le_max_left ..) (le_max_left ..)) le_rfl

end WindowPrice

namespace ScaledModel
open WindowPrice

variable [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- Test prices really are the cost of the reading. -/
theorem const_testPrice (t : Test K A) :
    Asymptotic.const L.U (L.testPrice.cost t) = (t.read L).cost := by
  obtain ⟨c, hc⟩ := t.exists_ub v κ
  exact Asymptotic.const_st_of_nonneg (b := c) (t.read L).cost_nonneg
    (by simpa using (hc L).cost)

theorem testPrice_le {t t' : Test K A} (h : t.read L ≤ t'.read L) :
    L.testPrice.cost t ≤ L.testPrice.cost t' := by
  rw [← Asymptotic.const_le (u := L.U), const_testPrice, const_testPrice]
  exact Read.cost_mono h

theorem testPrice_le_of_ub {t t' : Test K A} {c : ℝ}
    (h : (t.read L).UB (t'.read L) (Asymptotic.const L.U c)) :
    L.testPrice.cost t ≤ L.testPrice.cost t' + c := by
  rw [← Asymptotic.const_le (u := L.U), map_add, const_testPrice, const_testPrice]
  exact h.cost

end ScaledModel
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_CostReduction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tactic `reduce_test_cost`

Convert a goal about prices in a zoom lab to one about reading costs.
-/

namespace OAI.NumberTheory.Beal.WindowPrice.Unbill

-- Helpers: a certificate for a subexpression is just an equality.
section

variable {ι : Type} {u : Ultrafilter ι}
variable {x y : ℝ} {a b : Asymptotic u}

theorem eq (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    a = b → x = y := by rw [← h, ← k, Asymptotic.const_inj]; exact id

theorem zero (u : Ultrafilter ι) : Asymptotic.const u 0 = 0 := map_zero _

end

end OAI.NumberTheory.Beal.WindowPrice.Unbill
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Price
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

namespace TestPrice.At

variable {b : TestPrice K} (hb : b.At v κ)
include hb

variable [pr : Profiles]
include pr

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem cost_le {t t' : Test K A}
    (h : ∀ L : ScaledModel v κ, t.read L ≤ t'.read L) :
    b.cost t ≤ b.cost t' := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferLE K ec_h0 b (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) hb (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t') (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t') fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice_le K ec_h0 ec_h1 v κ L (@OAI.NumberTheory.Beal.Profiles.laws pr K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t t' (h L)))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem cost_le_of_ub {t t' : Test K A} {c : ℝ}
    (h : ∀ L : ScaledModel v κ, (t.read L).UB (t'.read L) (Asymptotic.const L.U c)) :
    b.cost t ≤ b.cost t' + c := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferLE K ec_h0 b (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) hb (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t') c) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.add K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t') (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ c) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t') (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t')) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ c) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const K ec_h0 c))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice_le_of_ub K ec_h0 ec_h1 v κ L (@OAI.NumberTheory.Beal.Profiles.laws pr K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t t' c (h L)))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem cost_zero : b.cost (0 : Test K A) = 0 := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferEq K ec_h0 b (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) hb (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A (@OfNat.ofNat (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instZero (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A (@OfNat.ofNat (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instZero (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const K ec_h0 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.WindowPrice.Unbill.eq (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A (@OfNat.ofNat (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instZero (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 (@OfNat.ofNat (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instZero (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))))) (@OAI.NumberTheory.Beal.ScaledModel.const_testPrice K ec_h0 ec_h1 v κ L (@OAI.NumberTheory.Beal.Profiles.laws pr K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A (@OfNat.ofNat (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@Multiset.instZero (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.zero (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@of_eq_true (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 (@OfNat.ofNat (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instZero (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))))) (@Eq.trans Prop (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 (@OfNat.ofNat (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instZero (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))))) (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))
    (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))))) True (@congrFun' (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Prop (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2)
    (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 (@OfNat.ofNat (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instZero (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionCommMonoid.toSubtractionMonoid
    (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))))) (@congrArg (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) → Prop) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 (@OfNat.ofNat (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instZero (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))))) (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))) (@Eq.trans (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 (@OfNat.ofNat (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instZero (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3)))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))
    (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))))) (@congrArg (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.Asymptotic
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 (@OfNat.ofNat (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instZero (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3)
    (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun
    (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A)
    (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read_zero K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionMonoid.toSubNegZeroMonoid
    (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))))) (@eq_self (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))))))))))

theorem cost_nonneg (t : Test K A) : 0 ≤ b.cost t :=
  hb.cost_zero (A := A) ▸ hb.cost_le (by simp)

end TestPrice.At

end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Mix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} {A : Env X}

namespace Test

/-- Keep commands and combine tops (or lower the tops).

Typically `a` and `b` are weights summing to one, for convexity.
Or both are one, for recession.
-/
inductive Mix (a b : ℝ) : Test K A → Test K A → Test K A → Prop
  | zero : Mix a b 0 0 0
  | run {c : Cmd K A} {h h' H : ℝ} (hle : H ≤ a*h + b*h') :
      Mix a b (run c h) (run c h') (run c H)
  | add {x y z x' y' z'} :
      Mix a b x y z → Mix a b x' y' z' → Mix a b (x+x') (y+y') (z+z')

end Test

end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Recession
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} {A : Env X}

/-! ## Dropping denominators -/

@[simps] def Win.strip (w : Win K A) : Win K A :=
  { w with d := 1, ne := one_ne_zero, tau := 0, nonneg := le_rfl }

@[simp] def Cmd.strip : Cmd K A → Cmd K A
  | .tap t => .tap t
  | .win w D => .win w.strip D

@[simp] def Cmd.premium (v : FinPlace K) (κ : ℝ) : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.cut.J.mass * (w.slope v κ * D.width)

namespace Test

def strip : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1.strip, ch.2)

def premium (v : FinPlace K) (κ : ℝ) : Test K A →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => ch.1.premium v κ)

@[simp] theorem strip_run (c : Cmd K A) (h : ℝ) :
    (run c h).strip = run c.strip h := by simp [run, strip]

@[simp] theorem pure_strip (x : Test K A) : x.strip.Pure := by
  induction x using Test.induct2 <;> simp_all

@[simp] theorem premium_run (c : Cmd K A) (h : ℝ) :
    (run c h).premium v κ = c.premium v κ := by simp [run, premium]

end Test

/-! ## Recession -/

end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Tile
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

abbrev play {n : ℕ} : ModO K n → 𝓞 K :=
  ModO.rep (RingOfIntegers.basis K)

variable {ι : Type} [Fintype ι]

def tile (I : Sector) (t : ℝ) (D : ι → Band) (n : ℕ) :
    Test K (Env.atom I (ModO K n)) :=
  ∑ σ : Gal(K/ℚ), ∑ i, Test.win
    (.marker I (fun x => σ • play x) Env.typed_atom) (D i) t

variable {I : Sector} {t : ℝ} {D : ι → Band} {n : ℕ} [NeZero n]

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_21 :
    (K : Type) → (ec_h0 : Field.{0} K) → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_29 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → {κ : Real} → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → Ultrafilter.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_30 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → {κ : Real} → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → {X : Type} → {A : OAI.NumberTheory.Beal.Cone.Env X} → (inst : Finite.{1} X) → (inst_1 : Nonempty.{1} X) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ inst) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ inst_1 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_31 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → {κ : Real} → (Z : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.ProbeCalculus.Series (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ Z) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ Z) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_32 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat.Primes :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_33 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → {κ : Real} → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_46 :
    OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_39 (OAI.NumberTheory.Beal.Cone.Sector.mass I) t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_47 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (ec76338_2286_1_32 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_56 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → CommRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @OAI.NumberTheory.Beal.instCommRingModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_59 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ Nat.card.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_60 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ Real.log (ec76338_2286_1_11 (ec76338_2286_1_47 K ec_h0 ec_h1 v))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_61 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @OAI.NumberTheory.Beal.NeutralSubstitution.play K ec_h0 ec_h1 (ec76338_2286_1_47 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_63 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @id.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_65 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) → Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) ↦ @OAI.NumberTheory.Beal.ModO.instFiniteOfNumberFieldOfNeZeroNat.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) ec_h1 ec_h6

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_67 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Sector → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ OAI.NumberTheory.Beal.Cone.Env.atom I (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_73 :
    OAI.NumberTheory.Beal.Cone.Sector → Real → Real → Real :=
  fun (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_39 (ec76338_2286_1_46 I t)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_74 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) {f : @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @NumberField.RingOfIntegers.{0} K ec_h0}, @OAI.NumberTheory.Beal.Cone.Env.Typed (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (@NumberField.RingOfIntegers.{0} K ec_h0) (OAI.NumberTheory.Beal.Cone.Env.atom I (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v))) I f :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ @OAI.NumberTheory.Beal.Cone.Env.typed_atom (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (@NumberField.RingOfIntegers.{0} K ec_h0) I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_77 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → (I : OAI.NumberTheory.Beal.Cone.Sector) → Real → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (OAI.NumberTheory.Beal.Cone.Env.atom I (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) ↦ @OAI.NumberTheory.Beal.NeutralSubstitution.tile K ec_h0 ec_h1 ι ec_h2 I t D (ec76338_2286_1_47 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_79 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_50 (ec76338_2286_1_47 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_80 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ Real.log (ec76338_2286_1_79 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_84 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → @OAI.NumberTheory.Beal.WindowPrice.Win K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) → OAI.NumberTheory.Beal.Band → Real → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test.win K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_85 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → @OAI.NumberTheory.Beal.WindowPrice.Win K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ @OAI.NumberTheory.Beal.WindowPrice.Win.tau K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_86 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → @OAI.NumberTheory.Beal.WindowPrice.Win K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ @OAI.NumberTheory.Beal.WindowPrice.Win.d K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_88 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → (x : @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.Cone.Env.Typed (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) (OAI.NumberTheory.Beal.Cut.I (OAI.NumberTheory.Beal.Cut.full I)) x → (d : @NumberField.RingOfIntegers.{0} K ec_h0) → @Ne.{1} (@NumberField.RingOfIntegers.{0} K ec_h0) d (@OfNat.ofNat.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (nat_lit 0) (@Zero.toOfNat0.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@MulZeroClass.toZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@instMulZeroClassOfSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0))))))) → (tau : Real) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) tau → @OAI.NumberTheory.Beal.WindowPrice.Win K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ @OAI.NumberTheory.Beal.WindowPrice.Win.mk K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) (OAI.NumberTheory.Beal.Cut.full I)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_89 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Real → (ι → OAI.NumberTheory.Beal.Band) → ι → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) (i : ι) ↦ ec76338_2286_1_23 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (ec76338_2286_1_39 t (OAI.NumberTheory.Beal.Band.hi (D i))) (ec76338_2286_1_60 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_90 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_73 I t (Real.log (ec76338_2286_1_11 (ec76338_2286_1_59 K ec_h0 ec_h1 v)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_95 :
    OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_58 (ec76338_2286_1_72 (OAI.NumberTheory.Beal.Cone.Sector.mass I) ec76338_2286_1_54)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_96 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_73 I t (ec76338_2286_1_91 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_98 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_58 (ec76338_2286_1_72 (ec76338_2286_1_60 K ec_h0 ec_h1 v) ec76338_2286_1_54)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_99 :
    OAI.NumberTheory.Beal.Cone.Sector → Real :=
  fun (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_95 I ec76338_2286_1_53

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_100 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec76338_2286_1_47 K ec_h0 ec_h1 v) (ec76338_2286_1_87 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_101 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → AddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_56 K ec_h0 ec_h1 v)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_102 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → NonAssocSemiring.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_56 K ec_h0 ec_h1 v)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_105 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_39 (ec76338_2286_1_91 K ec_h0 ec_h1) (ec76338_2286_1_80 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_106 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → AddCommMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ @AddCancelCommMonoid.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I)) (@Multiset.instAddCancelCommMonoid.{0} (Prod.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I)) Real))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_107 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_98 K ec_h0 ec_h1 v ec76338_2286_1_53

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_108 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_24 (ec76338_2286_1_10 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real Real.semiring)))) (ec76338_2286_1_79 K ec_h0 ec_h1 v) (ec76338_2286_1_87 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_110 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_39 (ec76338_2286_1_96 K ec_h0 ec_h1 I t) (ec76338_2286_1_60 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_113 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_73 I t (ec76338_2286_1_105 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_115 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_57 (ec76338_2286_1_107 K ec_h0 ec_h1 v) ec76338_2286_1_52

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_118 :
    OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_95 I (ec76338_2286_1_97 t)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_121 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → (I : OAI.NumberTheory.Beal.Cone.Sector) → (ι → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I)) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ @Finset.sum.{0, 0} ι (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I)) (ec76338_2286_1_106 K ec_h0 ec_h1 v I) (ec76338_2286_1_19 ι ec_h2)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_125 :
    OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_57 (ec76338_2286_1_118 I t) ec76338_2286_1_52

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_130 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_111 K ec_h0 ec_h1 (ec76338_2286_1_107 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_131 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), Nonempty.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_101 K ec_h0 ec_h1 v) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_101 K ec_h0 ec_h1 v))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_133 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_57 (ec76338_2286_1_130 K ec_h0 ec_h1 v) ec76338_2286_1_52

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_135 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_95 I (ec76338_2286_1_127 K ec_h0 ec_h1 t)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_136 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (t : Real) ↦ ec76338_2286_1_94 t (ec76338_2286_1_130 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_137 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I)) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ @Finset.sum.{0, 0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I)) (ec76338_2286_1_106 K ec_h0 ec_h1 v I) (ec76338_2286_1_103 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_138 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_57 (ec76338_2286_1_135 K ec_h0 ec_h1 I t) ec76338_2286_1_52

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_141 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @NumberField.RingOfIntegers.{0} K ec_h0 → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_69 K ec_h0) (ec76338_2286_1_102 K ec_h0 ec_h1 v)) (@NumberField.RingOfIntegers.{0} K ec_h0) (fun (x : @NumberField.RingOfIntegers.{0} K ec_h0) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (@RingHom.instFunLike.{0, 0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_69 K ec_h0) (ec76338_2286_1_102 K ec_h0 ec_h1 v)) (@OAI.NumberTheory.Beal.modO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_142 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → OAI.NumberTheory.Beal.Cone.Sector → Real → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) ↦ @ec76338_2286_1_21 K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_65 K ec_h0 ec_h1 v ec_h6) (ec76338_2286_1_131 K ec_h0 ec_h1 v) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) (ec76338_2286_1_77 K ec_h0 ec_h1 v ι ec_h2 I t D)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_143 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_95 I (ec76338_2286_1_136 K ec_h0 ec_h1 v t)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_144 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_57 (ec76338_2286_1_143 K ec_h0 ec_h1 v I t) ec76338_2286_1_52

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_147 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → SMul.{0, 0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @SMulZeroClass.toSMul.{0, 0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (@NumberField.RingOfIntegers.{0} K ec_h0) (@AddZero.toZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@AddZeroClass.toAddZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_81 K ec_h0))) (@DistribSMul.toSMulZeroClass.{0, 0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_81 K ec_h0) (@DistribMulAction.toDistribSMul.{0, 0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_117 K ec_h0 ec_h1) (ec76338_2286_1_76 K ec_h0) (@MulSemiringAction.toDistribMulAction.{0, 0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_117 K ec_h0 ec_h1) (@Ring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_40 K ec_h0)) (@NumberField.RingOfIntegers.instMulSemiringAction.{0, 0} K ec_h0 (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (ec76338_2286_1_78 K ec_h0 ec_h1) (@AlgEquiv.applyMulSemiringAction.{0, 0} Rat K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1))))))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_148 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1) → @NumberField.RingOfIntegers.{0} K ec_h0 → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @HSMul.hSMul.{0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.RingOfIntegers.{0} K ec_h0) (@instHSMul.{0, 0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_147 K ec_h0 ec_h1))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_151 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → (I : OAI.NumberTheory.Beal.Cone.Sector) → Real → (ι → OAI.NumberTheory.Beal.Band) → @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) (i : @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) ↦ ec76338_2286_1_121 K ec_h0 ec_h1 v ι ec_h2 I fun (i_1 : ι) ↦ ec76338_2286_1_84 K ec_h0 ec_h1 v I (ec76338_2286_1_88 K ec_h0 ec_h1 v I (fun (x : @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) ↦ ec76338_2286_1_148 K ec_h0 ec_h1 i (ec76338_2286_1_61 K ec_h0 ec_h1 v x)) (@ec76338_2286_1_74 K ec_h0 ec_h1 v I fun (x : @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) ↦ ec76338_2286_1_148 K ec_h0 ec_h1 i (ec76338_2286_1_61 K ec_h0 ec_h1 v x)) (ec76338_2286_1_83 K ec_h0) (ec76338_2286_1_22 K ec_h0 ec_h1) ec76338_2286_1_38 OAI.NumberTheory.Beal.WindowPrice.Win.marker.q852aux_2) (D i_1) t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_164 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Sector → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_67 K ec_h0 ec_h1 v I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_165 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → @OAI.NumberTheory.Beal.WindowPrice.Win K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_86 K ec_h0 ec_h1 v I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_166 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → @OAI.NumberTheory.Beal.WindowPrice.Win K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_85 K ec_h0 ec_h1 v I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_167 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → (I : OAI.NumberTheory.Beal.Cone.Sector) → (ι → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I)) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_121 K ec_h0 ec_h1 v ι ec_h2 I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_168 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (i : @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (x : @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) ↦ ec76338_2286_1_148 K ec_h0 ec_h1 i (ec76338_2286_1_61 K ec_h0 ec_h1 v x)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_169 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.WindowPrice.Win K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (i : @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) ↦ ec76338_2286_1_88 K ec_h0 ec_h1 v I (ec76338_2286_1_168 K ec_h0 ec_h1 v i) (@ec76338_2286_1_74 K ec_h0 ec_h1 v I (ec76338_2286_1_168 K ec_h0 ec_h1 v i)) (ec76338_2286_1_162 K ec_h0) (ec76338_2286_1_22 K ec_h0 ec_h1) ec76338_2286_1_38 OAI.NumberTheory.Beal.WindowPrice.Win.marker.q852aux_2

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_170 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Band → Real → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (i : @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) ↦ ec76338_2286_1_84 K ec_h0 ec_h1 v I (ec76338_2286_1_169 K ec_h0 ec_h1 v I i)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_171 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → (I : OAI.NumberTheory.Beal.Cone.Sector) → Real → (ι → OAI.NumberTheory.Beal.Band) → @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1) → ι → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) (i : @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (i_1 : ι) ↦ ec76338_2286_1_170 K ec_h0 ec_h1 v I i (D i_1) t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_172 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Sector → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_164 K ec_h0 ec_h1 v I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_174 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → @OAI.NumberTheory.Beal.WindowPrice.Win K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_166 K ec_h0 ec_h1 v I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_175 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Sector → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_164 K ec_h0 ec_h1 v I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_176 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → @OAI.NumberTheory.Beal.WindowPrice.Win K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_165 K ec_h0 ec_h1 v I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_177 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.WindowPrice.Win K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (ec76338_2286_1_67 K ec_h0 ec_h1 v I) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (i : @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) ↦ ec76338_2286_1_169 K ec_h0 ec_h1 v I i

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_182 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Sector → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_67 K ec_h0 ec_h1 v I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_183 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (a : @AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (x : @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) ↦ ec76338_2286_1_148 K ec_h0 ec_h1 a (ec76338_2286_1_61 K ec_h0 ec_h1 v x)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_189 :
    (K : Type) → (ec_h0 : Field.{0} K) → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_2286_1_21 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_194 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_63 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_195 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_61 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_196 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @NumberField.RingOfIntegers.{0} K ec_h0 → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_141 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_197 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_47 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_198 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), Nonempty.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_131 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_199 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → {X : Type} → {A : OAI.NumberTheory.Beal.Cone.Env X} → (inst : Finite.{1} X) → (inst_1 : Nonempty.{1} X) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ inst) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ inst_1 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) ↦ @ec76338_2286_1_30 K ec_h0 ec_h1 v κ

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_200 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) → Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) ↦ ec76338_2286_1_65 K ec_h0 ec_h1 v ec_h6

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_201 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) ↦ @ec76338_2286_1_33 K ec_h0 ec_h1 v κ

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_202 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → Ultrafilter.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) ↦ @ec76338_2286_1_29 K ec_h0 ec_h1 v κ

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_203 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Sector → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_67 K ec_h0 ec_h1 v I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_204 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (Z : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.ProbeCalculus.Series (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ Z) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ Z) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) ↦ @ec76338_2286_1_31 K ec_h0 ec_h1 v κ

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_205 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_110 K ec_h0 ec_h1 v I t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_206 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_90 K ec_h0 ec_h1 v I t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_207 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → Real → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (κ : Real) ↦ @OAI.NumberTheory.Beal.WindowPrice.System.W K ec_h0 ec_h1 P v κ

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_208 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → (I : OAI.NumberTheory.Beal.Cone.Sector) → Real → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (OAI.NumberTheory.Beal.Cone.Env.atom I (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_2286_1_77 K ec_h0 ec_h1 v ι ec_h2 I t D

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_209 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → OAI.NumberTheory.Beal.Cone.Sector → Real → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) ↦ ec76338_2286_1_142 K ec_h0 ec_h1 v ι ec_h2 I t D P ec_h6

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_211 :
    (K : Type) → (ec_h0 : Field.{0} K) → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_2286_1_189 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_215 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_194 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_216 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_195 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_217 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), Nonempty.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_198 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_218 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_197 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_219 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @NumberField.RingOfIntegers.{0} K ec_h0 → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_196 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_220 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) → Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) ↦ ec76338_2286_1_200 K ec_h0 ec_h1 v ec_h6

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_221 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → Ultrafilter.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) ↦ ec76338_2286_1_202 K ec_h0 ec_h1 v κ

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_222 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (Z : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.ProbeCalculus.Series (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ Z) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ Z) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) ↦ ec76338_2286_1_204 K ec_h0 ec_h1 v κ

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_223 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → {X : Type} → {A : OAI.NumberTheory.Beal.Cone.Env X} → (inst : Finite.{1} X) → (inst_1 : Nonempty.{1} X) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ inst) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ inst_1 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) ↦ ec76338_2286_1_199 K ec_h0 ec_h1 v κ

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_224 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) ↦ ec76338_2286_1_201 K ec_h0 ec_h1 v κ

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_225 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Sector → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_203 K ec_h0 ec_h1 v I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_226 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_206 K ec_h0 ec_h1 v I t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_227 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → Real → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (κ : Real) ↦ ec76338_2286_1_207 K ec_h0 ec_h1 v P κ

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_228 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_205 K ec_h0 ec_h1 v I t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_229 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → (I : OAI.NumberTheory.Beal.Cone.Sector) → Real → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (OAI.NumberTheory.Beal.Cone.Env.atom I (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_2286_1_208 K ec_h0 ec_h1 v ι ec_h2 I t D

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_234 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_218 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_235 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), Nonempty.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_217 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_236 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_215 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_237 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_216 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_238 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @NumberField.RingOfIntegers.{0} K ec_h0 → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_219 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_239 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Sector → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) ↦ ec76338_2286_1_225 K ec_h0 ec_h1 v I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_240 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) → Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) ↦ ec76338_2286_1_220 K ec_h0 ec_h1 v ec_h6

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_241 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.ProbeCalculus.Series (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_222 K ec_h0 ec_h1 v κ L

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_242 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_226 K ec_h0 ec_h1 v I t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_243 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Cone.Sector → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) ↦ ec76338_2286_1_228 K ec_h0 ec_h1 v I t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_244 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → Ultrafilter.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_221 K ec_h0 ec_h1 v κ L

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_245 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → (I : OAI.NumberTheory.Beal.Cone.Sector) → Real → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) (OAI.NumberTheory.Beal.Cone.Env.atom I (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_2286_1_229 K ec_h0 ec_h1 v ι ec_h2 I t D

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_246 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L), Nonempty.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec76338_2286_1_235 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_247 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec76338_2286_1_236 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_248 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) → ∀ (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L), Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec76338_2286_1_240 K ec_h0 ec_h1 v ec_h6

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_249 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Sector → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec76338_2286_1_239 K ec_h0 ec_h1 v I

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_250 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @Module.{0, 0} Real (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L)) Real.semiring (@AddCommGroup.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.Asymptotic.instModuleReal.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_252 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → AddCommMonoid.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @AddCommGroup.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_253 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → (I : OAI.NumberTheory.Beal.Cone.Sector) → Real → (ι → OAI.NumberTheory.Beal.Band) → (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec76338_2286_1_239 K ec_h0 ec_h1 v I) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec76338_2286_1_240 K ec_h0 ec_h1 v ec_h6) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec76338_2286_1_235 K ec_h0 ec_h1 v :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @ec76338_2286_1_223 K ec_h0 ec_h1 v κ L (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) (ec76338_2286_1_239 K ec_h0 ec_h1 v I) (ec76338_2286_1_240 K ec_h0 ec_h1 v ec_h6) (ec76338_2286_1_235 K ec_h0 ec_h1 v) (ec76338_2286_1_245 K ec_h0 ec_h1 v ι ec_h2 I t D)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_254 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → OAI.NumberTheory.Beal.Cone.Sector → Real → (ι → OAI.NumberTheory.Beal.Band) → @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) → (κ : Real) → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @ec76338_2286_1_211 K ec_h0 (ec76338_2286_1_224 K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) (ec76338_2286_1_240 K ec_h0 ec_h1 v ec_h6) (ec76338_2286_1_235 K ec_h0 ec_h1 v) (ec76338_2286_1_239 K ec_h0 ec_h1 v I) (ec76338_2286_1_245 K ec_h0 ec_h1 v ι ec_h2 I t D)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_255 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) (ec76338_2286_1_249 K ec_h0 ec_h1 v I κ L) (ec76338_2286_1_248 K ec_h0 ec_h1 v ec_h6 κ L) (ec76338_2286_1_246 K ec_h0 ec_h1 v κ L) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) (ec76338_2286_1_249 K ec_h0 ec_h1 v I κ L) (ec76338_2286_1_248 K ec_h0 ec_h1 v ec_h6 κ L) (ec76338_2286_1_246 K ec_h0 ec_h1 v κ L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_256 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (I : OAI.NumberTheory.Beal.Cone.Sector) → Real → (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) (ec76338_2286_1_249 K ec_h0 ec_h1 v I κ L) (ec76338_2286_1_248 K ec_h0 ec_h1 v ec_h6 κ L) (ec76338_2286_1_246 K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ProbeCalculus.Read.tap (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) (ec76338_2286_1_249 K ec_h0 ec_h1 v I κ L) (ec76338_2286_1_248 K ec_h0 ec_h1 v ec_h6 κ L) (ec76338_2286_1_246 K ec_h0 ec_h1 v κ L) (OAI.NumberTheory.Beal.Cone.up t) (ec76338_2286_1_247 K ec_h0 ec_h1 v κ L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_257 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → OAI.NumberTheory.Beal.Cone.Sector → Real → (ι → OAI.NumberTheory.Beal.Band) → @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_255 K ec_h0 ec_h1 v I ec_h6 κ L (ec76338_2286_1_253 K ec_h0 ec_h1 v ι ec_h2 I t D ec_h6 κ L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_258 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → Real → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @DFunLike.coe.{1, 1, 1} (@LinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring ec76338_2286_1_34 Real (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L)) Real.instAddCommMonoid (ec76338_2286_1_252 K ec_h0 ec_h1 v κ L) ec76338_2286_1_3 (ec76338_2286_1_250 K ec_h0 ec_h1 v κ L)) Real (fun (x : Real) ↦ @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L)) (@ec76338_2286_1_25 (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L)) Real.semiring Real.semiring Real.instAddCommMonoid (ec76338_2286_1_252 K ec_h0 ec_h1 v κ L) ec76338_2286_1_3 (ec76338_2286_1_250 K ec_h0 ec_h1 v κ L) ec76338_2286_1_34) (@OAI.NumberTheory.Beal.Asymptotic.const.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_259 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Sector → Real → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_258 K ec_h0 ec_h1 v κ L (ec76338_2286_1_242 K ec_h0 ec_h1 v I t)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_260 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Sector → Real → @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_255 K ec_h0 ec_h1 v I ec_h6 κ L (ec76338_2286_1_256 K ec_h0 ec_h1 v I t ec_h6 κ L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_261 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → OAI.NumberTheory.Beal.Cone.Sector → Real → (ι → OAI.NumberTheory.Beal.Band) → @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_258 K ec_h0 ec_h1 v κ L (ec76338_2286_1_254 K ec_h0 ec_h1 v ι ec_h2 I t D ec_h6 κ L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_262 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → Ultrafilter.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_244 K ec_h0 ec_h1 v κ L

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_263 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → Ultrafilter.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_244 K ec_h0 ec_h1 v κ L

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_264 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → Ultrafilter.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_244 K ec_h0 ec_h1 v κ L

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_269 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_234 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_270 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @NumberField.RingOfIntegers.{0} K ec_h0 → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_238 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_271 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → Ultrafilter.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_244 K ec_h0 ec_h1 v κ L

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_273 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.ProbeCalculus.Series (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_241 K ec_h0 ec_h1 v κ L

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_274 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Sector → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (I : OAI.NumberTheory.Beal.Cone.Sector) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_249 K ec_h0 ec_h1 v I κ L

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_276 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → (I : OAI.NumberTheory.Beal.Cone.Sector) → Real → (ι → OAI.NumberTheory.Beal.Band) → (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec76338_2286_1_239 K ec_h0 ec_h1 v I) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec76338_2286_1_240 K ec_h0 ec_h1 v ec_h6) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec76338_2286_1_235 K ec_h0 ec_h1 v :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (ec_h2 : Fintype.{0} ι) (I : OAI.NumberTheory.Beal.Cone.Sector) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) (ec_h6 : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ ec76338_2286_1_253 K ec_h0 ec_h1 v ι ec_h2 I t D ec_h6 κ L

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_277 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → (W : @OAI.NumberTheory.Beal.ProbeCalculus.World (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L)) → (@OAI.NumberTheory.Beal.ProbeCalculus.World.Val (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L) W fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) → @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L → @OAI.NumberTheory.Beal.ProbeCalculus.World.Ω (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_271 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_273 K ec_h0 ec_h1 v κ L) W → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (W : @OAI.NumberTheory.Beal.ProbeCalculus.World (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L)) (x : @OAI.NumberTheory.Beal.ProbeCalculus.World.Val (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L) W fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (w : @OAI.NumberTheory.Beal.ProbeCalculus.World.Ω (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_271 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_273 K ec_h0 ec_h1 v κ L) W) ↦ x i w

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_278 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → (W : @OAI.NumberTheory.Beal.ProbeCalculus.World (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L)) → (@OAI.NumberTheory.Beal.ProbeCalculus.World.Val (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L) W fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) → @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L → @OAI.NumberTheory.Beal.ProbeCalculus.World.Ω (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_271 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_273 K ec_h0 ec_h1 v κ L) W → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (W : @OAI.NumberTheory.Beal.ProbeCalculus.World (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L)) (x : @OAI.NumberTheory.Beal.ProbeCalculus.World.Val (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L) W fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) (j : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ω : @OAI.NumberTheory.Beal.ProbeCalculus.World.Ω (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_271 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_273 K ec_h0 ec_h1 v κ L) W) ↦ ec76338_2286_1_237 K ec_h0 ec_h1 v (x j ω)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_279 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (κ : Real) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) → (W : @OAI.NumberTheory.Beal.ProbeCalculus.World (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L)) → (@OAI.NumberTheory.Beal.ProbeCalculus.World.Val (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L) W fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) → @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L → @OAI.NumberTheory.Beal.ProbeCalculus.World.Ω (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_271 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_273 K ec_h0 ec_h1 v κ L) W → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_47 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (κ : Real) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (W : @OAI.NumberTheory.Beal.ProbeCalculus.World (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L)) (x : @OAI.NumberTheory.Beal.ProbeCalculus.World.Val (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_244 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_241 K ec_h0 ec_h1 v κ L) W fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_2286_1_234 K ec_h0 ec_h1 v)) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (w : @OAI.NumberTheory.Beal.ProbeCalculus.World.Ω (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (ec76338_2286_1_271 K ec_h0 ec_h1 v κ L) (ec76338_2286_1_273 K ec_h0 ec_h1 v κ L) W) ↦ ec76338_2286_1_270 K ec_h0 ec_h1 v (ec76338_2286_1_237 K ec_h0 ec_h1 v (x i w))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_283 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_269 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_290 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_60 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_291 :
    (ι : Type) → Real → (ι → OAI.NumberTheory.Beal.Band) → ι → Real :=
  fun (ι : Type) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) (i : ι) ↦ ec76338_2286_1_39 t (OAI.NumberTheory.Beal.Band.hi (D i))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_292 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_2286_1_290 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_293 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Real → (ι → OAI.NumberTheory.Beal.Band) → ι → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (t : Real) (D : ι → OAI.NumberTheory.Beal.Band) (i : ι) ↦ ec76338_2286_1_23 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (ec76338_2286_1_291 ι t D i) (ec76338_2286_1_292 K ec_h0 ec_h1 v)

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K} {T : Test K A}

/-- Coverage of a signal through windows by a test, in one lab. -/
@[expose] def HasWindows (L : ScaledModel v κ) (D : ι → Band) (t : ℝ)
    (f : X → 𝓞 K) (T : Test K A) : Prop :=
  ∀ (W : World L.series) x, W.Sees (T.read L) x → ∀ (σ : Gal(K/ℚ)) i,
    L.RealizesProfile W c ((D i).up 0 t) (σ • (fun j ω => f (x j ω)))

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Transmission
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)

variable {s : Input K} {S : Finset (FinPlace K)} {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s frob S d p m) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
  {v : FinPlace K}

section
variable {κ₀ : ℝ} {L : ScaledModel v κ₀} {W : World L.series} {x : W.Val (fun _ => X)}

@[expose] def signal (x : W.Val (fun _ => X)) (j : J) (k : Fin 2) : W.Val (fun _ => 𝓞 K) :=
  fun n ω => Y.y j (x n ω) k

end

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_Wheel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair.Wheel

def first (Z : Nat) : Block where
  span := width
  read t := (M : Int)*t - bias
  mask q := basic 3 5 q M bias width Z

def packed (Z : Nat) : Block :=
  first Z
    |>.extend (choices 13 Z)
    |>.extend (choices 9 Z)
    |>.extend (choices 7 Z)

/-- For fixed last digit, intersect all masks and test survivors exactly. -/
def last (Z : Nat) (b : Block) (d : Nat) : Bool :=
  let m := sift (fun q => (b.mask q).shiftLeft (shift q d)) sieves (low b.span)
  finish 3 5 Z (fun t => b.read t + d) m

def check (Z : Nat) : Bool :=
  (choices 19 Z).all (last Z (packed Z))

end OAI.NumberTheory.Beal.Pair.Wheel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_Ranges
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sieve ranges

Define the tasks for the finite verification. The `Run` predicate is
partitioned into many Boolean-test leaves, allowing each test to be
verified in the kernel separately (so memory use stays bounded).

For a fixed pair `(i,j)`, each batch takes `z` in one residue class,
trying all `k`. This allows sharing modulus tables across different k.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair.Ranges

/-! ### Batches -/

/-! ### Direct sieve tuning -/

/-- Direct-sieve task with a fixed pair of exponents. -/
def Job (i j : Nat) (ks : List Nat) (yLimit zLimit : Nat) : Prop :=
  let radius := bisect j yLimit 20 0
  let bias := if j == 4 then 0 else radius
  yLimit.ble ((radius+1)^j) = true ∧
  Batches (fun k => direct i j k (mods i) bias (bias+radius+1))
    ks zLimit (depth i j)

/-! ### Verification goals -/

/-- The kernel computation, as a tree of goals. The bounds are strict:
|y|^j < yLimit and z^k < zLimit. -/
def Run : Prop :=
  -- i,j,k ≥ 4; bound 74 bits. Exclude k=4 (signature 444).
  (Each (exps 4 73) fun i =>
    Each (exps i 73) fun j =>
      Job i j (exps (max j 5) 73) (2^74) (2^74)) ∧
  -- i=3, j,k ≥ 7; bound 102 bits.
  (Each (exps 7 103) fun j =>
    Job 3 j (exps j 103) (2^102) (2^102)) ∧
  -- i=3, j=5, k ≥ 7; two rectangles, bits (75,102) or (129,99).
  Job 3 5 (exps 7 103) (2^75) (2^102) ∧
  Batches (fun k z => Wheel.check (z^k)) (exps 7 103) (2^99) 8

end OAI.NumberTheory.Beal.Pair.Ranges
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PowerPrice_Trial
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_up _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Cone Gauss OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S : Type} {ι : S → Type} {A X B : Type} [Field A] [Field B]

variable [Fintype S] [∀ s, Fintype (ι s)]

def vars (X : Type) (a : Arena A B) (w : ∀ s, ι s → ℝ) :=
  sig (a.x (extend X w 0))

namespace Rig

variable (R : Rig A X ι) [Finite X] [Nonempty X]

def trial : Trial A (Var X ι) X where
  env := R.env
  tap := R.tap
  S := S
  idx _ := Fin (Nat.card X)
  site s := up (R.top s)
  coeff s k x := mark MvPolynomial.X s k *
    R.signal MvPolynomial.C (sig MvPolynomial.X) s x ^ k.val
  sep := R.separates
  unit _ := ⟨⟨0, Nat.card_pos⟩, fun x => by simp [mark]⟩
  integral s k x := by
    apply mul_mem
    · unfold mark
      split
      · exact one_mem _
      · exact intPoly_X _
    · apply pow_mem
      exact sum_mem fun i _ =>
        mul_mem (intPoly_X _) (intPoly_C (R.integral s i x))

end Rig
end OAI.NumberTheory.Beal.PowerPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PowerPrice_Empirical
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice

open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset
open scoped BigOperators

variable {K A X S B : Type} {ι : S → Type} [Field A] [Field B]

namespace Rig

variable [Fintype S] [∀ s, Fintype (ι s)] (R : Rig A X ι)

section Finite

variable [Finite X] [Nonempty X]
variable {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
variable (w : ∀ s, ι s → ℝ)

def bid (a : Arena A B) (p : PriceAt B) (w : ∀ s, ι s → ℝ) : ℝ :=
  R.trial.price a p (extend X w 0)

end Finite

variable [Field K] [NumberField K] {e : K →+* A} {P : System e}

section Finite
variable [Finite X] [Nonempty X]

def cold (P : System e) (w : ∀ s, ι s → ℝ) :=
  R.bid P.arena P.cold w

def drop (P : System e) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) :=
  R.cold P w - P.coldPrice R.trial (extend X w f)

/-- Left side with possible penalties. -/
def debit (P : System e) (V : Finset (FinPlace K)) (t : ℝ)
    (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) :=
  ∑ v ∈ V, v.place.weight * P.mean v t (P.loss R.trial (extend X w f))

end Finite

end Rig
end OAI.NumberTheory.Beal.PowerPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PowerPrice_Zoom
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset Asymptotic Filter Topology
open scoped BigOperators

variable {K A S : Type} [Field K] [NumberField K] [Field A]
variable {e : K →+* A} {P : System e} (Z : Zoom P)
variable {ι : S → Type} [Fintype S] [∀ s, Fintype (ι s)]
variable {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι) [∀ n, Nonempty (X n)]
variable (Q : ∀ s, ι s → ℝ)

section
variable [∀ n, Finite (X n)]

def frozen : Asymptotic Z.U :=
  mk Z.U fun j => (R (Z.b j)).cold P (wt Q (Z.b j))

def warm {v : FinPlace K} {κ : ℝ} (z : Z.Z v κ) : Asymptotic Z.U :=
  mk Z.U fun j => (R (Z.b j)).bid P.arena (P.lab (Z.pr z j)) (wt Q (Z.b j))

open Real

def Payable (m : S → ℝ) : Prop :=
  ∀ α ε : ℝ, 0 < ε →
    (mk Z.U fun j =>
      (R (Z.b j)).drop P (wt Q (Z.b j)) (charges m α (Z.b j) ε)) ≤
        const Z.U (ε * ∑ s, m s * lossRate α)

end

end OAI.NumberTheory.Beal.PowerPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterBasic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h s t k : ℝ} {f g j : ℝ → ℝ}

/-! ### Bose costs -/

variable (μ : Measure ℝ)

/-! ### Shape measure -/

/-- Short for a vertical query. -/
abbrev q (L : LocalModel B p) (I : Sector) (S : Shape) (a b s : ℝ) : L.Screen I S :=
  L.query I S (up a) (up b) s

/-! ### Pulls and scalars -/

structure Score (L : LocalModel B p) (c : B) (k : ℝ) : Prop where
  mem : c ∈ L.O
  av : L.av c = Real.exp (-k)

variable {c d : B}

abbrev sc (L : LocalModel B p) (S : Shape) (c : B) (i : ι B) :
    S.X (L.R i) →+ S.X (L.R i) :=
  S.scale (L.red i c)

end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterExpression
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "Q" => q L I S

/-- Expressions built by joining or meeting vertical queries. The first
index (raw temperature) is given on the whole line in inverse-frequency
coordinates; we can use negative arguments when finding an intersection. -/
inductive Span (a : ℝ) : (ℝ → ℝ) → L.Screen I S → Prop
  | atom {b s : ℝ} (hs : 0 < s) : Span a (fun u => b - s * u) (Q a b s)
  | hi {f g : _} {P R : _} : Span a f P → Span a g R → Span a (f ⊔ g) (P ⊔ R)
  | lo {f g : _} {P R : _} : Span a f P → Span a g R → Span a (f ⊓ g) (P ⊓ R)

/-- Clipped representation by a lattice expression. -/
def Rep (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) : Prop :=
  ∃ e, Span a e P ∧ ∀ r, 0 < r → clip a e r = f r

end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterInverse
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "Q" => q L I S

/-- Test representing profile `f` by probe `P`. The parameters are the
bounding line, the scalar and its score, and the auxiliary floor. -/
def Test (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S)
    (h s : ℝ) (c : B) (k b : ℝ) : Prop :=
  ∃ X,
    Q b a 0 ≤ X ∧
    X ≤ Q b a 0 ⊔ Q b h s ∧
    X ⊔ Probe.tap (up a) = P ∧
    Rep b (bend b k f) (X.pull (up b) (sc L S c))

/-- The inverse certificate says that for some parameters the test
passes at all sufficiently low auxiliary floors. -/
structure Cert (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) : Prop where
  radial : Radial a f
  test : ∃ h s c k, 0 < s ∧ Score L c k ∧ 0 < k ∧
    ∀ᶠ b in atBot, Test a f P h s c k b

/-! ### The two intervals -/

/-! ### Producing certificates by inverting pull -/

/-! ### Stability -/

end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterComplete
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "C" => Asymptotic.const (U B)
local notation "ν" => L.μShape I S 1

/-- Completion of the correspondence. -/
structure Completion (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) : Prop where
  radial : Radial a f
  step (ε : ℝ) (hε : 0 < ε) :
    ∃ g R, Cert a g R ∧ cost ν f g ≤ ε ∧ cost ν g f ≤ ε ∧ R.Close P (C ε)

end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterLaws
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
open G

abbrev layer (L : LocalModel B p) (D : Cut) (S : Shape) (a : ℝ) (f : ℝ → ℝ) : L.Screen D.I S :=
  (L.raster D.J S a f).focus D.I (up a)

end OAI.NumberTheory.Beal.LocalModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductLocalize
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a : ℝ} {f : ℝ → ℝ}
variable {D : Type} [Finite D]

abbrev Val (W : World L.series) (S : Shape) :=
  W.Val (fun i => S.X (L.R i))

/-- `x` is ready at radius `r` if it has all eligible queries,
with scores shifted by `k` to account for a scalar. -/
def Ready (W : World L.series) (I : Sector) (S : Shape) (f : ℝ → ℝ)
    (d : D → Demand) (b r k : ℝ) (x : Val W S) : Prop :=
  ∀ j, (d j).eligible f r →
    0 < (d j).score + k ∧ W.Has (q L I S b (d j).height ((d j).score + k)) x

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductSeparation
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

open scoped Pointwise
variable {I J K : Sector} {f g h : ℝ → ℝ} {r t u v : ℝ}

/-- A simultaneous pair of demands, and separating site. -/
structure Pair (I J K : Sector) where
  site : Plane
  left : Demand
  right : Demand
  height : ℝ
  temp_left : ∀ x ∈ I, temp x site ≤ left.height
  temp_right : ∀ x ∈ J, temp x site ≤ right.height
  temp_lower : ∀ x ∈ K, height ≤ temp x site

def Pair.reaches (p : Pair I J K) (r t : ℝ) : Prop :=
  p.left.score + p.right.score < r * (p.height - t)

/-- Low vertical site for tails. -/
def Pair.vertical (I J K : Sector) (a b c : ℝ) : Pair I J K :=
  ⟨up a, ⟨a, b⟩, ⟨a, c⟩, a, by simp, by simp, by simp⟩

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductBinary
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable [Bose] {T V : Shape} {D : Cut} {W : World L.series}
variable {a b u v t : ℝ} {f g h : ℝ → ℝ} {s : Set ℝ}

abbrev scale (c : B) (x : Val W S) : Val W S := fun i w => sc L S c i (x i w)
abbrev product (β : Shape.Bilin S T V) (x : Val W S) (y : Val W T) : Val W V :=
  fun i w => β.f (x i w) (y i w)

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductUnary
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {T : Shape} {a d : ℝ} {f : ℝ → ℝ}

variable (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i))

/-- Rescale degree `d`. -/
structure Law (I : Sector) (d : ℝ) (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i)) : Prop where
  pos : 0 < d
  pull {a b s : ℝ} (hs : 0 < s) :
    (q L I T a b s).pull (up a) φ ≤ q L I S a b (s / d)
  homogeneous {k : ℝ} (hk : 0 < k) :
    ∃ c c', Score L c k ∧ Score L c' (k / d) ∧
      ∀ᶠ i in U B, ∀ x, φ i (sc L S c' i x) = sc L T c i (φ i x)

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductFrobenius
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H

open Cone Profile ProbeCalculus G Filter MeasureTheory OAI.NumberTheory.ABC.Witt

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I : Sector} {a d : ℝ} {f : ℝ → ℝ} [Bose]
variable {Ω : World L.series}

omit [Bose] in
@[expose] def Low (a d : ℝ) (f : ℝ → ℝ) : Prop := ∀ r, 0 < r → r * (f r - a) ≤ d

/-! ### Truncation lifts -/

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Saturation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.Saturation

open Cone Profile ProbeCalculus G H Filter Set MeasureTheory
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {F : Type} [Finite F] {q : ℕ}

structure Labels (L : LocalModel B p) (q : ℕ) (l : F → B) : Prop where
  mem : ∀ x, l x ∈ L.O
  fixed : ∀ x, L.av (l x ^ q - l x) < 1
  sep : ∀ x y, x ≠ y → L.av (l x - l y) = 1

variable {l : F → B}

@[expose] def code (L : LocalModel B p) (l : F → B) (i : ι B) (x : F) := L.red i (l x)

/-- Positive score sufficient for label errors as well as Witt ghost errors. -/
structure Margin (L : LocalModel B p) (q : ℕ) (l : F → B) (k : ℝ) : Prop where
  pos : 0 < k
  low : k ≤ -Real.log (L.av p.val)
  dvd : ∃ c, Score L c k ∧
    (∀ᶠ i in U B, ∀ x (n : ℕ), L.red i c ∣ code L l i x - code L l i x ^ (q ^ n))

end OAI.NumberTheory.Beal.LocalModel.Saturation
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ZoomBasic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

/-- Profile in physical frequencies. -/
abbrev phys (i : Z.I) (f : ℝ → ℝ) (r : ℝ) : ℝ := f (Z.b i * r)

/-- The inner stage. -/
abbrev frame (i : Z.I) (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    (Z.lab i).Screen I S :=
  (Z.lab i).raster I S a (phys Z i f)

abbrev ν (i : Z.I) (I : Sector) (S : Shape) : Measure ℝ :=
  (Z.lab i).μShape I S (Z.b i)

end OAI.NumberTheory.Beal.ScaledModel.Zooming
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_Padic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Beal.ScaledModel

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}

variable {κ : ℝ} (L : ScaledModel v κ)

section

variable {x y : ℂ_[v.resPrime]}

theorem sec_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (x+y) j = L.sec x j + L.sec y j := by
  have hz := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  filter_upwards [L.eventually_cp_mem hx, L.eventually_cp_mem hy,
    L.eventually_cp_mem hz] with j hx hy hz
  unfold sec red
  rw [← LocalModel.red_add _ hx hy, LocalModel.red_eq_iff _ hz (Subring.add_mem _ hx hy)]
  exact (L.cp_spec ..).add x y

end
end OAI.NumberTheory.Beal.ScaledModel
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_SweepDefinitions
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone NumberField Real

/-- Sweep entropy bound with slack parameter `d` (sufficiently large depending
only on the number field). `w` are input log-widths, `len` are residual
log-length bounds for extracting rows at each embedding after seeing earlier
rows.

The cost bound has the main term predicted by residual lengths,
plus `d^2` per row per unit of raising and an exponentially small fee. -/
def SweepEntropy (K : Type) [Field K] [NumberField K] (d : ℝ) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] (L : Series u)
    {A : Type} [Fintype A] {B : Matrix A A (𝓞 K)} {h w : A → ℝ} {len : (K →+* ℂ) → A → ℝ},
    Residual B h w len →
    ∀ {c : Cut} {t H R : ℝ}, c.I.hi - c.I.lo ≤ 2 → 0 ≤ t → t ≤ H →
    (∀ a, h a ∈ Set.Icc t H) → d ≤ R → (∀ a, w a ∈ Set.Icc 0 R) →
    ∀ {X : Type} [Finite X] [Nonempty X] {E : Env X} (f : A → X → 𝓞 K),
    (∀ a, E.Typed c.I (f a)) →
    (∀ (σ : K →+* ℂ) a x, ‖σ (f a x)‖ ≤ exp (w a + d)) →
    (Finset.univ.sup (fun a => Read.tapMod c (h a) 0 (fun x => ∑ b, B a b * f b x)) :
      Read L (fun _ => E)).Bound (Finset.univ.sup fun a => Read.tapMod c t 0 (f a))
      (Asymptotic.const u (c.J.mass * (∑ a, (h a - t) * ((∑ σ, len σ a) + d^2))
        + Fintype.card A * (d * H * R * exp (-d/4))))

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Bonus
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open OAI.NumberTheory.Transcendence.Arith Cone Degree Real Filter

variable {n : ℕ}

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ)

/-- Exact convolution lift for the multi-input space. -/
def convLift (n : ℕ) (z : Z.ι) (k : ℕ) : (Bool × Fin n → Z.R z) → Z.B :=
  coeff (fun i x => (Z.lab z.1).lift z.2 (x i)) k

namespace Mesh
variable (M : Mesh)

/-- The trial legs: input powers together with discounted exact-convolution powers. -/
def trialLegs (n : ℕ) : Legs M.J (Bool × Fin n) Z.lab :=
  fun z j =>
    let L := (Z.lab z.1).lab
    plain Z.lab Z.b (fun _ => M.s) z j +
      ∑ k : Fin (2*n-1), Leg.power L (L.scl (M.so j / Z.b z.1) • convLift Z n z k)

end Mesh
end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Laws
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open ProbeCalculus Cone Real

/-- Independent inputs in left/right sectors. -/
abbrev env (g : Angle) (n : ℕ) (R : Type) : Env (Bool × Fin n → R) :=
  Env.pi fun i => Env.atom (g.side i.1) R

variable {ι : Type} {u : Ultrafilter ι}

/-- Read probe on each output coordinate. -/
def outputs {L : Series u} (g : Angle) (n : ℕ) {R : ι → Type}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    (P : Probe L g.all R) : Read L (fun i => env g n (R i)) :=
  Finset.univ.sup fun k : Fin (2*n-1) => P.read fun _ x => coeff x k

/-- Output taps at height h, masked to the middle sector. -/
def taps (L : Series u) (g : Angle) (n : ℕ) (F : Type) [CommRing F] [Finite F] (h : ℝ) :
    Read L (fun _ => env g n F) :=
  outputs g n (Probe.mask g.mid 0 (up h))

/-- Segre bound with square-root and angular losses. -/
def Saturated (L : Series u) : Prop :=
  ∀ (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F] (h : ℝ), 0 ≤ h →
    Asymptotic.const u (h * g.ω * log (Nat.card F) *
        (2*(n:ℝ) * (1 - 10*g.η) - √(2*(n:ℝ)))) ≤
      (taps L g n F h).cost

end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Read
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open Cone ProbeCalculus Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable (g : Angle) (n : ℕ) {R : ι → Type}
variable [∀ i, CommRing (R i)] [∀ i, Finite (R i)]

abbrev envs (g : Angle) (n : ℕ) (R : ι → Type) :=
  fun i => env g n (R i)

abbrev Sides (L : Series u) (g : Angle) (R : ι → Type)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :=
  ∀ b, Probe L (g.side b) R

/-- Read the appropriate side probe on each input. -/
def inputs (A : Sides L g R) : Read L (envs g n R) :=
  Finset.univ.sup fun i : Bool × Fin n => (A i.1).read fun _ x => x i

variable {g n}

abbrev Vector (W : World L) (n : ℕ) (R : ι → Type) :=
  W.Val fun i => Bool × Fin n → R i

abbrev get (W : World L) (x : Vector W n R) (i : Bool × Fin n) : W.Val R :=
  fun z w => x z w i

abbrev prodCoeff (W : World L) (x : Vector W n R) (k : ℕ) : W.Val R :=
  fun z w => coeff (x z w) k

end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Trial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter MeasureTheory Real
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (g : Angle) (n : ℕ)

/-- Same profile on all inputs. -/
def fresh (f : ℝ → ℝ) : Read Z.series (envs g n Z.R) :=
  inputs g n (fun _ => Z.win _ .id 0 f)

namespace Mesh

/-- Joint trial reading. -/
def trial (M : Mesh) : Read Z.series (envs g n Z.R) :=
  fresh Z g n M.G ⊔ outputs g n (Z.win g.all .id 0 M.F)

end Mesh
end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Comparison
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter MeasureTheory Real
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (g : Angle) (n : ℕ) (D : Band) (t : ℝ)

/-- Rectangular output probe in the comparison. -/
@[expose] def window : Probe Z.series g.all Z.R :=
  Z.view ⟨_,_,g.wide_le⟩ .id 0 (D.up 0 t)

/-! ## Gluing a condition (joint interpolation) across a cut -/

/-! ## Joint trial interpolation -/

end OAI.NumberTheory.Beal.Segre
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Twin
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open Cone ProbeCalculus Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {g : Angle} {R S : ι → Type}
variable [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
variable [∀ i, CommRing (S i)] [∀ i, Finite (S i)]

abbrev Base (W : World L) (J : Sector) (x : W.Val R) :=
  W.Has (Probe.tap 0 : Probe L J R) x

abbrev labelAll (W : World L) {n : ℕ} (label : ∀ i, S i → R i)
    (y : Vector W n S) : Vector W n R :=
  fun z w i => label z (y z w i)

structure Twin (n : ℕ) (A : Sides L g R) (B : Sides L g S)
    (P : Probe L g.all R) (Q : Probe L g.all S) (label : ∀ i, S i → R i) : Prop where
  match_cap (b : Bool) : (A b).defect (Probe.tap 0) ≤ (B b).defect (Probe.tap 0)
  recover (W : World L) (b : Bool) (y : W.Val S) :
    Base W (g.side b) y →
    W.Has (A b) (fun z w => label z (y z w)) → W.Has (B b) y
  mul (W : World L) (b : Bool) (x y : W.Val R) :
    W.Has (A b) x → Base W (g.side (!b)) y → W.Has P (x*y)
  descend (W : World L) (y : Vector W n S) (k : Fin (2*n-1)) :
    W.Assigns (envs g n S) y → W.Has Q (prodCoeff W y k) →
    W.Has P (prodCoeff W (labelAll W label y) k)

end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_TapList
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_up _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Bare vertical taps as views. -/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.TapList

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis

variable {X Y Z : Type}

def pull (f : Y → X) : TapList X →+ TapList Y :=
  Multiset.mapAddMonoidHom fun t => { t with f := t.f ∘ f }

@[simp] theorem pull_ask (f : Y → X) (g : X → Z) (h : ℝ) :
    (ask g h).pull f = ask (g ∘ f) h := by simp [pull, ask]

def shift (a : ℝ) : TapList X →+ TapList X :=
  Multiset.mapAddMonoidHom fun t => { t with h := t.h + a }

@[simp] theorem shift_ask (a : ℝ) (f : X → Y) (h : ℝ) :
    (ask f h).shift a = ask f (h+a) := by simp [shift, ask]

/-- Raise all taps by a constant, and include a full tap at that height. -/
def raise (t : TapList X) (a : ℝ) : TapList X := ask id a + t.shift a

def view (t : TapList X) : View Plane X :=
  (t.map fun b => View.copy (up b.h) b.f).sup

@[simp] theorem view_zero : (0 : TapList X).view = ⊥ := by simp [view]

@[simp] theorem view_add (s t : TapList X) :
    (s+t).view = s.view ⊔ t.view := by simp [view]

@[simp] theorem view_ask (f : X → Y) (h : ℝ) :
    (ask f h).view = View.copy (up h) f := by simp [view, ask]

end OAI.NumberTheory.Beal.WindowPrice.TapList
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_PowerSensors
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sending the multiplexed windows

This file defines the power sensors, i.e. the `Rig` including the signal
and noise coefficients, and the weights for the formal variables.

-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor NumberField
open scoped Classical

variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)

/-- The sector for each sensor. -/
def sector (i : D) : Sector := (P.win i).cut.I

/-- Pieces of the sector. -/
abbrev Piece (i : D) : Type := ↥(P.win i).cut.parts

/-- One signal and one noise per piece (signal shared across pieces), in
each slot (including terminal). -/
abbrev Term (i : D) : Type := Fin (N+1) × Option (P.Piece i)

/-- Noise variables, across all sensors. -/
abbrev Noise : Type := Σ i : D, Fin (N+1) × P.Piece i

/-- Assignments. `b` is the scale for seeds. -/
abbrev Assign (b : ℝ) : Type := (J → X) × (P.Noise → Seed b)

/-- Tap height for the noise symbol. -/
def level (h T : ℝ) (u : P.Noise) : ℝ :=
  let i := u.1
  let j := u.2.1
  let a := u.2.2
  if a.val = (P.win i).cut.J then
    (P.start i - j.val) * (h*T) + Fin.lastCases 0 (P.top i) j
  else ((N:ℝ) - j.val) * (h*T)

/-- Isolate a common factor of this score (valuation times zoom). -/
def floorScore (h T : ℝ) (i : D) : ℝ :=
  height h T * (P.base i).lo

/-- Score increment in a slot before the bounded perturbations. -/
def coeffScore (h T : ℝ) (i : D) (j : Fin (N+1)) : ℝ :=
  (bandAt (P.base i) j.val).lo / (1 - ratio (P.base i)) * (h*T)

/-- Full scores. Shift `δ` controls window tops; `β` controls baseline correction. -/
def score (h T : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) : ℝ :=
  P.floorScore h T i + (P.coeffScore h T i t.1 + β i t.1 - if t.2.isSome then 0 else δ i)

/-- Signal, disabled in a blank comparison. -/
def carrier (live : Bool) (i : D) (j : Fin (N+1)) (x : J → X) : 𝓞 K :=
  if live then Fin.lastCases 0 (fun k => (P.win i).x (x (P.page i k))) j else 0

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (e : K →+* F)

/-- Coefficient of a term over the algebraic closure. -/
def coefficient (live : Bool) (b : ℝ) (i : D) (t : P.Term i) (x : P.Assign b) : F :=
  match t.2 with
  | none => e (P.carrier live i t.1 x.1)
  | some a => e (P.win i).d * Seed.value F (x.2 ⟨i, t.1, a⟩)

section Rig

variable [Fintype J] [Fintype D]

def rigEnv (b : ℝ) : Env (P.Assign b) :=
  (Env.pi (fun _ => A)).prod (Env.pi (fun u => Env.atom u.2.2.val (Seed b)))

/-- Taps for shifted sheets and noise symbols, plus base at zero. -/
def rigTap (h T : ℝ) (live : Bool) (b : ℝ) : TapList (P.Assign b) :=
  TapList.ask id 0 +
    ((∑ s, ((if live then P.tap s else 0).raise (P.off s * (h*T))).pull (fun x => x.1 s)) +
     (∑ u, TapList.ask (fun x => x.2 u) (P.level h T u)))

/-- Realize as raw sensors; sites scaled by `h`; large parameter `T`; `live`
toggles the sheets' taps and signals; `b` determines seed alphabets. -/
def rig (h T : ℝ) (live : Bool) (b : ℝ) : PowerPrice.Rig F (P.Assign b) P.Term where
  env := P.rigEnv b
  tap := (P.rigTap h T live b).view
  top _ := height h T
  coeff := P.coefficient e live b
  tap_zero := by
    rw [rigTap, TapList.view_add, TapList.view_ask, up_zero]
    exact fun _ _ h => h.1 rfl
  integral := by
    have he (x : 𝓞 K) : IsIntegral ℤ (e (x : K)) := x.prop.map e.toIntAlgHom
    rintro i ⟨j, _|a⟩ x
    · exact he _
    · exact (he _).mul (Seed.value_integral ..)

end Rig

open Filter Topology

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Baseline
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The baseline for sensor prices (). -/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor MeasureTheory OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)

def curve (h T : ℝ) (γ : Fin (N+1) → ℝ) (i : D) (a : P.Piece i) : Curve N where
  H := height h T
  Q := P.floorScore h T i
  level j := P.level h T ⟨i,j,a⟩
  slope j := P.coeffScore h T i j + γ j

variable [Fintype J] [Fintype D] [Finite X]

/-- Stage baseline. Depends on seed parameter and radial measures. -/
def baseCost (h T b : ℝ) (μ : Sector → Measure ℝ) : ℝ :=
  (∑ s, A.drift (up (P.off s * (h*T)))) +
  (∑ u : P.Noise, (Env.atom u.2.2.val (Seed b)).drift (up (P.level h T u))) +
  ∑ i, ∑ a, ∫ r, (P.curve h T 0 i a).resid r ∂(μ a.val)

variable [NumberField K] {v : FinPlace K} {κ : ℝ}

/-- Baseline, possibly unbounded through zoom. -/
def baseline (h T : ℝ) (L : ScaledModel v κ) (b : L.I → ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => P.baseCost h T (b k) (fun I => (L.lab k).μ I (L.b k))

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Formula
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice

open Cone OAI.NumberTheory.Transcendence.Arith Asymptotic Sensor Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)

namespace Mux

/-- The amount subtracted from (baseline plus protocol price). Per
sensor this is proportional to the slope plus a geometrically weighted average. -/
def correction (v : FinPlace K) (κ : ℝ) (β : D → Fin (N+1) → ℝ) : ℝ :=
  ∑ i, P.weight i * ((∑ j, prob (P.base i) j * β i j) + (P.win i).slope v κ)

def raw {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} (h T : ℝ) (live : Bool)
    (L : ScaledModel v κ) (b : L.I → ℝ) (e : K →+* F) (σ : F →+* L.B)
    (z : L.I → ∀ i, P.Term i → L.B) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => (P.rig e h T live (b k)).cost (L.lab k).toPriceAt σ (z k)

/-- Compute the raw cost to within ε for all sufficiently large T,
uniformly in the laboratory.

The seed parameter `b` need only agree with the zoom up to a
positive factor. `z` gives the sensor variables; any realizations at the
specified valuations will do.
-/
def Formula : Prop :=
  ∀ (v : FinPlace K) (κ : ℝ) {h : ℝ}, 0 < h →
    ∀ (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) {ε : ℝ}, 0 < ε →
      ∀ᶠ T in atTop, ∀ (live : Bool)
        (L : ScaledModel v κ) (b : L.I → ℝ), (∃ g > 0, ∀ k, L.b k = g * b k) →
        ∀ {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
          (e : K →+* F) (σ : F →+* L.B), σ.comp e = L.emb →
          ∀ (z : L.I → ∀ i, P.Term i → L.B),
            (∀ k i t, (L.lab k).av (z k i t) = Real.exp (-(P.score h T δ β i t / L.b k))) →
              |P.raw h T live L b e σ z - P.baseline h T L b -
                const L.u ((if live then P.cost L δ else 0) - P.correction v κ β)| ≤
                const L.u ε

/-- Uniform bound on protocol price. -/
def Bounded : Prop :=
  ∀ (v : FinPlace K) (κ : ℝ) (δ : D → ℝ), ∃ M : ℝ, ∀ L : ScaledModel v κ, |P.cost L δ| ≤ M

end Mux

def SensorFormula : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N),
    P.Formula ∧ P.Bounded

end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Bracket
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bracket estimate (internal interface)

 Here `T` remains finite. Our proof splits
into the bracket estimate and analytic estimates on profiles as
`T → ∞`.
-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor OAI.NumberTheory.Transcendence.Arith MeasureTheory Profile Asymptotic
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ}

def core (P : Mux K A J D N) (i : D) : P.Piece i := ⟨_, (P.win i).cut.mem_parts⟩

structure Schedule (P : Mux K A J D N) (v : FinPlace K) (κ : ℝ) where
  h : ℝ
  pos : 0 < h
  δ : D → ℝ
  β : D → Fin (N+1) → ℝ

namespace Schedule

variable {P : Mux K A J D N} {v : FinPlace K} {κ : ℝ} (S : Schedule P v κ)

def γ (i : D) (j : Fin (N+1)) := S.β i j + (P.win i).slope v κ

def η (i : D) (j : Fin N) := S.β i j.castSucc - S.δ i

def target (i : D) (j : Fin N) :=
  (P.band i j).lid 0 (P.top i j) (S.δ i + (P.win i).slope v κ)

variable (T : ℝ)

def raiseBy (s : J) := P.off s * (S.h*T)

def port (i : D) : Port N where
  level j := (P.start i - j.val) * (S.h*T)
  slope j := P.coeffScore S.h T i j.castSucc + S.η i j

abbrev curve (i : D) (a : P.Piece i) : Curve N := P.curve S.h T (S.γ i) i a

def depth (lower : Bool) (i : D) (j : Fin N) :=
  (S.port T i).depth (S.curve T i (P.core i)) lower j

/-- Bookkeeping conditions ensured by taking `T` sufficiently large. -/
structure OK : Prop where
  t_pos : 0 < T
  score_gt (i t) : P.floorScore S.h T i < P.score S.h T S.δ S.β i t
  curve (i a) : (S.curve T i a).Valid
  nominal (i a) : (P.curve S.h T 0 i a).Valid
  port (i) : (S.port T i).Valid
  window (lower i j) : Window 0 (S.depth T lower i j)
  exterior (i j) {a} : a ≠ P.core i → ∀ r, 0 < r →
    (S.curve T i a).cap r ≤ (S.port T i).line j r

def slotErr (lower : Bool) (i : D) (j : Fin N) : ℝ :=
  (P.win i).cut.J.mass * ∫ r, |S.depth T lower i j r - S.target i j r| ∂logHaar

variable [Fintype D] [Fintype J]

def error (lower : Bool) : ℝ :=
  ∑ _s : J, ∑ i, ∑ j, S.slotErr T lower i j

/-- A concrete sensor realization. -/
structure Run (L : ScaledModel v κ) where
  ok : S.OK T
  live : Bool
  b : L.I → ℝ
  scale : ∃ g > 0, ∀ k, L.b k = g * b k
  F : Type
  [field : Field F]
  [charZero : CharZero F]
  [isAlgClosed : IsAlgClosed F]
  e : K →+* F
  σ : F →+* L.B
  emb : σ.comp e = L.emb
  z : L.I → ∀ i, P.Term i → L.B
  av (k i t) : (L.lab k).av (z k i t) = Real.exp (-(P.score S.h T S.δ S.β i t / L.b k))

attribute [instance] Run.field Run.charZero Run.isAlgClosed

namespace Run

variable {S T} {L : ScaledModel v κ} (R : S.Run T L)
  [Finite X] [Nonempty X]

def raw : Asymptotic L.u := P.raw S.h T R.live L R.b R.e R.σ R.z

def protocol : ℝ := if R.live then P.cost L S.δ else 0

/-- Like the baseline, but with actual rather than nominal residual. -/
def backing : Asymptotic L.u :=
  Asymptotic.mk L.u fun k =>
    (∑ s, A.drift (up (S.raiseBy T s))) +
    (∑ u : P.Noise, (Env.atom u.2.2.val (Seed (R.b k))).drift (up (P.level S.h T u))) +
    ∑ i, ∑ a, ∫ r, (S.curve T i a).resid r ∂((L.lab k).μ a.val (L.b k))

/-- Bracket the raw cost using slot errors. -/
def Bracket : Prop :=
  R.raw - R.backing - const L.u R.protocol ∈
    Set.Icc (-const L.u (S.error T true)) (const L.u (S.error T false))

end Run

end Schedule

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Readings
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Readings for the sensor argument

We work in a concrete run of the sensor rig at zoom. The actual
transcript will consist of a *base* (the rig taps) and one reading
per sensor through the full profile (of that sensor's power leg).
Here we write this reading in sector pieces; it hears through the
focused profile on each piece. We also introduce readings on
individual inputs through other profiles, for comparison.

-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

/-! ## Conventions -/

/-- Assignments of all noise variables. -/
abbrev Random (k : L.ι) := P.Noise → Seed (R.b k.1)

/-- Assignments of all variables. -/
abbrev Data (k : L.ι) := (J → X) × R.Random k

abbrev onPage (_R : S.Run T L) (_ : L.ι) := A

abbrev atom (u : P.Noise) (k : L.ι) : Env (Seed (R.b k.1)) :=
  Env.atom u.2.2.val _

abbrev pageEnv [Fintype J] (k : L.ι) : Env (J → X) :=
  Env.pi fun _ => R.onPage k

abbrev seedEnv [Fintype D] (k : L.ι) : Env (R.Random k) :=
  Env.pi fun u => R.atom u k

abbrev env [Fintype D] [Fintype J] (k : L.ι) : Env (R.Data k) :=
  (R.pageEnv k).prod (R.seedEnv k)

/-- The focus for a piece. -/
abbrev focus (P : Mux K A J D N) (i : D) (a : P.Piece i) : Cut :=
  ⟨(P.win i).cut.I, a, (P.win i).cut.partition_parts.le a.property⟩

/-! ## The sum to be transmitted -/

/-- Factor divided out of each sensor polynomial. -/
def gauge (_R : S.Run T L) (i : D) (k : L.I) : L.B :=
  (L.lab k).lab.scl (P.floorScore S.h T i / L.b k)

def phase (i : D) (t : P.Term i) (k : L.I) : L.B :=
  R.z k i t / R.gauge i k

def sigCoeff (i : D) (j : Fin N) (k : L.ι) : L.R k :=
  L.red k (R.phase i (j.castSucc, none) k.1)

/-- Signal on one page. -/
def sig (i : D) (k : L.ι) (x : X) : L.R k :=
  if R.live then L.glob k ((P.win i).x x) else 0

def noiseCoeff (i : D) (j : Fin (N+1)) (a : P.Piece i) (k : L.ι) : L.R k :=
  L.red k (R.phase i (j, some a) k.1) * L.glob k (P.win i).d

/-- Noise from one letter. -/
def noise (k : L.ι) (x : Seed (R.b k.1)) : L.R k :=
  L.red k (R.σ (Seed.value R.F x))

def sigMix (i : D) (k : L.ι) (x : J → X) : L.R k :=
  ∑ j, R.sigCoeff i j k * R.sig i k (x (P.page i j))

def noiseMix (i : D) (a : P.Piece i) (k : L.ι) (x : R.Random k) : L.R k :=
  ∑ j, R.noiseCoeff i j a k * R.noise k (x ⟨i,j,a⟩)

def mix (i : D) (k : L.ι) (x : R.Data k) : L.R k :=
  R.sigMix i k x.1 + ∑ a, R.noiseMix i a k x.2

/-! ## Pages -/

variable [Finite X] [Nonempty X] [Fintype D] [Fintype J]

def bare (s : J) : Read L.series R.onPage :=
  (if R.live then P.tap s else 0).read L.series A

/-- Collection on a page, before raising. -/
def pageRead (f : D → Fin N → ℝ → ℝ) (s : J) : Read L.series R.onPage :=
  R.bare s ⊔
    Finset.univ.sup (fun i => Finset.univ.sup (fun j =>
      if P.page i j = s then (L.view (P.win i).cut .id 0 (f i j)).read (R.sig i)
      else ⊥))

/-- Shifted bare readings. -/
def pageBase : Read L.series R.pageEnv :=
  Read.pi fun s => (R.bare s).raise (S.raiseBy T s)

/-- Pages to bracket. -/
def pages (lower : Bool) : Read L.series R.pageEnv :=
  Read.pi fun s => (R.pageRead (S.depth T lower) s).raise (S.raiseBy T s)

/-! ## Noise readings -/

/-- Profile heard on a particular noise input when requesting a given output profile. -/
def ear (_R : S.Run T L) (u : P.Noise) (f : ℝ → ℝ) :=
  listen (P.level S.h T u) ((S.curve T u.1 u.2.2).slope u.2.1) f

def noiseRead (u : P.Noise) (f : ℝ → ℝ) : Read L.series (R.atom u) :=
  (L.win u.2.2.val .id 0 (R.ear u f)).read R.noise

def noiseBase : Read L.series R.seedEnv :=
  Read.pi fun u => (Read.raise ⊥ (P.level S.h T u) : Read L.series (R.atom u))

def noises (f : P.Noise → ℝ → ℝ) : Read L.series R.seedEnv :=
  Read.pi fun u => (R.noiseRead u (f u)).raise (P.level S.h T u)

def extraMode (_R : S.Run T L) (u : P.Noise) : ℝ → ℝ :=
  (S.curve T u.1 u.2.2).comp u.2.1

def winMode (_R : S.Run T L) (u : P.Noise) : ℝ → ℝ :=
  (S.curve T u.1 u.2.2).full

/-! ## Combined readings -/

def base : Read L.series R.env :=
  R.pageBase.prod R.noiseBase

/-- One sensor, sending the given profiles. -/
def send (i : D) (f : P.Piece i → ℝ → ℝ) : Read L.series R.env :=
  Finset.univ.sup (fun a => (L.view (focus P i a) .id 0 (f a)).read (R.mix i))

def transcript (f : ∀ i, P.Piece i → ℝ → ℝ) : Read L.series R.env :=
  R.base ⊔ Finset.univ.sup fun i => R.send i (f i)

def full (_R : S.Run T L) (i : D) (a : P.Piece i) : ℝ → ℝ :=
  (S.curve T i a).full

def cap (_R : S.Run T L) (i : D) (a : P.Piece i) : ℝ → ℝ :=
  (S.curve T i a).cap

/-- Full transcript plus complementary readings (excluding the paying pieces). -/
def padded : Read L.series R.env :=
  R.transcript R.full ⊔ (R.noises R.extraMode).right R.pageEnv

/-- Side information on pages: the full profile on the signal mix. -/
def side : Read L.series R.pageEnv :=
  Finset.univ.sup (fun i => Finset.univ.sup fun a =>
    (L.view (focus P i a) .id 0 (R.full i a)).read (R.sigMix i))

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Phase
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Valuations, typing, level bounds. -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable (i : D) (t : P.Term i) (k : L.I)

def gap (_R : S.Run T L) (i : D) (t : P.Term i) :=
  P.score S.h T S.δ S.β i t - P.floorScore S.h T i

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_BaseReading
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Realizing the base reading by the taps in the rig. -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.TapList

open Cone ProbeCalculus

variable {X : Type} [Finite X] (M : PriceModel)

def body : TapList X →+ Body M X where
  toFun b := Body.view M b.view
  map_zero' := by simp
  map_add' _ _ := by rw [view_add, Body.view_sup]

end OAI.NumberTheory.Beal.WindowPrice.TapList

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable [Fintype J] [Fintype D]

abbrev hardware (k : L.I) := P.rig R.e S.h T R.live (R.b k)

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Regions
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Limiting regions for noise

 The parameters ensure that the
`lead` (leading coefficient of the noise lines) is minimized in slot
`j` on the corresponding band, with the terminal slot taking the tail.
-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor

open MeasureTheory Profile Set

variable (B : Band)

/-- Slope per unit large step. -/
def rate (n : ℕ) : ℝ := (bandAt B n).lo / (1 - ratio B)

/-- Varying part of the leading coefficient of the costs. -/
def lead (n : ℕ) (r : ℝ) : ℝ := rate B n / r - n

variable {N : ℕ}

/-- Region of activity (up to endpoints). -/
def region (j : Fin (N+1)) : Set ℝ :=
  if j = Fin.last N then Ici (bandAt B j.val).lo else (bandAt B j.val : Set ℝ)

variable {B}

variable (B)

structure Winner (j : Fin (N+1)) (r : ℝ) : Prop where
  gt : B.lo < r
  mem : r ∈ region B j
  lt {k : Fin (N+1)} : k ≠ j → lead B j.val r < lead B k.val r

end OAI.NumberTheory.Beal.Sensor
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Trajectory
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sensor parameters as spacing grows

 Here we give analytic facts for the
profiles of one sensor piece (cf. the `Curve` and `Port` records),
parametrized along a trajectory over `T → ∞`.
-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor

open Filter

/-- Parameters held fixed along a trajectory. -/
structure Trajectory (N : ℕ) where
  B : Band
  h : ℝ
  pos : 0 < h
  off : ℝ
  large : (N : ℝ) ≤ off
  top : Fin (N+1) → ℝ
  last : top (Fin.last N) = 0

namespace Trajectory

variable {N : ℕ} (z : Trajectory N)

/-- Noise curve on one sector piece. -/
def curve (γ : Fin (N+1) → ℝ) (T : ℝ) : Curve N where
  H := z.h*T^2
  Q := z.h*T^2 * z.B.lo
  level j := (z.off - j.val) * (z.h*T) + z.top j
  slope j := rate z.B j.val * (z.h*T) + γ j

/-- Signal parameters (common across pieces). -/
def port (d : ℝ) (σ : Fin N → ℝ) (T : ℝ) : Port N where
  level j := (d - j.val) * (z.h*T)
  slope j := rate z.B j.val * (z.h*T) + σ j

end Trajectory

end OAI.NumberTheory.Beal.Sensor
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Depth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signal depths converge on the designated piece

 The noise channels lead precisely to the
target windows in the limit. On exterior pieces the channels require no
signal depth.
-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor.Trajectory

open MeasureTheory Set Profile Filter Topology

variable {N : ℕ} (z : Trajectory N)
  (γ : Fin (N+1) → ℝ) (σ : Fin N → ℝ) (lower : Bool) (j : Fin N)

/-- Depth on the designated piece. -/
abbrev sent (T : ℝ) : ℝ → ℝ := (z.port z.off σ T).depth (z.curve γ T) lower j

/-- Target depth there. -/
abbrev target : ℝ → ℝ :=
  (bandAt z.B j.val).lid 0 (z.top j.castSucc) (γ j.castSucc - σ j)

end OAI.NumberTheory.Beal.Sensor.Trajectory
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Reduction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Residual capacity correction

 The reduction in residual capacity has
limiting value governed by the truncated geometric law. Key for the
multiplexed sensor fee.

The integrals in this file are of a *difference* (no single residual
need be integrable for the limiting measure).
-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor.Trajectory

open MeasureTheory Set Profile Filter Topology

variable {N : ℕ} (z : Trajectory N) (γ : Fin (N+1) → ℝ)

/-- Reduction of the residual when we turn on the slope perturbation. -/
@[expose] def reduction (T r : ℝ) : ℝ :=
  (z.curve 0 T).resid r - (z.curve γ T).resid r

end OAI.NumberTheory.Beal.Sensor.Trajectory
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_FormulaLimit
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taking the large-spacing limit

 We finish the sensor formula, given the
bracket estimate.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor OAI.NumberTheory.Transcendence.Arith MeasureTheory Profile Asymptotic Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}

namespace Schedule

variable {v : FinPlace K} {κ : ℝ} (S : Schedule P v κ)

def path (i : D) (a : P.Piece i) : Trajectory N where
  B := P.base i
  h := S.h
  pos := S.pos
  off := if a.val = (P.win i).cut.J then P.start i else N
  large := by split; exact (P.start_gt i).le; exact le_rfl
  top j := if a.val = (P.win i).cut.J then Fin.lastCases 0 (P.top i) j else 0
  last := by simp

variable [Fintype D]

/-- Exact residual reduction, across sensors and pieces. -/
def adjustment (T : ℝ) : ℝ :=
  ∑ i, ∑ a : P.Piece i, a.val.mass *
    ∫ r, (S.path i a).reduction (S.γ i) T r ∂logHaar

end Schedule

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Lift
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Lifting the sensor mix. -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open NumberField

/-! ## Reductions at one stage -/

/-! ## Sensor polynomials -/

variable [Fintype J] [Fintype D]

def sensed (i : D) (m : L.I) : P.Assign (R.b m) → L.B :=
  (R.hardware m).signal R.σ (R.z m) i

def lifted (i : D) (k : L.ι) : R.Data k → L.B :=
  (R.hardware k.1).signal R.σ (fun j t => R.phase j t k.1) i

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Toll
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Capacities used in the cost proof. -/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor

open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile Asymptotic MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) {f g : ℝ → ℝ}

/-- Space taken up by a scalar profile. -/
def toll (I : Sector) (f : ℝ → ℝ) : Asymptotic L.U :=
  Asymptotic.mk L.U fun k => ∫ r, f r ∂(L.lab k.1).μ I (L.b k.1)

end OAI.NumberTheory.Beal.Sensor
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_NoiseCost
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Accounting for noise and residual costs. -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable [Fintype D]

/-- Noise capacities (relative to seed floors). -/
def space (f : P.Noise → ℝ → ℝ) :=
  ∑ u : P.Noise, toll L u.2.2.val (R.ear u (f u))

/-- Residual space, total. -/
def excess (_R : S.Run T L) :=
  ∑ i, ∑ a : P.Piece i, toll L a.val (S.curve T i a).resid

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Signals
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Relating page readings to hearing the combined signal through the cap. -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open World

/-! ## Pages -/

section

variable (W : World L.series)

def sIn (x : W.Val (fun _ => J → X)) (i : D) (j : Fin N) : W.Val L.R :=
  fun k w => R.sig i k (x k w (P.page i j))

def sOut (x : W.Val (fun _ => J → X)) (i : D) (j : Fin N) : W.Val L.R :=
  fun k w => R.sigCoeff i j k * R.sIn W x i j k w

def sMix (x : W.Val (fun _ => J → X)) (i : D) : W.Val L.R :=
  fun k w => R.sigMix i k (x k w)

variable {W} {x : W.Val (fun _ => J → X)}

variable [Finite X] [Nonempty X] [Fintype J]

variable [Profiles]

def channel (_R : S.Run T L) (lower : Bool) (i : D) (j : Fin N) : ℝ → ℝ :=
  (S.port T i).channel (S.curve T i (P.core i)) lower j

end

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Noises
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Noise readings and recovery. -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open World

variable (W : World L.series)

def nIn (x : W.Val R.Random) (u : P.Noise) : W.Val L.R :=
  fun k w => R.noise k (x k w u)

def nOut (x : W.Val R.Random) (i : D) (a : P.Piece i) (j : Fin (N+1)) : W.Val L.R :=
  fun k w => R.noiseCoeff i j a k * R.nIn W x ⟨i,j,a⟩ k w

def nBlock (x : W.Val R.Random) (i : D) (a : P.Piece i) : W.Val L.R :=
  fun k w => R.noiseMix i a k (x k w)

def nMix (x : W.Val R.Random) (i : D) : W.Val L.R :=
  ∑ a, R.nBlock W x i a

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_PageCost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Accounting for pages in the sensor transmission. -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open MeasureTheory

variable [Finite X] [Nonempty X] [Fintype D]

variable [Fintype J]

/-- Page floor cost. -/
def pageBill (_R : S.Run T L) :=
  ∑ s, const L.U (A.drift (up (S.raiseBy T s)))

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Send
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Identification of the full transcript with the sensor rig. -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable [Profiles]

def signalBody (i : D) (k : L.ι) : Body (L.series.lab k) (R.Data k) :=
  (Leg.power (L.series.lab k) (R.sensed i k.1)).atSite (up (height S.h T))

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Comparison
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Spectral Calibration NumberField Real OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

/-- Off the distinguished set there is no contribution to the spectral bound,
and no ramification. -/
structure Covers (s : Input K) (small : Finset (FinPlace K)) : Prop where
  flag (v) : v ∉ small → (s.flag v).Null
  delta (v) : v ∉ small → s.δ v = 0
  disc (v) : v ∉ small → v.abv (discr K) = 1

/-- Fixed setup for small-place estimates. -/
structure Scene (s : Input K) where
  small : Finset (FinPlace K)
  covers : Covers s small
  t : ℝ
  U : ℝ
  width_lt : s.band.width < t
  t_lt : t < U
  flag_lt (v) : (s.flag v).w / 2 < t
  flag_add_lt (v) : t + (s.flag v).w / 2 < U
  /-- Shallow marker depth -/
  low : ℝ
  low_pos : 0 < low
  /-- Local balancing correction -/
  loss : FinPlace K → ℝ
  /-- Required modulus -/
  M : ℕ
  M_pos : 0 < M

variable {s : Input K}

def Scene.gain (z : Scene s) (v : FinPlace K) : ℝ :=
  Module.finrank ℚ K *
    (2 * s.band.len * z.t + (s.flag v).psi s.band + 2 * s.band.width * s.δ v) -
    2 * s.band.width * log (v.abv (discr K)) -
    4 * z.loss v

variable {q : ℕ} {A : Type}

/-- Conditions on a snapshot to record comparisons. -/
structure Ready (z : Scene s) (S : State s q A) (m : ℕ) (H : ℝ) : Prop where
  q_pos : 0 < q
  m_pos : 0 < m
  dvd : z.M ∣ m
  basal (x : A) : 0 ≤ S.d x
  top (x : A) : 4 * (S.d x + z.U) ≤ S.top
  ceil (x : A) : S.d x + z.U ≤ H
  len (x : A) (a : Slot K) : a ∈ S.old x → a.band.len = s.band.len
  low_le : z.low ≤ S.top
  far_le : 2 / s.band.lo ≤ S.top

variable [Fintype A]

/-- Either marker budget or a slight overestimate, allowing the band enlargement. -/
def capAt (S : State s q A) (l : ℝ) : ℝ :=
  2 * (s.band.len + 3 * S.P.angle.η) * l *
    (Fintype.card (Letter s.m) * S.h + Module.finrank ℚ K)

def shallow (S : State s q A) (l : ℝ) : Test K S.P.env :=
  S.marks.scale (l / S.top)

/-- Exact comparison record on a snapshot. -/
structure Record (z : Scene s) (S : State s q A) (m : ℕ) (H : ℝ)
    (C : TestPrice K) (W : FinPlace K → TestPrice K) : Prop where
  neutral (F : Finset (FinPlace K)) : Disjoint z.small F →
    (∑ v ∈ z.small, v.place.weight * (S.cost C (S.pureTest z.U z.t) -
        S.cost (W v) (S.flagTest z.U z.t v))) +
      (∑ v ∈ F, v.place.weight * (S.cost C (S.pureTest z.U z.t) -
        S.cost (W v) (S.pureTest z.U z.t))) ≤
    S.cost C (S.pureTest z.U (z.t - s.band.width)) -
      S.cost C (S.pureTest z.U z.t) + S.κ * S.marks.fee / S.denom
  archive (v) :
    S.cost (W v) S.archive ≤ S.cost C S.archive
  archivePlus (v : FinPlace K) :
    v.place.weight * (S.cost C (S.archivePlus m H) -
      S.cost (W v) (S.archivePlus m H)) ≤ S.κ * S.oldMarks.fee / S.denom
  recession (v) (T : Test K S.P.env) : T.Taps → ∀ l : ℝ, 0 ≤ l → l ≤ S.top →
    S.cost (W v) (S.marks + T) ≤ S.cost (W v) (shallow S l) +
      (1 - l / S.top) * S.cost C (S.marks + T) + (l / S.top) * S.cost C T
  near (v) : v ∈ z.small →
    S.cost (W v) (shallow S z.low) ≤ capAt S z.low - 4 * z.loss v
  far (v) : v ∉ z.small →
    S.cost (W v) (shallow S (Echo.depth s.band v.resPrime)) ≤
      capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime
  exchange (v) : v ∈ z.small →
    S.cost (W v) (S.flagTest z.U z.t v) +
      S.cost (W v) (S.archivePlus m H) - S.resCost .idle m H + z.gain v ≤
    S.cost (W v) (S.mixTest z.U z.t v) + S.cost (W v) S.archive

/-- Ability to record the comparisons, for suitable setup. -/
def Source (s : Input K) (C : TestPrice K) : Prop :=
  ∃ z : Scene s,
    ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A] (S : State s q A) (m : ℕ) (H : ℝ),
      Ready z S m H → ∃ W, Record z S m H C W

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_CostBounds
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Real-valued cost increments, for ease of adding up deterministic bounds.
See `OAI.NumberTheory.Beal.WindowPrice.Standard`.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open ProbeCalculus WindowPrice Cone Filter Profile

section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}

def Afford (R B : Read L A) (d : ℝ) : Prop :=
  R.UB B (Asymptotic.const u d)

end

open NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WeightedSum
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Finset version of product formula helper `total_resPrime`.
Cf. also `OAI.NumberTheory.Beal.NeutralSubstitution.LocalBoxes` for analogous gauge lemmas.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Weighted
open Function OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem finite_preimage (s : Finset Nat.Primes) :
    {v : FinPlace K | v.resPrime ∈ s}.Finite :=
  -- as in Neutral.LocalBoxes
  s.finite_toSet.preimage' fun p _ =>
    (FinPlace.finite_resPrime K p.val).subset fun _ h => congrArg Subtype.val h

variable (K) in
/-- Finite places over s. -/
def overPrimes (s : Finset Nat.Primes) : Finset (FinPlace K) :=
  (finite_preimage s).toFinset

@[simp] theorem mem_overPrimes {s : Finset Nat.Primes} {v : FinPlace K} :
    v ∈ overPrimes K s ↔ v.resPrime ∈ s :=
  Set.Finite.mem_toFinset _

end OAI.NumberTheory.Beal.Weighted
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Discriminant
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Spectral Calibration Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith Filter

variable {K : Type} [Field K] [NumberField K] {s : Input K}

variable {z : Scene s} {q : ℕ} {A : Type} {S : State s q A} {m : ℕ} {H : ℝ}

variable (s)

/-- Local contribution to target spectral inequality. -/
def summand (v : FinPlace K) : ℝ :=
  (s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v

/-- Charged contribution. -/
def charge (v : FinPlace K) : ℝ :=
  Module.finrank ℚ K * summand s v -
    2 * s.band.width * log (v.abv (discr K))

def targetL : ℝ :=
  Module.finrank ℚ K * wsum (summand s) +
    2 * s.band.width * (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)

def targetR : ℝ :=
  Module.finrank ℚ K * (s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)) +
    2 * s.band.width * (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Setup
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral Cone ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter

variable {K : Type} [Field K] [NumberField K] (s : Input K)

def LeafReady (v : FinPlace K) (l loss : ℝ) : Prop :=
  ∀ {κ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
    Nonempty (L.LeafPack hk s I l loss)

def HasOverlap (v : FinPlace K) (t U loss : ℝ) (M : ℕ) : Prop :=
  ∀ {κ} (L : ScaledModel v κ) (hk : 0 < κ)
    (m : ℕ) [NeZero m] (_ : M ∣ m) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
    Nonempty (L.FlagOverlap hk s c d t U loss m)

structure Prepared {s : Input K} (z : Scene s) : Prop where
  leaf (v) : v ∈ z.small → LeafReady s v z.low (z.loss v)
  flagOverlap (v) : v ∈ z.small → HasOverlap s v z.t z.U (z.loss v) z.M

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Local
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

open Matrix

variable {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

def Tapped (W : World L.series) (c : Cut) (d : ℝ) (m : ℕ) {J : Type}
    (x : W.Val (fun _ => J → 𝓞 K)) : Prop :=
  ∀ i, W.HasTapMod c d m (fun n w => x n w i)

def Flagged (W : World L.series) (z : Scene s) (c : Cut) (d : ℝ)
    (x : W.Val (fun _ => Coord s.m → 𝓞 K)) : Prop :=
  ∀ i, W.HasTapMod c (d + flagH s z.U z.t v i) 0
    (fun n w => (cipherFlag s v *ᵥ x n w) i)

variable {z : Scene s} {c : Cut} {d : ℝ} {m : ℕ}

variable {J : Type}

/-- Coordinatewise reduction. -/
def residue (m : ℕ) : (J → 𝓞 K) →+ (J → ModO K m) where
  toFun x i := modO m (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Evaluation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Eval

variable {L : ScaledModel v S.κ} {W : World L.series}
  {x y : W.Val (fun _ => S.P.Assign)}
  {z : Scene s} {m : ℕ} {H : ℝ}

def X (W : World L.series) (j : A × Fin q) (x : W.Val (fun _ => S.P.Assign)) :
    W.Val (fun _ => Coord s.m → 𝓞 K) := fun n w => S.X j (x n w)

def Z (W : World L.series) (j : A × Fin q) (x : W.Val (fun _ => S.P.Assign)) :
    W.Val (fun _ => Coord s.m → 𝓞 K) := fun n w => S.Z j (x n w)

open Calibration.State (archive flagTest mixTest)

end Eval
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Reserve
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Eval
open Real

variable {L : ScaledModel v S.κ} {W : World L.series}
  {x y : W.Val (fun _ => S.P.Assign)}
  {z : Scene s} {m : ℕ} [NeZero m] {H : ℝ}

/-- Probe on reduced coordinate tuples, on the middle sector. -/
abbrev Middle (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  Probe L.series S.P.angle.mid (fun _ => Coord s.m → ModO K m)

def peek (Q : Middle L m) (f : S.P.Assign → Coord s.m → 𝓞 K) :
    Read L.series (fun _ => S.P.env) :=
  (Q.focus S.P.angle.all 0).read (fun _ x => residue m (f x))

def allowance (S : State s q A) (m : ℕ) (d H : ℝ) :=
  ∑ _ : Coord s.m,
    S.P.angle.ω * ((H - d) * (Module.finrank ℚ K * log m))

abbrev Doors (z : Scene s) (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  ∀ j : A × Fin q, L.FlagOverlap S.κ_pos s S.P.angle.cut (S.d j.1) z.t z.U (z.loss v) m

variable (P : Doors z L m)

/-- Archive plus overlap probes on Z. -/
def reserveReading : Read L.series (fun _ => S.P.env) :=
  S.archive.read L ⊔ Finset.univ.sup fun j => peek (P j).probe (S.Z j)

end Eval
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_ShallowMarkers
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Cell

variable (L : ScaledModel v S.κ) (l : ℝ) (j : A × Fin q) (b : Bool)

/-- One leaf window. -/
def win (i : Letter s.m) (o : Slot K) : Read L.series (fun _ => S.P.env) :=
  (S.P.markerWin (j.1,i) o b j.2).read L (S.P.angle.leaf o.band) l 0

def live : Read L.series (fun _ => S.P.env) :=
  Finset.univ.sup fun τ : Gal(K/ℚ) =>
    win L l j b (.inl (.inl (s.slot τ))) ⟨τ, S.band⟩

def full : Read L.series (fun _ => S.P.env) :=
  (Finset.univ.sup fun o : S.old j.1 =>
    Finset.univ.sup fun i => win L l j b i o) ⊔ live L l j b

/-- Allowed capacity of each window after dividing by side mass. -/
def limit (S : State s q A) (l : ℝ) :=
  (s.band.len + 3 * S.P.angle.η) * l

structure Plan (d : ℝ) (coupon : Slot K → ℝ) : Prop where
  live_cost (j : A × Fin q) (b : Bool) :
    Afford (live L l j b) ⊥ (S.P.angle.ω * (Module.finrank ℚ K * limit S l - d))
  use_coupon (j : A × Fin q) (b : Bool) (o : Slot K) (hlen : o.band.len = s.band.len) :
    ∃ i, Afford (win L l j b i o) (live L l j b)
      (S.P.angle.ω * (limit S l - coupon o))

end Cell
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_TotalCost
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Calibration Spectral Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {q : ℕ} {A : Type} [Fintype A]
  (z : Scene s) (S : State s q A)

def Scene.change (v : FinPlace K) : ℝ :=
  Module.finrank ℚ K * (2 * s.band.len * z.t + (s.flag v).w * s.S v)

/-- Old-slot bill. -/
def backlog : ℝ :=
  4 * s.band.width * s.band.len * S.h

/-- Depth-proportional slack required in recession. -/
def margin (g : Rate) : ℝ :=
  6 * S.P.angle.η * (Fintype.card (Letter s.m) * S.h + Module.finrank ℚ K) +
    g.r 40000 / S.top

/-- Final fixed cost of errors, in units of ε. -/
def Scene.penalty : ℝ :=
  (2 + 4 * Module.finrank ℚ K * s.band.width) + 1 +
    ∑ v ∈ z.small, (3 * v.place.weight + 1)

/-- Bounds on error terms and net ability to pay backlog. -/
structure Balanced (g : Rate) (ε : ℝ) : Prop where
  oldFee : S.κ * S.oldMarks.fee / S.denom ≤ ε
  fee : S.κ * S.marks.fee / S.denom ≤
    4 * Module.finrank ℚ K * s.band.width *
      (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)) + ε
  low (v) : v ∈ z.small →
    margin S g * z.low - (z.low / S.top) * (z.change v + ε) ≤ ε
  solvency : ∃ P : Finset Nat.Primes, Disjoint z.small (overPrimes K P) ∧
    backlog S - ε ≤ ∑ p ∈ P, (S.rebate p - margin S g * Echo.depth s.band p)

structure Settled (g : Rate) (ε : ℝ) (m : ℕ) (C : TestPrice K)
    (W : FinPlace K → TestPrice K) : Prop where
  ready : Ready z S m (g.r 500000)
  record : Record z S m (g.r 500000) C W
  good : S.Good C z.U z.t z.small g ε m
  balanced : Balanced z S g ε

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Shape
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators

/-! ### Projecting the candidate set -/

/-! ### Auxiliary prime -/

variable {K : Type} [Field K] [NumberField K]

local notation "eK" => finrank ℚ K

section

namespace Res

variable (v : FinPlace K)

instance instField : Field (Res v) := Ideal.Quotient.field _

instance instFintype : Fintype (Res v) :=
  @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot)

def red : 𝓞 K →+* Res v := Ideal.Quotient.mk v.asIdeal

theorem red_surjective : Function.Surjective (red v) := Ideal.Quotient.mk_surjective

theorem red_eq_zero {x : 𝓞 K} : red v x = 0 ↔ x ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem

end Res

end

/-- Width at the auxiliary prime. -/
@[expose] def start (v : FinPlace K) : ℝ :=
  log (Fintype.card (Res v)) / (2 * eK)

/-! ### Candidates -/

variable {q : ℕ}

structure Candidates (v : FinPlace K) (B L W C : ℝ) (q d : ℕ) where
  X : Type
  [fin : Fintype X]
  vec : X ↪ (Fin q → 𝓞 K)
  size : L * (Fintype.card (Res v) : ℝ) ^ d ≤ Fintype.card X
  small x : Small C (vec x)
  bound x : power B (vec x) ≤ W ^ 2

attribute [instance] Candidates.fin

/-! ### Shape and existence -/

variable {v : FinPlace K} {D : ℕ}

/-- Initial leaf and pre-matrix data. -/
structure Shape (v : FinPlace K) (D q : ℕ) where
  d : ℕ
  len : q = 2 * d
  M : Matrix (Fin q) (Fin q) (𝓞 K)
  sig : (Fin d → Res v) → Fin q → 𝓞 K
  target x (i : Fin q) :
    Res.red v ((M *ᵥ sig x) i) = if h : i.val < d then x ⟨i, h⟩ else 0
  sub_dvd x i : (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i

namespace Shape

variable (S : Shape v D q)

@[expose] def leaf : Leaf K q := ⟨_, S.sig⟩

structure Bounds (B ε C : ℝ) : Prop where
  mat i : Small C (S.M i)
  signal x : Small C (S.sig x)
  power_le : 𝔼 x, power B (S.sig x) ≤ exp (start v + sphereTerm K + ε) ^ 2

end Shape

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Low
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real
open IsDedekindDomain

/-- Prime ideal factorization of the expansion step. -/
structure Low (K : Type) [Field K] [NumberField K] (D : ℕ) where
  gt : 1 < D
  ι : Type
  [fin : Fintype ι]
  v : ι → FinPlace K
  inj : Function.Injective v
  m : ι → ℕ
  pos : ∀ i, 0 < m i
  factor : Ideal.span {(D : 𝓞 K)} = ∏ i, (v i).asIdeal ^ m i

attribute [instance] Low.fin

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

namespace Low
variable (L : Low K D)

abbrev prime (i : L.ι) : Ideal (𝓞 K) := (L.v i).asIdeal
abbrev k (i : L.ι) : Type := Res (L.v i)
abbrev red (i : L.ι) : 𝓞 K →+* L.k i := Res.red (L.v i)

theorem prime_inj : Function.Injective L.prime :=
  fun _ _ h => L.inj (HeightOneSpectrum.ext h)

theorem crt (n : L.ι → ℕ) (x : L.ι → 𝓞 K) :
    ∃ y, ∀ i, y - x i ∈ L.prime i ^ n i := by
  obtain ⟨y, h⟩ := exists_forall_sub_mem_ideal (s := Finset.univ) L.prime n
    (fun i _ => (L.v i).prime) (fun _ _ _ _ => L.prime_inj.ne) (fun i => x i)
  exact ⟨y, fun _ => h _ (Finset.mem_univ _)⟩

theorem exists_uniformizer : ∃ x, ∀ i, (L.v i).intValuation x = WithZero.exp (-1) := by
  choose x hx using fun i => (L.v i).intValuation_exists_uniformizer
  obtain ⟨y, hy⟩ := L.crt (fun _ => 2) x
  refine ⟨y, fun i => ?_⟩
  rw [← hx i]
  apply Valuation.map_eq_of_sub_lt
  rw [hx i]
  exact (((L.v i).intValuation_le_pow_iff_mem _ 2).mpr (hy i)).trans_lt
    (WithZero.exp_lt_exp.mpr (by decide))

/-- Wrap multiplier. -/
def δ : 𝓞 K := L.exists_uniformizer.choose

theorem val_delta_pow (i : L.ι) (b : ℕ) :
    (L.v i).intValuation (L.δ ^ b) = WithZero.exp (-(b : ℤ)) := by
  rw [δ, map_pow, L.exists_uniformizer.choose_spec]
  simp

/-! ### Reading leading terms -/

/-- Precision for reading through place-value digit `b`. -/
def Prefix (i : L.ι) (b : ℕ) := 𝓞 K ⧸ (L.prime i ^ (b + 1))
deriving CommRing

instance instFinitePrefix (i : L.ι) (b : ℕ) : Finite (L.Prefix i b) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ (L.v i).ne_bot)

def clip (i : L.ι) (b : ℕ) : 𝓞 K →+* L.Prefix i b := Ideal.Quotient.mk _

theorem clip_zero {i : L.ι} {b : ℕ} {x : 𝓞 K} :
    L.clip i b x = 0 ↔ x ∈ L.prime i ^ (b + 1) :=
  Ideal.Quotient.eq_zero_iff_mem

theorem clip_shift_zero (i : L.ι) (b : ℕ) (x : 𝓞 K) :
    L.clip i b (L.δ ^ b * x) = 0 ↔ L.red i x = 0 := by
  rw [clip_zero, prime, ← HeightOneSpectrum.intValuation_le_pow_iff_mem, map_mul,
    val_delta_pow, Nat.cast_add, neg_add, WithZero.exp_add,
    mul_le_mul_iff_right₀ WithZero.exp_pos, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    pow_one, red, Res.red_eq_zero]

/-- Insert into last digit: here digit operations are additive. -/
def insertLast (i : L.ι) (b : ℕ) : L.k i →+ L.Prefix i b :=
  (L.red i).toAddMonoidHom.liftOfSurjective (Res.red_surjective _)
    ⟨(L.clip i b).toAddMonoidHom.comp (AddMonoidHom.mulLeft (L.δ ^ b)),
      fun _ => (L.clip_shift_zero i b _).mpr⟩

/-! ### Low signal -/

def rep (i : L.ι) (y : L.k i) : 𝓞 K := (Res.red_surjective _ y).choose

def table (z : ∀ i, Fin (L.m i) → L.k i) : 𝓞 K :=
  (L.crt L.m (fun i => ∑ k : Fin (L.m i), L.δ ^ k.val * L.rep i (z i k))).choose

/-- Length of low input for one prime residue. -/
abbrev len (q : ℕ) (i : L.ι) : ℕ := L.m i * q

/-- Low digits. -/
abbrev Digits (q : ℕ) := ∀ i, Fin (L.len q i) → L.k i

variable {q : ℕ}

def signal (z : L.Digits q) (j : Fin q) : 𝓞 K :=
  L.table (fun i k => z i (finProdFinEquiv (k, j)))

end Low

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Setup
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Filter Matrix
open scoped BigOperators

section

structure Setup (K : Type) [Field K] [NumberField K] (D : ℕ) where
  angle : Angle
  q : ℕ
  pos : 0 < q
  aux : FinPlace K
  L : Low K D
  S : Shape aux D q

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
local notation "eK" => finrank ℚ K

namespace Setup
variable (P : Setup K D)

instance instNeZeroNatQ : NeZero P.q := ⟨P.pos.ne'⟩

def stage : Stage K P.q := ⟨P.L.δ, P.S.M⟩

def packet {A : Type} (l : A → Leaf K P.q) : Packet K P.q A :=
  ⟨P.angle, P.stage, l⟩

def mix (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) (j : Fin P.q) : 𝓞 K :=
  D * x j + P.L.signal z j

open scoped Classical in
def expand (l : Leaf K P.q) : Leaf K P.q :=
  ⟨l.α × P.L.Digits P.q, fun x => P.mix (l.sig x.1) x.2⟩

def leaf (n : ℕ) : Leaf K P.q :=
  Nat.rec P.S.leaf (fun _ => P.expand) n

def family : Family K := ⟨P.q, P.angle, P.stage, P.leaf⟩

/-- Static constraints. No price statements. -/
structure Static (g : Rate) (ε : ℝ) : Prop where
  q_lo : g.n 10000000 ≤ P.q
  q_hi : P.q ≤ g.n 100000000
  m_le (i : P.L.ι) : P.L.m i ≤ g.n 1
  step_log : eK * log D ≤ g.r 1
  launch_log : log (Nat.card (Res P.aux)) ≤ g.r 1
  width_zero : (P.leaf 0).width ≤ g.r 10
  shaped (n : ℕ) : (P.leaf n).Shaped ε
  tame (n : ℕ) : P.stage.Tame (P.leaf n) (g.r 10)

end Setup

end

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Algebra
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Matrix

variable {K : Type} [Field K] {q : ℕ}

def twist (S : Stage K q) (k i j : Fin q) : 𝓞 K :=
  if i.val + j.val = k.val then 1 else if i.val + j.val = k.val + q then S.δ else 0

variable [NumberField K] {D : ℕ}

namespace Setup
variable (P : Setup K D)

/-! ### Carry expansion of pre-gate inputs -/

def slot (a : ℕ) : Fin P.q := ⟨a % P.q, Nat.mod_lt _ P.pos⟩

abbrev N (i : P.L.ι) := P.L.len P.q i

abbrev Idx (i : P.L.ι) := Fin (P.N i) ⊕ Fin P.q

def deg {i : P.L.ι} : P.Idx i → ℕ
  | .inl a => a.val
  | .inr j => P.N i + j.val

variable (i : P.L.ι)

/-- Terms: one per low digit, plus a remainder per coordinate. -/
def term (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) : P.Idx i → 𝓞 K
  | .inl a => P.L.δ ^ (a.val / P.q) * P.L.rep i (z i a)
  | .inr j =>
      (P.stage.M *ᵥ P.mix x z) j -
        ∑ k : Fin (P.L.m i), P.L.δ ^ k.val * P.L.rep i (z i (finProdFinEquiv (k, j)))

/-- Single summand contributed by indices `a,b`, before clipping. -/
def contrib (x y : Fin P.q → 𝓞 K) (z w : P.L.Digits P.q) (r : ℕ)
    (a b : P.Idx i) : 𝓞 K :=
  twist P.stage (P.slot r) (P.slot (P.deg a)) (P.slot (P.deg b)) *
    (P.term i x z a * P.term i y w b)

end Setup

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Gradient
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open Real

def widen (g : Angle) (x : ℝ) := (1 + 2 * g.η) * x

def cap (g : Angle) (n : ℕ) (H : ℝ) (a : ℕ) := widen g (ig n (2 * H) a + H)

variable {n : ℕ} {s H : ℝ}

variable (g : Angle)

@[simp] theorem widen_zero : widen g 0 = 0 := mul_zero _

/-! ### Budgets -/

/-- The pure output bound of Segre, length `n` and field log-cardinality `h`. -/
def seg (n : ℕ) (H h : ℝ) :=
  H * g.ω * h * (2 * n * (1 - 10 * g.η) - √(2 * (n : ℝ)))

/-- Value expected at input/output gradient, by reversal interpolation
and translating a pure Segre tap. -/
def val (n : ℕ) (H h : ℝ) :=
  seg g n H h + center n H * g.ω * (2 * n * h)

/-- Budget for the input taps at the right endpoint. -/
def spent (n : ℕ) (H h : ℝ) :=
  ∑ v : Bool × Fin n, cap g n H v.2 * g.ω * h

/-- Gain after interpolation, per prime in the low digits. -/
def gain (n : ℕ) (H h : ℝ) :=
  2 * val g n H h - spent g n H h

/-- The two losses, square-root and angular. -/
def loss (u : ℝ) := (22 * g.η + 4 * (g.η * u)) * u + 2 * √u

/-! ### Price target -/

open NumberField WindowPrice

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

def Setup.totalGain (P : Setup K D) (H : ℝ) :=
  ∑ i, gain P.angle (P.N i) H (log (Nat.card (P.L.k i)))

/-- Parameters for the width step. -/
structure Run (P : Setup K D) (A : Type) [Fintype A] [DecidableEq A] where
  H : ℝ
  nonneg : 0 ≤ H
  l : A → Leaf K P.q
  B : Matrix A A (𝓞 K)
  unit : IsUnit B
  h : A → ℝ
  depth_le : ∀ a, h a ≤ H
  s : A → Multiset (Slot K)
  top : ℝ
  top_le : top ≤ H

namespace Run

variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

def old := P.packet r.l
def large := P.packet (fun a => P.expand (r.l a))

def base := r.old.markers r.s r.top + r.old.taps r.B r.h
def core := r.large.markers r.s r.top + r.large.taps r.B r.h
def reserve := r.large.taps r.B (fun _ => r.H) (D ^ 2)

end Run

/-- Claims about the genuine cold budgets; the remaining reduction
to the width API is elementary. -/
structure Pricing (c : Cost K) : Prop where
  launch {D : ℕ} (P : Setup K D) (t : ℝ) (ht : 0 ≤ t) :
    seg P.angle P.S.d t (log (Nat.card (Res P.aux))) ≤
      c ((P.packet (fun _ : Unit => P.S.leaf)).taps 1 (fun _ => t))
  step {D : ℕ} {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A) :
    c r.base + Fintype.card A * P.totalGain r.H ≤ c (r.core + r.reserve)
  reserve {q : ℕ} {A : Type} [Fintype A] (P : Packet K q A) (base : Test K P.env)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H)
      (m : ℕ) (hm : m ≠ 0) :
    c (base + P.taps B h + P.taps B (fun _ => H) m) ≤ c (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Cross
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {X Y : Type}

/-- Side value tapped at widened height. -/
structure Side (W : World L) (g : Angle) (b : Bool) (s : ℝ)
    (x : W.Val (fun _ => X)) : Prop where
  nonneg : 0 ≤ s
  typed : W.Typed (g.side b) x
  high : W.At (up (widen g s)) x

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Prefixes
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

namespace Setup
variable (P)

abbrev CO (i : P.L.ι) := Fin (2 * P.N i - 1)

def inp (s : ℝ) (i : P.L.ι) (j : Fin (P.N i)) :=
  widen P.angle (ig (P.N i) s j)

def bump (H : ℝ) (i : P.L.ι) (j : Fin (P.N i)) :=
  cap P.angle (P.N i) H j

end Setup

namespace Run

/-- Unexpanded part of the assignment. -/
def ori (z : r.large.Assign) : r.old.Assign := fun a b => (z a b).1

/-- New digits at one prime. -/
def digits (a : A) (i : P.L.ι) (z : r.large.Assign)
    (j : Bool × Fin (P.N i)) : P.L.k i :=
  (z a j.1).2 i j.2

/-- Actual prefix on one packet. -/
def pfx (a : A) (i : P.L.ι) (k : P.CO i) (z : r.large.Assign) :=
  P.L.clip i (k.val / P.q) (r.large.out a (P.slot k) z)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

def mask {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (s : ℝ) (i : P.L.ι) (k : P.CO i) : Probe L P.angle.all G :=
  Probe.mask P.angle.mid 0 (up (og (P.N i) s r.H k))

variable (W : World L) (x : W.Val (fun _ => r.large.Assign))

def Given (h : ∀ i, Fin (P.N i) → ℝ) : Prop :=
  ∀ a i (j : Bool × Fin (P.N i)),
    W.At (up (h i j.2)) (fun z w => r.digits a i (x z w) j)

def Prefixes (s : ℝ) : Prop :=
  ∀ a i k, W.Has (r.mask s i k) (fun z w => r.pfx a i k (x z w))

structure Loaded (s : ℝ) : Prop where
  ax : W.Assigns (fun _ => r.large.env) x
  high : r.H ≤ s
  given : r.Given W x (P.inp s)

end Run

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Pure
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

namespace Pure

variable (L) (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F]

abbrev Reading := Read L (fun _ => Segre.env g n F)

/-- Read the input digits. -/
def digits (h : Fin n → ℝ) : Reading L g n F :=
  Finset.univ.sup fun i : Bool × Fin n =>
    Read.tap (up (h i.2)) fun _ x => x i

/-- Read the inputs and the convolution outputs. -/
def pair (h : Fin n → ℝ) (k : Fin (2*n-1) → ℝ) : Reading L g n F :=
  digits L g n F h ⊔
  Finset.univ.sup fun r =>
    (Probe.mask (I := g.all) g.mid 0 (up (k r))).read fun _ x => Segre.coeff x r

variable {L g n F} {x : W.Val (fun _ => Bool × Fin n → F)}
  {h : Fin n → ℝ} {k : Fin (2*n-1) → ℝ}

variable (L g n F)

/-- Pure (digit, convolution) gradients on both sides. -/
def plus (H : ℝ) : Reading L g n F :=
  pair L g n F (fun i => ig n H i) (fun r => og n H H r)

end Pure

end OAI.NumberTheory.Beal.Width
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Step
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice Filter

namespace Run

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

variable {v : FinPlace K} (L : ScaledModel v 0) {W : World L.series}
variable {x : W.Val (fun _ => r.large.Assign)}

abbrev Request := Read L.series (fun _ => r.large.env)

/-- Path of readings with affine heights on both digit taps and masked
prefix taps. The core is always read. -/
def path (s : ℝ) : r.Request L :=
  r.core.read L ⊔
    ((Finset.univ.sup fun a => Finset.univ.sup fun i =>
      Finset.univ.sup fun j : Bool × Fin (P.N i) =>
        Read.tap (up (P.inp s i j.2)) fun _ x => r.digits a i x j) ⊔
    (Finset.univ.sup fun a => Finset.univ.sup fun i =>
      Finset.univ.sup fun k => (r.mask s i k).read (fun _ => r.pfx a i k)))

/-! ### Separating the letters -/

def separate : r.large.Assign ≃
    r.old.Assign × (A → ∀ i, Bool × Fin (P.N i) → P.L.k i) where
  toFun x := (r.ori x, fun a i => r.digits a i x)
  invFun x a b := (x.1 a b, fun i j => x.2 a i (b, j))
  left_inv _ := rfl
  right_inv _ := rfl

abbrev sepEnv := r.old.env.prod (Env.pi fun _ : A =>
  Env.pi fun i => Segre.env P.angle (P.N i) (P.L.k i))

/-- Read base together with independent digit tests on all fresh variables. -/
def independent (T : ∀ i, Pure.Reading L.series P.angle (P.N i) (P.L.k i)) :
    r.Request L :=
  ((r.base.read L).prod (Read.pi fun _ : A => Read.pi T)).comap (fun _ => r.separate)

/-! ### Left, middle, right -/

end Run

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Result
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice

variable {K : Type} [Field K] [NumberField K]

namespace Setup

variable {D : ℕ} (P : Setup K D)
variable {v : FinPlace K} (L : ScaledModel v 0)

def solo := P.packet (fun _ : Unit => P.S.leaf)

def reshape : P.solo.Assign ≃ (Bool × Fin P.S.d → Res P.aux) where
  toFun x i := x () i.1 i.2
  invFun y _ b j := y (b,j)
  left_inv _ := rfl
  right_inv _ := rfl

end Setup

variable {q : ℕ} {A : Type} [Fintype A]

/-! ### Reserve and pricing -/

/-! ### Slices -/

namespace Slices
open scoped Kronecker

variable {J : Type} [Fintype J]
variable (P : Packet K q (A × J))

def assemble : (∀ j, (P.slice j).Assign) ≃ P.Assign where
  toFun x a := x a.2 a.1
  invFun x j a := x (a,j)
  left_inv _ := rfl
  right_inv _ := rfl

omit [NumberField K] in
theorem iso : (Env.pi fun j => (P.slice j).env).IsIso P.env (assemble P) :=
  fun _ _ _ => ⟨fun h a => h a.2 a.1, fun h j a => h (a,j)⟩

omit [NumberField K] in
theorem proj (j) :
    (Env.pi fun j => (P.slice j).env).Local (P.slice j).env (fun x => x j) :=
  fun _ _ _ h => h j

end Slices

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Frame
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.WindowPrice
open Filter OAI.NumberTheory.Transcendence.Arith Topology Cone

/-- Candidate data for constructing a system. -/
structure Frame (K : Type) [Field K] [NumberField K] where
  C : TestPrice K
  W : FinPlace K → ℝ → TestPrice K
  v₀ : FinPlace K
  ι : Type
  lab : ι → ScaledModel v₀ 0
  ice : C.Transfer (fun i => (lab i).testPrice)
  warm (v : FinPlace K) {κ} (hk : 0 < κ) : (W v κ).At v κ

variable {K : Type} [Field K] [NumberField K]

namespace Frame
variable (F : Frame K)

/-- The system properties at a single test. -/
structure OK {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) : Prop where
  same (i : F.ι) (ht : t.Taps) : (F.lab i).testPrice.cost t = F.C.cost t
  hom {g : ℝ} (hg : 0 < g) : F.C.cost (t.scale g) = g * F.C.cost t
  dom (v : FinPlace K) {κ} (hk : 0 < κ) (ht : t.Pure) :
    (F.W v κ).cost t ≤ F.C.cost t
  pf {κ : ℝ} (hk : 0 < κ) {s : Finset (FinPlace K)} (ht : t.Covered s) :
    ∑ v ∈ s, v.place.weight * (F.C.cost t - (F.W v κ).cost t) ≤
      F.C.cost (t.discount κ) - F.C.cost t + κ * t.fee

end Frame
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Candidate
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith Mean

variable {K : Type} [Field K]

namespace TestPrice
variable {ι : Type*} (p : Mean ι) (b : ι → TestPrice K)

def mean : TestPrice K where
  cost t := p (fun i => (b i).cost t)

lemma Aff.mean_eq {f : TestPrice K → ℝ} (hf : Aff f) :
    f (mean p b) = p (fun i => f (b i)) := by
  induction hf with
  | const => simp
  | cost => rfl
  | add _ _ h1 h2 => simp only [Mean.add, h1, h2]
  | const_mul _ _ h => simp only [Mean.mul, h]

variable [pr : Profiles] [NumberField K] {v : FinPlace K} {κ : ℝ} {b}
include pr

lemma cost_bdd (h : ∀ i, (b i).At v κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
    Bdd (fun i => (b i).cost t) := by
  obtain ⟨c, hc⟩ := t.exists_ub v κ
  refine Bdd.of_interval (b := c) (fun i => (h i).cost_nonneg t) fun i => ?_
  simpa only [(h i).cost_zero, zero_add] using
    (h i).cost_le_of_ub (t := t) (c := c) (t' := 0) (fun L => by simpa only [Test.read_zero] using hc L)

lemma Aff.bdd {f : TestPrice K → ℝ} (hf : Aff f) (h : ∀ i, (b i).At v κ) :
    Bdd (fun i => f (b i)) := by
  induction hf with
  | const => exact Bdd.const _
  | cost t => exact cost_bdd h t
  | add _ _ h1 h2 => exact h1.add h2
  | const_mul _ _ h => exact h.smul _

lemma mean_transfer (h : ∀ i, (b i).At v κ) : (mean p b).Transfer b := by
  refine ⟨fun hf hg he => ?_⟩
  rw [hf.mean_eq, hg.mean_eq]
  exact p.mono (hf.bdd h) (hg.bdd h) he

lemma mean_at (h : ∀ i, (b i).At v κ) : (mean p b).At v κ :=
  (mean_transfer p h).trans h

end TestPrice

namespace Pool
variable [NumberField K] {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)
variable (v₀ : FinPlace K) {κ : ℝ}

/-- Cold lab at given scale. -/
def frozen (g : Factor) : ScaledModel v₀ 0 :=
  (Z.coldLab v₀).scale g.val g.property

/-- Thermal lab at given scale. -/
def scaledWarm (v : FinPlace K) (hk : 0 < κ) (g : Factor) (z : Z.Z v κ) : ScaledModel v κ :=
  (Z.thermalLab hk z).scale g.val g.property

/-- Thermal bill at given scale. -/
def thermal (v : FinPlace K) (hk : 0 < κ) (g : Factor) : TestPrice K :=
  TestPrice.mean (Z.mean v κ) fun z => (scaledWarm Z v hk g z).testPrice

lemma thermal_at [Profiles] (v : FinPlace K) (hk : 0 < κ) (g : Factor) :
    (thermal Z v hk g).At v κ :=
  TestPrice.mean_at _ fun _ => ScaledModel.testPrice_at _

variable [pr : Profiles]

def frame : Frame K where
  C := TestPrice.mean factorMean fun g => (frozen Z v₀ g).testPrice
  W v k := if hk : 0 < k then TestPrice.mean factorMean (thermal Z v hk) else (Z.coldLab v).testPrice
  v₀ := v₀
  ι := Factor
  lab := frozen Z v₀
  ice := TestPrice.mean_transfer _ (fun _ => ScaledModel.testPrice_at _)
  warm v k hk := by rw [dite_eq_left hk]; exact TestPrice.mean_at _ (thermal_at Z v hk)

variable {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A)

/-- product formula gap for a test, before fee. -/
def gap (s : Finset (FinPlace K)) (hk : 0 < κ) (g : Factor) : ℝ :=
  ∑ v ∈ s, v.place.weight * ((frozen Z v₀ g).testPrice.cost t - (thermal Z v hk g).cost t)
    - ((frozen Z v₀ g).testPrice.cost (t.discount κ) - (frozen Z v₀ g).testPrice.cost t)

end Pool
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Reduce
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reducing the tests needed to construct a system

In order to construct a pricing system (`WindowPrice.System`), given a
candidate (`WindowPrice.Frame`), we only have to check the properties on
tests with **literal** taps: ordinary (finite residue) taps, without
sector masking.

We grow the mask of a residue tap with `WindowPrice.Unmask` and pay an exact
surcharge, and approximate exact taps by residue ones via the shadow
results.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}

@[expose] def Tap.Literal (a : Tap K A) : Prop :=
  a.m ≠ 0 ∧ a.cut.J = a.cut.I

@[expose] def Test.Literal (t : Test K A) : Prop :=
  ∀ a h, (.tap a, h) ∈ t → a.Literal

end OAI.NumberTheory.Beal.WindowPrice
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Solo
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.pull_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.shift_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus

variable {K : Type} [Field K] [NumberField K]
variable {X : Type} {A : Env X} {D : Type} (P : Mux K A Unit D 1)

namespace Mux

section
variable [Fintype D]

def windows (g d : ℝ) : Test K A :=
  ∑ i, Test.win (P.win i) (P.base i)
    (g * (P.top i 0 - d * ((P.win i).tau / (P.base i).hi)))

variable [Finite X] [Nonempty X]

/-- Solo protocol realizing a test (with scaled heights and discounts). -/
structure Match (t : Test K A) : Prop where
  win : ∀ p, t.All p → ∀ i, p (P.win i)
  fee : ∑ i, (Cmd.win (P.win i) (P.base i)).fee = t.fee
  read {v : FinPlace K} {κ} (L : ScaledModel v κ) (g d : ℝ) :
    ((t.discount d).scale g).read L =
      ((P.tap ()).scale g).read L.series A ⊔ (P.windows g d).read L

end
def solo (tap : TapList X)
    (win : D → Win K A) (base : D → Band) (top : D → ℝ) :
    Mux K A Unit D 1 where
  off _ := 2
  off_pos _ := by norm_num
  tap _ := tap
  win := win
  base := base
  start _ := 2
  start_gt _ := by norm_num
  page _ _ := ()
  page_off _ j := by rw [Subsingleton.elim j 0]; simp
  top i _ := top i

end Mux
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Grid
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Filter Topology Sensor Cone OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {D : Type} {n : ℕ}

variable [DecidableEq D]

variable [Fintype D]

variable {K : Type} [Field K] {X : Type} {A : Env X}
  (P : Mux K A Unit D 1) (g : Factor)

def ratioProd (s : WindowProtocol D n) : Factor :=
  ⟨∏ i, ratio (P.base i) ^ (s i).val, Finset.prod_pos fun _ _ => pow_pos (ratio_pos _) _⟩

/-- Scale of solo on sheet s. -/
def factor (s : WindowProtocol D n) : Factor :=
  g * P.ratioProd s

/-- Dilated solo (also stretches bands inversely). -/
def stretch : Mux K A Unit D 1 :=
  P.scale g.val g.val⁻¹ (inv_pos.mpr g.property)

/-- Multiplex the entire grid. -/
def grid (n : ℕ) : Mux K A (WindowProtocol D n) (Σ i : D, Fiber n i) (n+1) where
  off := gridOffset
  off_pos s := lt_trans (by positivity) (lt_gridOffset s)
  tap s := (P.stretch (P.factor g s)).tap ()
  win F := P.win F.1
  base F := (P.stretch (P.factor g (line F.1 (0, F.2)))).base F.1
  start F := gridOffset (line F.1 (0, F.2))
  start_gt F := lt_gridOffset _
  page F j := line F.1 (j, F.2)
  page_off F j := gridOffset_line ..
  top F j := (P.stretch (P.factor g (line F.1 (j, F.2)))).top F.1 0

variable [NumberField K] [Finite X]

/-- Fee per scaled sheet for the grid with n+1 slots, after division
by that sheet's scale factor. -/
def gridFee (n : ℕ) : ℝ :=
  ∑ i, P.weight i * (psi (ratio (P.base i)) + (P.win i).rms) /
    ∑ j : Fin (n+1), ratio (P.base i) ^ j.val

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowProtocol_RMS
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N) [Finite X]

/-- Log radius of all noises in a slot. -/
@[expose] def rad (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) : ℝ :=
  log (prob (P.base i) j)/2 - (P.win i).rms - log ‖σ (P.win i).d‖

@[expose] def radius (σ : K →+* ℂ) (i : D) (t : P.Term i) : ℝ :=
  P.rad σ i t.1 + if t.2.isSome then 0 else (P.win i).tau

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowProtocol_Balance
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

section
variable [Finite X]

@[expose] def beta (κ α : ℝ) (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :=
  κ * (α + P.rad σ i j)

end
variable [Fintype D]

@[expose] def dues (κ : ℝ) (v : FinPlace K) :=
  ∑ i, P.weight i * (κ * -log (v.abv (P.win i).d))

variable [Finite X]

@[expose] def offset (κ α : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * ∑ j, prob (P.base i) j * P.beta κ α σ i j

open Filter Topology

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowProtocol_Quote
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {v : FinPlace K} {κ : ℝ}
variable (h : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (live : Bool)

section
variable (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)

/-- Generic quote in a lab topped with a coefficient map and variables,
using the given seed zoom `b`. -/
def bid (b : L.I → ℝ) (T : ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun i => (P.rig e h T live (b i)).bid a (L.lab i).toPriceAt
    (PowerPrice.wt (P.score h T δ β) (L.b i))

end

variable {e : K →+* F}
  {S : _root_.OAI.NumberTheory.Beal.Gauss.System e}
  (Z : Zoom S)

def frozen (T : ℝ) : Asymptotic Z.U :=
  PowerPrice.frozen Z (fun n => P.rig e h T live n) (P.score h T δ β)

def warm (z : Z.Z v κ) (T : ℝ) : Asymptotic Z.U :=
  PowerPrice.warm Z (fun n => P.rig e h T live n) (P.score h T δ β) z

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Limit
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]

variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}

variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}

namespace Model

/-- Flex prices are closed under pointwise limits along a model. -/
def flexPrice [l.NeBot] (m : Model l φ) (tr : Tracks l φ w v)
    (P : ∀ i, FlexPrice S (w i))
    (p : ∀ {X : Type} [Finite X], Layout S X → (X → A) → WithBot ℝ)
    (hp : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
      Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (p L T))) :
    FlexPrice S v where
  val := p
  ultra x y := by
    obtain ⟨i, hx, hy, hxy, e⟩ := ((tr x).and ((tr y).and ((tr (x+y)).and (m.add x y)))).exists
    rw [← hxy, ← hx, ← hy, e]
    exact (P i).ultra _ _
  val_eq_bot := by
    intro X _ L T
    constructor
    · intro hb
      funext x
      have h : logBot (v (T x)) ≤ p L T := by
        refine ge_of_tendsto (hp L T) ?_
        filter_upwards [tr (T x)] with i hi
        rw [← hi]
        exact (P i).entry_le_val L (φ i ∘ T) x
      simpa [hb, logBot] using h
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
        (m.comp_zero.mono fun i hi => (P i).val_eq_bot.mpr hi)
  val_tmul := by
    intro X Y _ _ L M T U
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U)) ?_
    filter_upwards [eventually_all.mpr fun z : X × Y => m.mul (T z.1) (U z.2)] with i hi
    have he : φ i ∘ tmul T U = tmul (φ i ∘ T) (φ i ∘ U) := funext hi
    rw [he, (P i).val_tmul]
  val_smul L c T := by
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).const_add _) ?_
    filter_upwards [tr c, eventually_all.mpr fun x => m.mul c (T x)] with i hi h
    have he : φ i ∘ (c • T) = φ i c • (φ i ∘ T) := funext h
    rw [he, (P i).val_smul, hi]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    refine le_of_tendsto_of_tendsto (hp M U) (hp L T) ?_
    filter_upwards [m.pure hf, tr.all f, m.transfer h] with i hi htr h'
    exact (P i).mono_kernel hi (fun z => (htr z).le.trans (hv z)) h'

end Model

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_ProductFormula
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic price interface

## Main definitions

* `ColdPrice.ProductFormula` is the product formula property for one cold price
  over the algebraic closure. The main existence theorem of this
  chapter produces such a price.
* `Price.LocalProductFormula` is an intermediate existence statement for finite
  number fields inside `ℂ` containing `i`.

## Comparison to the TeX

See r:input. As in the TeX the cold price is chosen once for all tensors.
Here the product formula property is stated in a *strengthened* form: the thermal
samples too are over the algebraic closure, and the estimate directly
references samples rather than a supremum. Samples can depend on every
parameter of the estimate, in particular the test tensor; but then
satisfy a uniform condition (upper bound by the cold price on every
locally integral tensor).

Two presentational differences:

* Explicit field embeddings into the algebraic closure, rather than
  working with literal subfields;
* Only **integral** test tensors, truncated to **finite** sums.

This suffices. Indeed, the form with genuinely infinite sums and arbitrary
tensors reduces to it by monotone convergence and clearing denominators.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField

variable {K : Type} [Field K] [NumberField K]

variable {A : Type} [Field A]

namespace ColdPrice

/-- Product formula for one number field. -/
def ProductFormulaAt (H : ColdPrice A) (i : K →+* A) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
    ∃ P : ∀ v : s, Sample H i t v,
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T

/-- Product formula for every number field. -/
def ProductFormula (H : ColdPrice A) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (i : F →+* A), ProductFormulaAt H i

end ColdPrice

def Price.LocalProductFormula : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F], Complex.I ∈ F →
    ∃ H : ColdPrice F, H.ProductFormulaAt (RingHom.id F)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_RelativeLemmas
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic facts on places in extensions -/

section
noncomputable section


open NumberField Function Filter Topology
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}

/-- Fibre over a place. -/
abbrev Above (i : K →+* L) (v : Place K) := {w // comap i w = v}

instance instFintypeAbove (i : K →+* L) (v : Place K) : Fintype (Above i v) :=
  (finite_comap i v).fintype

end Place

namespace FinPlace

open Place

variable (v : FinPlace K)

variable {v} {w : FinPlace L} {i : K →+* L}

omit [NumberField K] [NumberField L] in
lemma over (h : w.comap i = v) : (fin w).comap i = fin v := congrArg fin h

end FinPlace

namespace FinPlace

abbrev Above (i : K →+* L) (v : FinPlace K) := {w // comap i w = v}

open Place

variable (i : K →+* L) (v : FinPlace K)

def aboveEquiv : Above i v ≃ Place.Above i (fin v) :=
  Equiv.ofBijective (fun w => ⟨fin w.val, over w.property⟩)
    ⟨fun _ _ h => Subtype.ext (Place.fin.inj (congrArg Subtype.val h)), by
      rintro ⟨_ | z, h⟩
      · cases h
      · exact ⟨⟨z, Place.fin.inj h⟩, rfl⟩⟩

instance instFintypeAbove : Fintype (Above i v) := Fintype.ofEquiv _ (aboveEquiv i v).symm

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Descent
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global price, conditionally on the AH input

This is the ultralimit step of r:input. Choose price data over
successively larger totally imaginary number fields. Instead of an
enumeration we index by a directed set of fields; Stage construction
adapted with modifications from `OAI.NumberTheory.Transcendence.Arith.Adelic.Defs`
(its private `Stage`).

At each sufficiently large stage, test a fixed tensor over a fixed
number field, and choose samples for places **above** that field by
the finite descent theorem. Their valuations on the algebraic
closure, pointwise, make sense eventually and even stabilize along
the ultrafilter (only finitely many possible values for each field
element). This lets us get samples in the limit valued on all of the
algebraic closure. We get the inequality by just passing to the
limit, all sums being finite.

`Price.LocalProductFormula.global` is the resulting existence theorem.
-/

noncomputable section

/-!
## Finite descent of the product formula property

If the product formula holds over a number field, then we can also test it on tensors
over any subfield at finite places *downstairs*: we get thermal samples
on the original field extending each base place and satisfying the
estimate with the weights for the subfield.

This is the descent step of r:input. Weight compatibility and
normalizations are from the Place library. The archimedean term is
exactly invariant (also for real places becoming complex). For finite
places we keep, on each fiber, the sample with largest price for the
test tensor.
-/

/-! ## Global model -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence Tensor Arith Filter Topology IntermediateField

variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

namespace Tower

variable {I : Type} {F : I → Type} [∀ i, Field (F i)]

variable {u : Ultrafilter I} {φ : ∀ i, A → F i}

variable {K : Type} [Field K] [NumberField K]

variable [∀ i, NumberField (F i)]

/-- Stagewise thermal sample, place included. -/
abbrev Local (p : ColdPrice K) (t : ℝ) :=
  Σ w, p.Sample (.id K) t w

end Tower

open Tower

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Direct
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : FlexPrice S v)

variable {s : Finset S} {w : ℝ} {X I : Type} [Finite X] [Fintype I]
  {n : ℕ}

lemma expBot_nsmul (x) (n : ℕ) : expBot (n • x) = expBot x ^ n := by
  simpa using expBot_sum (Finset.range n) (fun _ => x)

open scoped Classical in
lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Fintype.card (I → Fin (n + 1))))) :
    x ≤ y := by
  rw [← expBot_le_expBot]
  apply Flat.Profile.le_of_slow I (expBot_nonneg y) hc
  intro n
  rw [mul_comm c, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_bits,
    Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm (Real.log _) c, ← expBot_coe, ← expBot_nsmul, ← expBot_nsmul,
    ← expBot_add, expBot_le_expBot]
  exact h n

/-- Sharp sum inequality at width `w` from crude inequality and
shared-label upper bound. -/
lemma Crude.fold_of_shared {p : FlexPrice S v} (h : p.Crude s)
    (hs : s.Nonempty) (hw : 0 ≤ w)
    (hsh : ∀ (J : Type) [Fintype J] [Nonempty J],
      p.val (Layout.shared (Subtype.val : s → S) J) (shared s J K) ≤
        ↑(w * Real.log (Fintype.card J))) :
    p.Fold s w := by
  classical
  obtain ⟨c, hc, h⟩ := h
  intro X I _ _ L hL T
  refine le_of_log_types I hc fun n => ?_
  rw [← p.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, soft_expand]
  have hLn := (L.supp_pow n).trans hL
  -- By crude inequality it suffices to bound each type. A single
  -- representative plus corresponding shared label can produce its sum.
  refine h hLn _ fun a => le_trans ?_ (le_soft hw _ a)
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [Fintype.sum_empty, p.val_zero]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  refine le_trans ?_ (add_le_add le_rfl (hsh (Fiber a)))
  rw [← p.val_tmul]
  exact p.val_le_of_ires p.integral_bot (Layout.IRes.sum_shared hs hLn hLn fun g =>
    word_ires _ L T (f.property.trans g.property.symm))

/-- Lower bound on direct sums, from the corresponding lower bound on
shared labels. -/
lemma le_block_of_shared (hs : s.Nonempty) (hw : 0 ≤ w)
    (hsh : ∀ (J : Type) [Fintype J] [Nonempty J],
      ↑(w * Real.log (Fintype.card J)) ≤
        p.val (Layout.shared (Subtype.val : s → S) J) (shared s J K))
    {L : Layout S X} (hL : L.supp ⊆ s) {T : I → X → K} (hb : IsBlock s L T) :
    soft w (fun i => p.val L (T i)) ≤ p.val L (∑ i, T i) := by
  classical
  refine le_of_log_types I hw fun n => ?_
  rw [soft_expand, ← p.val_tpow, pow_expand]
  -- Conversely in the direct-sum case the power can produce any word
  -- plus corresponding shared label, so covers each type budget.
  refine soft_le_add_log_card hw fun a => ?_
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [pot, soft_empty]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  refine le_trans (add_le_add le_rfl (hsh (Fiber a))) ?_
  rw [← p.val_tmul]
  have hLn := (L.supp_pow n).trans hL
  exact p.val_le_of_ires p.integral_bot ((word_block hb n).extract hs hLn hLn
    Subtype.val Subtype.val_injective fun g =>
      word_ires _ L T (g.property.trans f.property.symm))

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Envelope_Minorant
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instCoeFunPriceForallObjReal _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pull_apply _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.scale_apply _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.zero_apply _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting a multiplicative minorant

Given any flexible price and any positive width, we impose the soft sum
inequality at that width, obtaining a new flexible price below the original
one. Moreover we can control the loss at one specified tensor: whatever
saving the new price sees on it, we can realize that saving asymptotically,
by decomposing powers of the tensor and applying the soft sum bound to the
original prices of the pieces.

First take the subadditive envelope (in exponential units). Then extract
a multiplicative eigenvector in its orbit cone for tensor product. The
required inequalities work because they hold throughout the orbit (not
just for the envelope itself).

The proof uses the Schanuel extraction lemma `OrbitCone.extract`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter

-- Convert from log units to exponential units (at some positive width).
def expW (w : ℝ) (x : WithBot ℝ) := expBot (scaleBot w⁻¹ x)

lemma expW_add (w x y) :
    expW w (x + y) = expW w x * expW w y := by
  simp only [expW, scaleBot_add, expBot_add]

lemma expW_zero (w) : expW w 0 = 1 := by simp [expW]

lemma expW_bot (w) : expW w ⊥ = 0 := by simp [expW]

lemma expW_nsmul (w) (n : ℕ) (x) : expW w (n • x) = expW w x ^ n := by
  induction n with
  | zero => rw [zero_smul, expW_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, expW_add, ih, pow_succ]

lemma expW_soft {w} (hw : 0 < w) {I : Type} [Fintype I] (f : I → WithBot ℝ) :
    expW w (soft w f) = ∑ i, expW w (f i) :=
  expBot_soft hw.ne' _

lemma expW_nonneg (w x) : 0 ≤ expW w x := expBot_nonneg _

lemma expW_strictMono {w : ℝ} (hw : 0 < w) : StrictMono (expW w) :=
  expBot_strictMono.comp (scaleBot_strictMono (inv_pos.mpr hw))

variable {K S X Y : Type} [Field K] {v : AbsoluteValue K ℝ}
  (p : FlexPrice S v)

/-! ## Envelope -/

def rate (w : ℝ) [Finite X] (L : Layout S X) : (X → K) → ℝ :=
  hull (fun T => expW w (p.val L T))

lemma rate_nonneg (w) [Finite X] (L : Layout S X) (T) :
    0 ≤ rate p w L T :=
  hull_nonneg (fun _ => expW_nonneg ..) _

lemma rate_zero (w) [Finite X] (L : Layout S X) :
    rate p w L 0 = 0 :=
  hull_zero (fun _ => expW_nonneg ..)

variable {w : ℝ} (hw : 0 < w)
include hw

section

variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}

lemma rate_map (e : (X → K) →+ (Y → K))
    (h : ∀ T, p.val M (e T) ≤ p.val L T) (T : X → K) :
    rate p w M (e T) ≤ rate p w L T :=
  hull_map_le (fun _ => expW_nonneg ..) (fun _ => expW_nonneg ..) e
    (fun _ => (expW_strictMono hw).monotone (h _)) T

lemma rate_map_mul (e : (X → K) →+ (Y → K)) {a : WithBot ℝ}
    (h : ∀ T, p.val M (e T) ≤ a + p.val L T) (T : X → K) :
    rate p w M (e T) ≤ expW w a * rate p w L T :=
  hull_map_le_mul (fun _ => expW_nonneg ..) (fun _ => expW_nonneg ..) e (expW_nonneg ..)
    (fun _ => ((expW_strictMono hw).monotone (h _)).trans_eq (expW_add ..)) T

lemma rate_pull {f : Y → X} (hf : M.Local L f) (T : X → K) :
    rate p w M (T ∘ f) ≤ rate p w L T :=
  rate_map p hw ⟨⟨fun T => T ∘ f, rfl⟩, fun _ _ => rfl⟩
    (fun T => p.val_pull_le T hf) T

lemma rate_tmul (L : Layout S X) (M : Layout S Y) (T U) :
    rate p w (L.prod M) (tmul T U) ≤ expW w (p.val L T) * rate p w M U :=
  rate_map_mul p hw
    ⟨⟨tmul T, funext fun _ => mul_zero _⟩, fun _ _ => funext fun _ => mul_add ..⟩
    (fun U => (p.val_tmul L M T U).le) U

lemma rate_smul (L : Layout S X) (c : K) (T : X → K) :
    rate p w L (c • T) = expW w (logBot (v c)) * rate p w L T := by
  have h (d : K) (U : X → K) :
      rate p w L (d • U) ≤ expW w (logBot (v d)) * rate p w L U :=
    rate_map_mul p hw ⟨⟨(d • ·), smul_zero _⟩, smul_add _⟩
      (fun U => (p.val_smul L d U).le) U
  by_cases hc : c = 0
  · simp [hc, rate_zero, expW_bot]
  apply le_antisymm (h ..)
  have hh := mul_le_mul_of_nonneg_left (h c⁻¹ (c • T)) (expW_nonneg w (logBot (v c)))
  rwa [inv_smul_smul₀ hc, ← mul_assoc, ← expW_add, ← logBot_mul, ← map_mul,
    mul_inv_cancel₀ hc, map_one, logBot_one, expW_zero, one_mul] at hh

end

lemma rate_le_rel {r s : Raw K S} (h : r.Rel s) :
    rate p w r.lay r.val ≤ rate p w s.lay s.val := by
  rcases h with ⟨e, he, h⟩ | ⟨hr, -⟩
  · rw [funext h]
    exact rate_pull p hw he _
  · rw [hr, rate_zero]
    exact rate_nonneg ..

def envelope : Obj K S → ℝ :=
  Quotient.lift (fun r => rate p w r.lay r.val) fun _ _ h =>
    le_antisymm (rate_le_rel p hw h) (rate_le_rel p hw (Raw.Rel.symm h))

lemma envelope_chip [Finite X] (L : Layout S X) (T) :
    envelope p hw (chip L T) = rate p w L T := rfl

lemma envelope_nonneg (x) : 0 ≤ envelope p hw x := by
  induction x using Obj.induct
  exact rate_nonneg ..

lemma envelope_one : envelope p hw 1 = 1 := by
  let L := Layout.subsingle S Unit
  let T : Unit → K := fun _ => 1
  change hull (fun U => expW w (p.val L U)) T = 1
  apply le_antisymm
  · exact (hull_le (fun _ => expW_nonneg ..) _).trans_eq (by rw [p.val_one, expW_zero])
  -- In any decomposition of the unit, at least one term has large enough entry.
  apply (hull_glb (fun _ => expW_nonneg ..) _).2
  rintro _ ⟨I, _, U, h, rfl⟩
  have he := congrFun h ()
  rw [Finset.sum_apply] at he
  rcases isEmpty_or_nonempty I with he' | hn
  · simp [T] at he
  obtain ⟨i, -, hi⟩ := p.ultra.finset_image_add_of_nonempty
    (fun i => U i ()) Finset.univ_nonempty
  rw [he, show T () = 1 from rfl, map_one] at hi
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => expW_nonneg ..) (Finset.mem_univ i))
  rw [← expW_zero w]
  exact (expW_strictMono hw).monotone
    ((logBot_one.symm.trans_le (logBot_mono zero_le_one hi)).trans (p.entry_le_val ..))

lemma envelope_bound [Finite X] (L : Layout S X) (T) (t : Obj K S) :
    envelope p hw (chip L T * t) ≤ expW w (p.val L T) * envelope p hw t := by
  induction t using Obj.induct
  exact rate_tmul p hw ..

/-! ## The multiplicative minorant -/

section

variable {p} {hw} {q : Obj K S →* ℝ} (hq : OrbitCone (envelope p hw) q)
include hq

lemma q_nonneg (x) : 0 ≤ q x :=
  hq.nonneg (envelope_nonneg p hw) _

lemma q_upper [Finite X] (L : Layout S X) (T) :
    q (chip L T) ≤ expW w (p.val L T) :=
  hq.bound (map_one q) (envelope_bound p hw L T)

lemma q_eq_zero [Finite X] (L : Layout S X) (T) :
    q (chip L T) = 0 ↔ T = 0 := by
  constructor
  · intro h
    funext x
    have lower : expW w (logBot (v (T x))) * q 1 ≤ 1 * q (chip L T) := by
      apply hq.coeff_le
      rintro t
      obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
      rw [one_mul, one_mul]
      change _ * rate p w M U ≤ rate p w (L.prod M) (tmul T U)
      rw [← rate_smul p hw]
      exact rate_pull p hw ((M.local_const L x).prod M.local_id) (tmul T U)
    rw [map_one, mul_one, h, one_mul, ← expW_bot w, (expW_strictMono hw).le_iff_le,
      le_bot_iff, logBot_eq_bot, v.eq_zero] at lower
    exact lower
  · rintro rfl
    exact le_antisymm (by simpa [expW_bot] using q_upper hq L 0) (q_nonneg hq _)

lemma q_smul [Finite X] (L : Layout S X) (c : K) (T) :
    q (chip L (c • T)) = expW w (logBot (v c)) * q (chip L T) := by
  have he (t) : envelope p hw (chip L (c • T) * t) =
      expW w (logBot (v c)) * envelope p hw (chip L T * t) := by
    obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
    change rate p w (L.prod M) (tmul (c • T) U) = _ * rate p w (L.prod M) (tmul T U)
    rw [show tmul (c • T) U = c • tmul T U from funext fun _ => mul_assoc .., rate_smul p hw]
  apply le_antisymm (hq.le_mul fun t => (he t).le)
  rw [← one_mul (q (chip L (c • T)))]
  exact hq.coeff_le fun t => by rw [one_mul, he]

lemma q_sum [Finite X] (L : Layout S X) {I : Type} [Fintype I] (T : I → X → K) :
    q (chip L (∑ i, T i)) ≤ ∑ i, q (chip L (T i)) := by
  apply hq.le_sum
  intro t
  obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
  change rate p w (L.prod M) (tmul (∑ i, T i) U) ≤ ∑ i, rate p w (L.prod M) (tmul (T i) U)
  rw [show tmul (∑ i, T i) U = ∑ i, tmul (T i) U by ext; simp [Finset.sum_mul]]
  exact hull_sum_le (fun _ => expW_nonneg ..) ..

lemma q_mono [Fintype X] [Finite Y] {L : Layout S X} {M : Layout S Y} {T U}
    {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    q (chip M U) ≤ q (chip L T) := by
  apply hq.le
  intro t
  obtain ⟨@⟨Z, _, N, V⟩, rfl⟩ := t.exists_rep
  change rate p w (M.prod N) (tmul U V) ≤ rate p w (L.prod N) (tmul T V)
  -- Tensor the contraction with the identity.
  let e : (X × Z → K) →+ (Y × Z → K) := {
    toFun A yz := ∑ x, A (x, yz.2) * f (x, yz.1)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  }
  rw [show tmul U V = e (tmul T V) from funext fun (y, z) => by
    rw [tmul_apply, h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..]
  apply rate_map p hw e
  intro A
  have hl : ((M.prod N).prod L).Local (L.prod M) (fun t => (t.2, t.1.1)) :=
    fun _ _ _ h => ⟨h.2, h.1.1⟩
  exact p.val_le_of_pull_contract L (fun t => (t.2, t.1.2)) _
    (fun _ _ _ h => ⟨h.2, h.1.2⟩) (hf.pull hl) (fun _ => hi _) (fun _ => rfl)

def minorant : FlexPrice S v where
  val L T := scaleBot w (logBot (q (chip L T)))
  ultra := p.ultra
  val_eq_bot := by intros; rw [scaleBot_eq_bot, logBot_eq_bot, q_eq_zero hq]
  val_tmul L M T U := by rw [← mul_chip, map_mul, logBot_mul, scaleBot_add]
  val_smul L c T := by
    rw [q_smul hq, logBot_mul, scaleBot_add, expW, logBot_expBot,
      scaleBot_scaleBot, mul_inv_cancel₀ hw.ne', scaleBot_one]
  mono_kernel hf hi h := scaleBot_mono hw.le (logBot_mono (q_nonneg hq _) (q_mono hq hf hi h))

lemma expW_minorant [Finite X] (L : Layout S X) (T) :
    expW w ((minorant hq).val L T) = q (chip L T) := by
  simp only [minorant, expW, scaleBot_scaleBot, inv_mul_cancel₀ hw.ne',
    scaleBot_one, expBot_logBot (q_nonneg hq _)]

end

/-- For a given target tensor, there is a flexible price minorizing
the original price throughout, satisfying the soft sum inequality at
the given `w > 0` (with no condition on placement). The resulting
price of the target can be realized asymptotically via the original
prices on summands, with any strict loss. -/
theorem exists_minorant [Finite X] (L : Layout S X) (T : X → K) :
    ∃ m : FlexPrice S v,
      (∀ {Y : Type} [Finite Y] (M : Layout S Y) (U), m.val M U ≤ p.val M U) ∧
      (∀ {Y I : Type} [Finite Y] [Fintype I] (M : Layout S Y) (U : I → Y → K),
        m.val M (∑ i, U i) ≤ soft w (fun i => m.val M (U i))) ∧
      ∀ b : WithBot ℝ, m.val L T < b → ∀ᶠ n : ℕ in atTop,
        ∃ (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → K),
          ∑ i, U i = tpow T n ∧ soft w (fun i => p.val (L.pow n) (U i)) < n • b := by
  have hbound : ∀ x, ∃ C, ∀ t, envelope p hw (x * t) ≤ C * envelope p hw t := by
    intro x
    induction x using Obj.induct with
    | mk r => exact ⟨_, envelope_bound p hw r.lay r.val⟩
  obtain ⟨q, hq, hg⟩ := OrbitCone.extract (envelope_nonneg p hw) (envelope_one ..)
    hbound (chip L T)
  refine ⟨minorant hq, fun M U => ?_, fun M U => ?_, fun b hb => ?_⟩
  · rw [← (expW_strictMono hw).le_iff_le, expW_minorant]
    exact q_upper hq ..
  · rw [← (expW_strictMono hw).le_iff_le, expW_soft hw]
    simp only [expW_minorant]
    exact q_sum hq ..
  rw [← (expW_strictMono hw).lt_iff_lt, expW_minorant] at hb
  filter_upwards [hg _ hb] with n hn
  have he : chip (L.pow n) (tpow T n) = chip L T ^ n := (Raw.of L T).power_obj n
  rw [← expW_nsmul, ← he, envelope_chip, rate, hull] at hn
  obtain ⟨_, ⟨I, _, U, hU, rfl⟩, h⟩ := exists_lt_of_csInf_lt (offers_nonempty ..) hn
  refine ⟨I, inferInstance, U, hU, ?_⟩
  rwa [← (expW_strictMono hw).lt_iff_lt, expW_soft hw]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Envelope_Admissible
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Admissible flexible prices

For given cold price H and nonarchimedean absolute value v, we are
looking for prices dominated by the cost. Before establishing shared
label and direct-sum laws, we work with flexible prices satisfying
the sharp sum inequality. We show these admissible flexible prices
form a compact set and use multiplicative envelope extraction
to construct points in it.

Key result: we can choose such a point p and approximate a given
nonzero tensor T in the following way, for large n:
a cheaper tensor (than T^n, by δ per factor in H-price)
plus error at most exp(n*(p(T)-H(T)+2δ)).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor Flat Filter

variable {K : Type} [Field K] (H : ColdPrice K) {v : AbsoluteValue K ℝ}

/-- Below the raw cost associated to H, on every tensor. -/
def BelowCost (p : FlexPrice Plane v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → K),
    p.val L T ≤ H.val L T + logSup v T

/-- Below cost and satisfying the sharp sum inequality at every nonempty finite site set. -/
def Admissible (p : FlexPrice Plane v) : Prop :=
  BelowCost H p ∧ ∀ s : Finset Plane, s.Nonempty → p.Fold s (width s)

/-- Space of admissible flexible prices. -/
abbrev Points (v : AbsoluteValue K ℝ) := {p : FlexPrice Plane v // Admissible H p}

variable {p : FlexPrice Plane v} {s : Finset Plane} {w : ℝ}
  {X : Type} [Finite X]

/-- Being below cost implies domination by H on locally integral tensors. -/
lemma upper {H : ColdPrice K} (hp : BelowCost H p)
    (L : Layout Plane X) {T : X → K} (h : ∀ x, v (T x) ≤ 1) :
    p.val L T ≤ H.val L T :=
  (hp L T).trans (add_le_of_nonpos_right (logSup_nonpos v h))

/-- Shared-label pricing formula for H. -/
lemma cold_shared (hs : s.Nonempty) (I : Type) [Fintype I] [Nonempty I] :
    H.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) =
      ↑(width s * Real.log (Fintype.card I)) := by
  have := hs.to_subtype
  rw [H.val_shared, Nat.card_eq_fintype_card]
  simp

/-- Being below cost and some (arbitrarily crude) local sum bound
suffice for admissibility. -/
lemma admissible_of_crude {H : ColdPrice K} (hp : BelowCost H p)
    (hc : ∀ s : Finset Plane, s.Nonempty → p.Crude s) :
    Admissible H p := by
  refine ⟨hp, fun s hs => (hc s hs).fold_of_shared hs (H.width_nonneg _ hs) ?_⟩
  intro I _ _
  rw [← cold_shared H hs I]
  exact upper hp _ (fun _ => by unfold shared; split <;> simp)

lemma cold_fold (hs : s.Nonempty) (hw : width s ≤ w) :
    H.Fold s w := by
  have h : H.Fold s (width s) := fun hL T => H.val_sum_le_soft hs hL T
  have hn := H.width_nonneg s hs
  apply (h.crude hn).fold_of_shared hs (hn.trans hw)
  intro I _ _
  rw [cold_shared H hs I]
  exact WithBot.coe_le_coe.mpr <| mul_le_mul_of_nonneg_right hw
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))

/-- Split an inexpensive decomposition into cheap tensor plus small error. -/
lemma split (hv : IsNonarchimedean v) (hs : s.Nonempty)
    {L : Layout Plane X} (hL : L.supp ⊆ s) (hw : width s ≤ w)
    {I : Type} [Fintype I] (U : I → X → K) {a b : ℝ}
    (h : soft w (fun i => H.val L (U i) + logSup v (U i)) ≤ ↑(a + b)) :
    ∃ Z, H.val L Z ≤ ↑a ∧ logSup v ((∑ i, U i) - Z) ≤ ↑b := by
  -- Keep large-norm terms. Their costs cover H plus b, so their sum has H ≤ a.
  -- Discarding everything else is a small error, because of ultrametricity.
  let C : I → X → K := fun i => if ↑b ≤ logSup v (U i) then U i else 0
  refine ⟨∑ i, C i, ?_, ?_⟩
  · rw [WithBot.coe_add] at h
    apply WithBot.le_of_add_le_add_right (WithBot.coe_ne_bot (a := b))
    refine le_trans (add_le_add (cold_fold H hs hw hL C) le_rfl) ?_
    rw [← soft_add_const]
    refine le_trans (soft_mono ((H.width_nonneg _ hs).trans hw) ?_) h
    intro i
    dsimp only [C]
    split
    · exact add_le_add le_rfl ‹_›
    · simp
  · rw [← Finset.sum_sub_distrib]
    refine logSup_sum_le hv fun i => ?_
    dsimp only [C]
    split
    · rw [sub_self, (logSup_eq_bot ..).mpr rfl]; exact bot_le
    · rw [sub_zero]; exact le_of_not_ge ‹_›

/-- There exists an admissible flexible price witnessing a cheap
plus small decomposition along powers of the target tensor. -/
theorem exists_approx (hv : IsNonarchimedean v) (L : Layout Plane X)
    {T : X → K} (hT : T ≠ 0) :
    ∃ p : Points H v, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∃ Z, H.val (L.pow n) Z ≤ ↑(n * (H.real L T - δ)) ∧
        logSup v (tpow T n - Z) ≤ ↑(n * (p.val.real L T - H.real L T + 2 * δ)) := by
  -- Pick w large enough that H can recombine on the support.
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := fun _ hx =>
    Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx)
  obtain ⟨w, hw⟩ := exists_gt (width s)
  have hpos := (H.width_nonneg _ hs).trans_lt hw
  obtain ⟨p, hp, hf, hg⟩ := exists_minorant (cost hv H.toFlexPrice) hpos L T
  have hadm : Admissible H p := by
    refine admissible_of_crude hp fun s' _ => ?_
    have hfold : p.Fold s' w := fun _ U => hf _ U
    exact hfold.crude hpos.le
  refine ⟨⟨p, hadm⟩, fun δ hδ => ?_⟩
  have hb : p.val L T < ↑(p.real L T + δ) := by
    rw [p.val_eq_real L hT, WithBot.coe_lt_coe]
    exact lt_add_of_pos_right _ hδ
  filter_upwards [hg _ hb] with n hn
  obtain ⟨I, _, U, he, hU⟩ := hn
  rw [← he]
  apply split H hv hs ((L.supp_pow n).trans hL) hw.le
  refine hU.le.trans_eq ?_
  rw [← WithBot.coe_nsmul, nsmul_eq_mul]
  congr 1
  ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Height_Spec
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic obstruction: height inequality for finite places

This is the non-thermal intermediate claim used in deriving the
product-formula price. Informally, along tensor powers, errors of
strictly cheaper price can be ignored in the product formula (with
archimedean Euclidean norms of the given tensor itself, at all
infinite places of the field).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter

/-- Height obstruction at finite places. `a v` bounds, per tensor
factor, log size of the given tensor power at `v` modulo cheaper
tensors, with a saving `δ` per factor in price. -/
def ColdPrice.height
    {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) (a : s → ℝ) {δ : ℝ}, 0 < δ →
    (∃ᶠ n : ℕ in atTop,
      ∀ v : s, ∃ Z, H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
        ∀ x, v.val.abv ((tpow T n - Z) x) ≤ Real.exp (n * a v)) →
    0 ≤ (∑ v : s, v.val.place.weight * a v) + Price.arch T

/-- This cold price admits the usual TP upper bound (convenient for
access to results phrased for TP). TP uses log base 2. -/
def ColdPrice.tpUpper {K : Subfield ℂ} (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {L : Layout Plane X} {T : X → K} {p : ℝ},
    TP L (K.subtype ∘ T) p → H.val L T ≤ ↑(p * Real.log 2)

/-- Input to the thermalization argument. -/
def Price.HeightInput : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ H : ColdPrice K, H.height ∧ H.tpUpper

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Envelope_Score
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Product formula inequality for admissible flexible prices

Fix the setting for the product formula inequality: a cold price
with the height property, a finite set of finite places, and a
positive thermal parameter.

Our point space consists of a choice of admissible flexible price
for each selected place. Assertions provided by the height property,
applied to the decompositions coming from `exists_approx`, imply
that each nonzero integral test tensor gives a score (on our point
space), the desired product formula expression, that wins — i.e.
is nonnegative — somewhere.

This would be enough if our points were actual collections of
`Price`s. As it stands we don't have the direct sum **lower**
bound; in subsequent files we upgrade to that.

Some code for the rescaled absolute value adapted from
`OAI.NumberTheory.Transcendence.Arith.Place.Defs`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology

/-- Parameters setting the stage for the product formula inequality at a number field:
a cold price with the height property, a finite set of finite places,
and a positive thermal parameter. -/
structure Setting (K : Type) [Field K] [NumberField K] where
  H : ColdPrice K
  height : H.height
  s : Finset (FinPlace K)
  t : ℝ
  pos : 0 < t

variable {K : Type} [Field K] [NumberField K]

namespace Setting

variable (C : Setting K)

section
variable (v : C.s)

lemma ultra_aux : IsNonarchimedean (fun x => v.val.abv x ^ C.t) := by
  intro x y
  rcases le_max_iff.mp (v.val.isNonarchimedean x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)

/-- The absolute value at a selected place, raised to the thermal parameter. -/
def av : AbsoluteValue K ℝ where
  toFun x := v.val.abv x ^ C.t
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.val.abv.nonneg _) (v.val.abv.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.val.abv.nonneg _) _
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.val.abv.nonneg _), C.pos.ne']
  add_le' _ _ := (C.ultra_aux v).add_le (fun _ => Real.rpow_nonneg (v.val.abv.nonneg _) _)

lemma av_apply (x : K) : C.av v x = v.val.abv x ^ C.t := rfl

lemma ultra : IsNonarchimedean (C.av v) := C.ultra_aux v

lemma av_bound {x : K} {b : ℝ} (h : logBot (C.av v x) ≤ ↑b) :
    v.val.abv x ≤ Real.exp (b / C.t) := by
  rw [← Real.rpow_le_rpow_iff (v.val.abv.nonneg _) (Real.exp_pos _).le C.pos,
    ← Real.exp_mul, div_mul_cancel₀ _ C.pos.ne', ← C.av_apply]
  rwa [← logBot_le_logBot ((C.av v).nonneg _) (Real.exp_pos _).le, logBot_exp]

end

/-- Our compact point space. -/
abbrev Space := (v : C.s) → Points C.H (C.av v)

variable {X Y : Type} [Finite X] [Finite Y]

/-- The gap between a local price and H on a test tensor.
Nonpositive for integral tests; we will use this on wires. -/
def gap (L : Layout Plane X) (T : X → K) (v : C.s) (p : C.Space) :=
  (p v).val.real L T - C.H.real L T

/-- Weighted sum of local price gaps at our finite places. -/
def balance (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  ∑ v : C.s, v.val.place.weight * C.gap L T v p

/-- The balance plus arch contribution (the product formula quantity). -/
def score (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  C.balance L T p + C.t * Price.arch T

@[fun_prop]
lemma continuous_balance (L : Layout Plane X) (T) : Continuous (C.balance L T) := by
  unfold balance gap
  fun_prop

@[fun_prop]
lemma continuous_score (L : Layout Plane X) (T) : Continuous (C.score L T) :=
  (C.continuous_balance ..).add continuous_const

lemma score_tmul (L : Layout Plane X) (M : Layout Plane Y)
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    C.score (L.prod M) (tmul T U) = C.score L T + C.score M U := by
  funext p
  have add (v) : C.gap (L.prod M) (tmul T U) v p = C.gap L T v p + C.gap M U v p := by
    unfold gap
    rw [(p v).val.real_tmul L M hT hU, C.H.real_tmul L M hT hU, add_sub_add_comm]
  simp only [Pi.add_apply, score, balance, add, Price.arch_tmul hT hU,
    mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

/-- Scores for nonzero integral test tensors, an additive monoid. -/
def scores : AddSubmonoid (C.Space → ℝ) where
  carrier := {f | ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (T : X → K),
    T ≠ 0 ∧ (∀ x, IsIntegral ℤ (T x)) ∧ C.score L T = f}
  add_mem' := by
    rintro _ _ ⟨X, _, L, T, hT, ht, rfl⟩ ⟨Y, _, M, U, hU, hu, rfl⟩
    exact ⟨_, inferInstance, L.prod M, tmul T U, tmul_ne_zero hT hU,
      fun _ => (ht _).mul (hu _), C.score_tmul L M hT hU⟩
  zero_mem' := by
    refine ⟨Unit, inferInstance, .subsingle _ _, 1, one_ne_zero, fun _ => isIntegral_one, ?_⟩
    funext p
    rw [score, Price.arch_unit, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [gap, FlexPrice.real, FlexPrice.real, show (1 : Unit → K) = fun _ => 1 from rfl,
      (p v).val.val_one, C.H.val_one, sub_self, mul_zero]

/-- Each score is nonnegative somewhere. This is the one application of height. -/
theorem win {f : C.Space → ℝ} (hf : f ∈ C.scores) : ∃ p, 0 ≤ f p := by
  obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
  choose p hp using fun v => exists_approx C.H (C.ultra v) L hT
  refine ⟨p, ?_⟩
  let g := C.gap L T
  let a (δ : ℝ) (v : C.s) := (g v p + 2 * δ) / C.t
  let b (δ : ℝ) := (∑ v : C.s, v.val.place.weight * a δ v) + Price.arch T
  have eq : C.score L T p = C.t * b 0 := by
    unfold score balance b
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [a, g]
    rw [mul_zero, add_zero, mul_left_comm, mul_div_cancel₀ _ C.pos.ne']
  rw [eq]
  have cb : Continuous b := by unfold b a; fun_prop
  refine mul_nonneg C.pos.le (ge_of_tendsto (cb.continuousWithinAt (s := Set.Ioi 0)) ?_)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  -- Height applies simultaneously at all selected places.
  apply C.height L hT ht C.s (a δ) hδ
  refine Eventually.frequently (eventually_all.mpr fun v => ?_)
  filter_upwards [hp v δ hδ] with n hn
  obtain ⟨Z, hZ, he⟩ := hn
  refine ⟨Z, hZ, fun x => ?_⟩
  dsimp only [a]
  rw [← mul_div_assoc]
  exact C.av_bound v ((entry_le_logSup ..).trans he)

end Setting
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Envelope_Wire
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire calibration by concatenation

Given a test tensor, we select a point winning on it (the product
formula inequality) while simultaneously attaining the correct
prices on **all wires**, at all places under consideration.

Use the spending trick of
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection`.
We have a compact point space and a family of winning-somewhere
scores, both equipped with translation actions. To select such a
point, it suffices to check that the (nonpositive) balance of a wire
is spendable: some sum of translates dominates a score, with
error arbitrarily small per term. Indeed take n copies exactly
end-to-end; the sum dominates the balance of one long wire
because of concatenation and additivity of distance. To pay also
for its archimedean contribution to the score is a bounded
additional cost (independent of n).

Our point transition here differs from using a single
translation-invariant local price; we use an entire compact space
of candidates acted on by all translations.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K]

namespace FlexPrice

variable {S R : Type} {v : AbsoluteValue K ℝ} (p : FlexPrice S v)

/-- Pull back a flexible price along a function on sites. -/
@[expose] def onSites (f : R → S) : FlexPrice R v where
  val L T := p.val (L.map f) T
  ultra := p.ultra
  val_eq_bot := p.val_eq_bot
  val_tmul L M T U := by rw [Layout.map_prod, p.val_tmul]
  val_smul L c T := p.val_smul ..
  mono_kernel hk hi he := p.mono_kernel (by rw [← Layout.map_prod]; exact hk.map f) hi he

end FlexPrice

namespace Envelope

variable {v : AbsoluteValue K ℝ} {H : ColdPrice K}

/-- Wire prices are attained in full. -/
@[expose] def WireTight (H : ColdPrice K) (p : FlexPrice Plane v) : Prop :=
  ∀ (a b : Plane) (X : Type) [Finite X] [Nonempty X],
    p.val (Layout.wire a b X) (wire X K) = H.val (Layout.wire a b X) (wire X K)

lemma val_wire (H : ColdPrice K) (a b : Plane) (X : Type) [Finite X] [Nonempty X] :
    H.val (Layout.wire a b X) (wire X K) = ↑(dist a b * Real.log (Nat.card X)) := by
  rw [H.val_wire, Flat.Cap.width_pair]

end Envelope
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Flat_Upgrade
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upgrade to wires

An asymptotically lossless relaying procedure on powers of tensors.
We show that the price of labels in a tight profile is given exactly
by mean width. Crucially, the relay uses integral coefficients with
controlled magnitude, so we can later transport mesh obstructions
with acceptable tolerances.

The atomic step is a cap (see Geometry and Mask): add a site to
a label and simultaneously extract a wire, paying the change in
prescribed cost via TP.

To upgrade, add two sufficiently far opposite points then drop the
original label sites, leaving only wires. This suffices by geometry
of width in the plane.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter
open scoped Classical

namespace Reso

variable {A B C : Reso} {p q b c : ℝ} {J : Type} [Fintype J] [DecidableEq J]

def price (v : Profile) (A : Reso) := v.ρ A.L A.T

/-! ### Reduction to wires -/

lemma price_mul (A B : Reso) (v : Profile) : (A.mul B).price v = A.price v * B.price v :=
  v.mul A.L B.L A.T B.T

end Reso

open Reso

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Envelope_Relay
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From wire tightness to shared-label tightness

Use the planar geometry relay construction of
`OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade` (also the source of some of the code).
These relays have controlled TP cost for their kernels. As the
kernel entries are integers, they are both defined over our subfield
and locally integral; hence for a price below cost we have
`p(kernel) ≤ H(kernel) ≤ TP bound`.

The relays imply (for wire-tight prices) that the slack of a shared
label cannot decrease along a cap chain. By the planar geometry, it
can then be bounded above by the slack of a wire plus arbitrarily
little, as in the cited file.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor Flat Flat.Cap

variable {K : Subfield ℂ} {H : ColdPrice K} {v : AbsoluteValue K ℝ} {p : FlexPrice Plane v}

/-- A complex tensor is defined over K with given price (in bits). -/
def Priced (p : FlexPrice Plane v) (A : Reso) (x : ℝ) : Prop :=
  ∃ T : A.X → K, (∀ i, K.subtype (T i) = A.T i) ∧ p.val A.L T = ↑(x * Real.log 2)

variable {A B : Reso} {x y : ℝ}

lemma Priced.mul (h : Priced p A x) (g : Priced p B y) :
    Priced p (A.mul B) (x + y) := by
  obtain ⟨T, ht, hx⟩ := h
  obtain ⟨U, hu, hy⟩ := g
  unfold Reso.mul
  refine ⟨tmul T U, fun i => ?_, ?_⟩
  · simp only [tmul_apply, map_mul, ht, hu]
  · dsimp only
    rw [p.val_tmul, hx, hy, add_mul, WithBot.coe_add]

lemma Priced.pow (h : Priced p A x) (n : ℕ) : Priced p (A.pow n) (x * n) := by
  obtain ⟨T, ht, hx⟩ := h
  refine ⟨tpow T n, fun i => ?_, ?_⟩
  · change (Fin n → A.X) at i
    change K.subtype (tpow T n i) = tpow A.T n i
    simp only [tpow_apply, map_prod, ht]
  · change p.val (A.L.pow n) _ = _
    rw [p.val_tpow, hx, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_comm x (n : ℝ), mul_assoc]

lemma relay_le (htp : H.tpUpper) (hp : BelowCost H p)
    (ha : Priced p A x) (hb : Priced p B y)
    {r b : ℝ} (h : A.Gives B r b) : y ≤ x + r := by
  obtain ⟨T, ht, hx⟩ := ha
  obtain ⟨U, hu, hy⟩ := hb
  obtain ⟨R⟩ := h
  choose f hf using fun i => (show ∃ n : ℤ, (n : ℂ) = R.k i from R.int i)
  let k := fun i => (f i : K)
  have hk (i) : K.subtype (k i) = R.k i := (map_intCast _ _).trans (hf i)
  have hk_le : p.val (A.L.prod B.L) k ≤ ↑(r * Real.log 2) := by
    have hi (i) : v (k i) ≤ 1 := p.ultra.apply_intCast_le_one
    refine (upper hp _ hi).trans (htp ?_)
    rw [show K.subtype ∘ k = R.k from funext hk]
    exact R.budget
  rw [← mul_le_mul_iff_left₀ log_two, add_mul, ← WithBot.coe_le_coe,
    WithBot.coe_add, ← hx, ← hy]
  refine le_trans ?_ (add_le_add le_rfl hk_le)
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract A.L (fun z => (z.2, z.2, z.1)) (fun _ => 1)
    (fun _ _ _ e => ⟨e.2, e.2, e.1⟩) (Layout.pure_const ..) (by simp) (fun y => ?_)
  apply K.subtype.injective
  simp only [mul_one, tmul_apply, map_sum, map_mul, ht, hk, hu, R.send]

variable (I : Type) [Fintype I] [Nonempty I] {s t : Finset Plane}

def price (p : FlexPrice Plane v) (s : Finset Plane) : ℝ :=
  p.real (sh s I) (shared s I K) / Real.log 2

lemma price_val (p : FlexPrice Plane v) (s : Finset Plane) :
    p.val (sh s I) (shared s I K) = ↑(price I p s * Real.log 2) := by
  rw [price, div_mul_cancel₀ _ log_two.ne']
  apply p.val_eq_real _ (Function.ne_iff.mpr ⟨(fun _ => Classical.arbitrary I), ?_⟩)
  simp [shared]

lemma label_priced (p : FlexPrice Plane v) (s : Finset Plane) :
    Priced p (label s I) (price I p s) :=
  ⟨_, fun i => by simp [label, shared, apply_ite K.subtype], price_val I p s⟩

lemma edge_priced (hw : WireTight H p) (a b : Plane) :
    Priced p (edge a b I) (dist a b * bits I) := by
  refine ⟨wire I K, fun i => ?_, ?_⟩
  · simp [edge, wire, apply_ite K.subtype]
  · unfold edge
    dsimp only
    rw [hw, val_wire, mul_assoc, bits_mul, Nat.card_eq_fintype_card]

def slack (p : FlexPrice Plane v) (s : Finset Plane) :=
  width s * bits I - price I p s

variable (htp : H.tpUpper) (hp : BelowCost H p) (hw : WireTight H p)
include htp hp hw

-- Along a step, the cap relay cost (up to ε per copy) is
-- the nominal increase in label price plus the wire price.
-- Since the output wire price is attained, the actual
-- increase in label price can then be bounded by the nominal one.
lemma slack_chain {k : ℕ} (h : Chain s t k) :
    slack I p s ≤ slack I p t := by
  induction h with
  | refl => exact le_rfl
  | @cons s t _ a b _ _ step _ ih =>
    apply le_trans _ ih
    refine le_of_forall_pos_le_add (fun ε he => ?_)
    obtain ⟨n, hn, relay⟩ := ((Filter.eventually_gt_atTop 0).and (step.relay I he)).exists
    have hb := relay_le htp hp ((label_priced I p s).pow n)
      (((label_priced I p t).pow n).mul ((edge_priced I hw a b).pow n)) relay
    rw [← add_mul, ← add_mul, mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hn)] at hb
    unfold slack
    linear_combination hb - bits I * step.exact_gain

/-- Wire tightness and cost domination give the shared-label lower bound. -/
theorem le_shared (hs : s.Nonempty) :
    ↑(width s * Real.log (Fintype.card I)) ≤
      p.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) := by
  change _ ≤ p.val (sh s I) _
  rw [price_val, ← bits_mul, ← mul_assoc, WithBot.coe_le_coe, mul_le_mul_iff_left₀ log_two]
  change width s * bits I ≤ price I p s
  -- Grow s to u including two sufficiently far opposite points.
  -- Dropping to a wire between those points shows slack at u is small.
  suffices slack I p s ≤ 0 from sub_nonpos.mp this
  refine le_of_forall_pos_le_add fun δ hd => ?_
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hu⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  change width u ≤ _ at hu
  have c₁ : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c₂ : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    intro x hx
    rw [norm_neg]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    exact (hz x hx).le
  refine (slack_chain I htp hp hw c₁).trans ((slack_chain I htp hp hw c₂).trans ?_)
  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Reso.Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have hl := relay_le htp hp (label_priced I p u) (edge_priced I hw (-z) z) drop
  unfold slack
  linarith only [mul_le_mul_of_nonneg_right hu hb, hl, he, hm]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Height_ArchOnly
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor

variable {K : Type} [Field K] [NumberField K]

/-- No nonzero integral tensor can, on **all powers**, be written
as an archimedean-small tensor plus a cheaper tensor (both exponential
savings). We only need the version with savings of one nat per tensor
factor. -/
def ArchOnly (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
      ¬ ∀ n : ℕ, ∃ E Z, tpow T n = E + Z ∧
        (∀ w, archEu w E ≤ Real.exp (-n)) ∧
        H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - 1))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Restrict
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_eq_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field restriction of prices
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K A X : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ}

/-- Restriction of a cold price to any subfield. -/
def ColdPrice.restrict (P : ColdPrice A) (i : K →+* A) : ColdPrice K where
  toPrice := P.toPrice.restrict i (by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [trivAV_eq_one ((map_ne_zero_iff i i.injective).mpr hx), trivAV_eq_one hx])
  hom L T _ ha := P.hom L (i ∘ T) ha

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Below
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sets of places above finite primes
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]

/-- Finite places over `p`. -/
def pPlaces (p : ℕ) : Finset (FinPlace K) :=
  (FinPlace.finite_resPrime K p).toFinset

variable {K}

@[simp] lemma mem_pPlaces {v : FinPlace K} {p : ℕ} :
    v ∈ pPlaces K p ↔ v.resPrime.val = p :=
  Set.Finite.mem_toFinset _

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Schanuel_TensorPrice_Labels
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y J : Type}

namespace Price

variable [Finite I] [Finite J] [Finite X] (p : Price K S)

/-- Width is price per bit (adapt Profile.sh_eq). -/
lemma label [Nonempty X] (g : I → S) :
    p (Raw.label K g X).obj = p.width g * bits X := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt
    (p.width g / |p (Raw.label K g X).obj - p.width g * bits X|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits X⌋₊
  have lo : (m:ℝ) ≤ n * bits X :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits X ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * p.width g ≤ n * p (Raw.label K g X).obj := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  have h2 : n * p (Raw.label K g X).obj ≤ ↑(m + 1 : ℕ) * p.width g := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (p.width_nonneg g),
    mul_le_mul_of_nonneg_right hi (p.width_nonneg g)]

lemma edge [Nonempty X] (a b : S) :
    p (Raw.edge K a b X).obj = p.d a b * bits X := by
  rw [d,Raw.edge_label,Raw.edge_label,p.label]
  rfl

end Price

/-! ### Shared selection -/

/-! ### The power unit and comparison -/

/-! ### Motion

Given separating functions that work concurrently as local
observables in the old and new layouts, ship all of them.
-/

/-! ### Sharp shared-label summation -/

section Sum
variable [Finite I] [Finite X] [Fintype J] [Nonempty J]

namespace Price
variable (p : Price K S)

lemma sum_hit (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (z : (Raw.of L (∑ j, t j)).obj ≠ 0) :
    ∃ j, (Raw.of L (t j)).obj ≠ 0 ∧
      p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  have hn : ∃ j, t j ≠ 0 := by
    by_contra! k
    exact Raw.obj_ne.mp z (show ∑ j, t j = _ from Finset.sum_eq_zero (fun _ _ => k _))
  obtain ⟨i,hi⟩ := hn
  let y (j) := (Raw.of L (t j)).obj * (Raw.label K g J).obj
  let V : Menu K S := ⟨Set.range y, Set.finite_range _,
    y i, Set.mem_range_self _, mul_ne_zero (Raw.obj_ne.mpr hi) (Raw.label_ne _ _ _)⟩
  obtain ⟨_,⟨j,rfl⟩,hz,e⟩ := p.pay_achieve V
  obtain ⟨_,hx,k⟩ := p.tx V.finite V.live
    (tx_sum L t g h _ V.live (fun _ => Set.mem_range_self _))
  rw [← p.label]
  exact ⟨j,(mul_ne_zero_iff.mp hz).1,
    k.trans ((p.le_pay hx).trans (e.le.trans (p.mul_le _ _)))⟩

lemma summation (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  by_cases z : (Raw.of L (∑ j, t j)).obj = 0
  · rw [z,p.zero]
    exact ⟨Classical.ofNonempty,
      add_nonneg (p.nonneg _) (mul_nonneg (p.width_nonneg _) (bits_nonneg _))⟩
  obtain ⟨_,_,b⟩ := p.sum_hit L t g h z
  exact ⟨_,b⟩

end Price

end Sum

/-! ### Wire laws in the complex case -/
open WireGeometry

def Price.logPrice [Finite S] (p : Price ℂ S) : LogPrice S where
  val L T := p (Raw.of L T).obj
  d := p.d
  penalty := p.width id
  penalty_nonneg := p.width_nonneg _
  restriction _ h := p.res (Obj.res_obj.mpr h)
  prod L M T U h k := p.mul (x := (Raw.of L T).obj) (y := (Raw.of M U).obj) (Raw.obj_ne.mpr h) (Raw.obj_ne.mpr k)
  pow L T _ n := by
    change p ((Raw.of L T).power n).obj = _
    rw [Raw.power_obj,p.pow]
  wire _ _ _ _ _ := p.edge _ _
  add {X} _ L {T U} _ _ _ := by
    obtain ⟨j,b⟩ := p.summation L (fun b : Bool => if b then T else U) id (by simp)
    simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
    apply b.trans
    split
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_GrammarSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Disk compression for the crossing obstruction

This part adapts the framed-map compression and diagonal theorem in
*Exponential approximate stabilizer rank and Pauli tests for product states*.
Compare the earlier planar-map architecture under
`OAI/LinearAlgebra/SpectralBooks`. Two changes:
* The patch rule is modular here (numerics adapted from
  *Robust Euclidean tensor costs and coefficient lower bounds for arithmetic circuits*).
* We use a grammar generating open disk maps via balanced multisets of finite local
  records. This gives a particularly simple interface on the computation side,
  without isomorphism classes or multiplicity factors.

This file states the compression theorem. It is a pointwise statement, for any tuple
of small disk maps ("slabs") and any setting of all their terminal bits, and for *one*
external dyadic factor on the whole tuple. It applies even if the tuple is assembled
from terms in some larger sum. The compressed data works for all such evaluations
(only a bound on the total number of terminals is fixed).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Grammar

end Grammar

/-- Assembly node. -/
def PatchImpliesCompression : Prop := PatchRule → HasCompression

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DSLGrid
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

namespace LoomGrid

variable {n m b : ℕ}

/-- Horizontal and vertical edges. -/
def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j

@[simp] theorem turn_up_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((0,j),0) = ((0,j),0) := by simp [turn]

@[simp] theorem turn_up (i : Fin n) (j : Fin (m+1)) :
    turn ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [turn]

@[simp] theorem turn_right_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [turn]

@[simp] theorem turn_right (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [turn]

@[simp] theorem turn_down_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [turn]

@[simp] theorem turn_down (i : Fin n) (j : Fin (m+1)) :
    turn ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [turn]

@[simp] theorem turn_left_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,0),3) = ((i,0),3) := by simp [turn]

@[simp] theorem turn_left (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [turn]

def grid (n m : ℕ) : Map (V n m) where
  flip := turn
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp
    · cases j using Fin.lastCases <;> simp
    · cases i using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp

@[simp] theorem flip : (grid n m).flip = turn := rfl

theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        apply ih.trans
        simpa using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')

/-! ### Disk calculation by sweeping rows -/

section

open Map

theorem cell_glue (u r d l : _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (closed : u + r + d + l = 0)
    (X : List _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, h, add_comm, add_left_comm]

theorem row_sweep (u r d l : Fin (m+1) → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane)
    (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc)
    (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero =>
    simpa [List.ofFn_succ] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs

theorem area_prefix {t : ℕ} (f : Fin t → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (hb : b ≤ t)
    (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn (fun j => f (Fin.castLE hb j))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : List.ofFn (fun j => f (Fin.natAdd b j)) = List.replicate k 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
    rintro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact h _ (Nat.le_add_right ..)
  rw [List.ofFn_add, he, area_append]
  simp

def start (hb : b ≤ m+1) (k : Fin b) : V n m :=
  (0, Fin.castLE hb k)

theorem disk (hb : b ≤ m+1) :
    (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by
    simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp)
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp)
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rw [sub_eq_add_neg]
    exact ha
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp))]
    simp
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp)
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  subst j
  exact Nat.not_lt_of_ge hj k.isLt

end

def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none

theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · unfold terminal
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact Prod.ext (by rename_i h'; exact h'.1) rfl
    · simp
  · rintro rfl
    simp [terminal, start]

theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    rw [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))]
    exact disk hb

/-! ### Installing a loom -/

variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)

abbrev State (v : V n m) :=
  {q : Bool × L.Word // L.ok v.1 v.2 q.1 q.2}

/-- Carry column word on vertical edges, row bit on horizontal edges. -/
def label {v : V n m} (s : State L v) (p : Port) : ℕ :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1

def rule (v : V n m) : LocalRule where
  state := State L v
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1

def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2

def run (a : α) : ∀ v, State L v :=
  fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩

def valid (u : ∀ v, State L v) : Prop :=
  (grid n m).Match (LocalRule.messages (rule L) u)

end LoomGrid

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

theorem rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl

def face (G : Map V) : Equiv.Perm (Dart V) :=
  G.involutive.toPerm.trans rot

theorem face_apply (G : Map V) (d : Dart V) :
    face G d = rot (G.flip d) := rfl

namespace Net

variable {b : ℕ} (n : Net V b)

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

theorem D_injective [NeZero b] : Injective n.D := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h₀ : c.val (n.t 0) = 0 := congrArg Prod.snd hc
  have h (d : Dart V) : c.val (rot d) = c.val d :=
    sub_eq_zero.mp (congrArg (fun p => p.1.val.val d) hc)
  have hp' (v : V) : ∀ p : Port, c.val (v,p) = c.val (v,0) := by
    exact cycle_induction rfl (fun p ih => (h (v,p)).trans ih)
  have hp (d : Dart V) : c.val d = c.val (d.1,0) := hp' _ _
  refine Subtype.ext (funext fun d => ?_)
  change c.val d = 0
  rw [← h₀, hp d, hp (n.t 0)]
  refine (n.conn _ _).const (fun v => c.val (v,0)) ?_
  intro d
  by_cases hd : d ∈ n.boundary
  · rw [n.fixed_of_mem d hd]
  · rw [← hp d, ← hp (n.g.flip d), ← n.cross c hd, h]

section Area

variable [Fintype V]

theorem totalFormula (x y c : Dart V → ℚ) (hc : deriv c = x)
    (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = ∑ d, (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := area_formula (fun p => x (v,p)) _ (fun p => c (v,p))
    (fun p => congrFun hc (v,p)) (hy.sum v)
  simpa [vertexArea, Port, List.ofFn_succ] using this

variable [NeZero b]

def Follows (c : Dart V → ℚ) :=
  ∀ i, c (face n.g (n.t i)) = c (n.t (i+1))

theorem integrate (h : n.g.Disk n.boundary) (x : Dart V → ℚ)
    (hx : n.g.Flow n.boundary x) (r : ℚ) :
    ∃ c : n.C, deriv c.val = x ∧ c.val (n.t 0) = r ∧ n.Follows c.val := by
  obtain ⟨c, hc⟩ : ∃ c, deriv c = x := by
    choose p hp using fun v => potential_exists _ (hx.sum v)
    exact ⟨fun d => p d.1 d.2, funext (fun d => hp _ _)⟩
  have hc' (d : Dart V) : c (rot d) - c d = x d := congrFun hc d
  obtain ⟨z,hz⟩ := potential_exists (fun i => x (n.t i)) (n.boundarySum hx)
  let a (d : Dart V) := 2*c d + x d
  let w (i : Fin b) := 2*z i + x (n.t i)
  have hd (y : n.A) (hy' : n.B y = 0) : n.discrepancy a w y = 0 := by
    have hy := (n.flow_iff y).mpr hy'
    let u (d : Dart V) := (x d, y.val d)
    have hu : n.g.Flow n.boundary u := by
      constructor
      · intro v
        ext <;> simp [u,Prod.fst_sum,Prod.snd_sum,hx.sum,hy.sum]
      · intro d dmem; exact Prod.ext (hx.neg d dmem) (hy.neg d dmem)
    exact sub_eq_zero.mpr <| (n.totalFormula _ _ _ hc hy).symm.trans <|
      (h u hu).trans (n.outerFormula _ _ _ hz hy)
  obtain ⟨s, hs, he⟩ := n.exact_discrepancy a w hd
  dsimp [a,w] at hs he
  let c' (d : Dart V) := c d - s d.1/2 + (r-z 0)
  have mem : c' ∈ n.C := by
    intro d hnot
    rw [face_apply]
    have hr (d : Dart V) : (rot d).1 = d.1 := rfl
    simp only [c', hr]
    linear_combination hc' (n.g.flip d) - he d / 2 + hx.neg d hnot / 2
  have trace (i : Fin b) : c' (n.t i) = z i + (r-z 0) := by
    dsimp [c']; linear_combination hs i / 2
  have gradient (d : Dart V) : c' (rot d) - c' d = x d := by
    simpa [c', rot_apply] using hc' d
  refine ⟨⟨c',mem⟩, funext gradient, ?_, ?_⟩
  · change c' (n.t 0) = r
    rw [trace]; ring
  · intro i
    rw [face_apply, n.fixed]
    change c' (rot (n.t i)) = c' (n.t (i+1))
    linear_combination gradient (n.t i) + trace i - trace (i+1) - hz i

theorem integrated_area (c : n.C) (hf : n.Follows c.val)
    (x y : Dart V → ℚ) (hx : deriv c.val = x) (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = area (n.boundary.map fun d => (x d,y d)) := by
  subst x
  let z (i : Fin b) := c.val (n.t i)
  have hz (i : Fin b) : z (i+1) - z i = deriv c.val (n.t i) := by
    simp [z, ← hf i, face_apply, n.fixed, deriv]
  rw [n.totalFormula _ _ _ rfl hy, n.outerFormula _ _ _ hz hy]
  let f d := (2*c.val d + deriv c.val d)*y d
  have hn (d : Dart V) (hd : d ∉ n.boundary) : f (n.g.flip d) = - f d := by
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp only [f, hy.neg d hd, deriv, h, n.cross c hd]
    ring
  have hs := sum_boundary_eq n.nodup n.fixed_of_mem hn
  rw [← Fintype.sum_prod_type, boundary, List.map_ofFn, List.sum_ofFn] at hs
  exact hs.symm

theorem disk_iff :
    n.g.Disk n.boundary ↔ Surjective n.D ∧ ∀ c : n.C, n.Follows c.val := by
  constructor
  · intro h
    have g (p : LinearMap.ker n.B × ℚ) : ∃ c, n.D c = p ∧ n.Follows c.val := by
      obtain ⟨c,h₁,h₂,h₃⟩ := n.integrate h _ ((n.flow_iff p.1.val).mpr p.1.property) p.2
      exact ⟨c, Prod.ext (Subtype.ext <| Subtype.ext h₁) h₂, h₃⟩
    refine ⟨fun p => ?_, fun c => ?_⟩
    · obtain ⟨c,hc,_⟩ := g p; exact ⟨c,hc⟩
    · obtain ⟨c',hc',hf⟩ := g (n.D c)
      rwa [← n.D_injective hc']
  · rintro ⟨hs,hf⟩ u hu
    have hx : n.g.Flow n.boundary (fun d => (u d).1) :=
      ⟨fun v => by rw [← Prod.fst_sum,hu.sum]; rfl, fun d hd => congrArg Prod.fst (hu.neg d hd)⟩
    have hy : n.g.Flow n.boundary (fun d => (u d).2) :=
      ⟨fun v => by rw [← Prod.snd_sum,hu.sum]; rfl, fun d hd => congrArg Prod.snd (hu.neg d hd)⟩
    obtain ⟨c,hc⟩ := hs (n.toFlow hx,0)
    exact n.integrated_area c (hf c) _ _ (congrArg (fun p => p.1.val.val) hc) hy

end Area

theorem criterion [NeZero b] [Fintype V] :
    n.g.Disk n.boundary ↔
      (finrank ℚ n.C + Nat.card V = finrank ℚ n.A + 1) ∧
      (∀ c : n.C, n.Follows c.val) := by
  rw [disk_iff]
  apply and_congr_left'
  have hh := surj_iff (U := n.C) (W := LinearMap.ker n.B) n.D n.D_injective
  rw [hh, ← n.B.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr n.B_surjective, finrank_top, finrank_pi,
    Nat.card_eq_fintype_card]
  omega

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

theorem criterion_runs [Fintype V] :
    n.g.Disk n.boundary ↔
      (Nat.card {d // r.root d = d} + Nat.card V =
       Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d)} + 1) ∧
      r.Ordered := by
  rw [criterion, n.finrank_C r perm mark, n.follows_iff r perm mark,
    n.finrank_A r.key r.inj (fun d => r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d))]
  simp [n.marked r mark]

end Net

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

section Data

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)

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

variable [NeZero b]

section Proof

variable [Fintype V] (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)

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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_GrammarZipper
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

/-- Inputs on a list of boundary legs. -/
abbrev Bdy (w s : ℕ) := Fin s → Msg w

variable {w s : ℕ}

def send (a : Msg w) : Signal := (a.1, a.2)
def encode (x : Bdy w s) : Fin s → Signal := send ∘ x

variable {d : ℕ}

/-- A table with output index of bit width `d`, realized on a list of inputs. -/
def Decoder (l : List (Fin s)) (M : Bdy w s → Label d → ℤ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (A : Network V) (p : Dart V) (t : List (Dart V)),
    A.Good (p::t) ∧
    (∀ v, (A.rule v).Small (3*d + 2*w)) ∧
    (∀ a, A.msg a p ∈ Set.range (@diag d)) ∧
    t.length = l.length ∧
    Nat.card V + 1 ≤ 2*l.length ∧
    ∀ x i, A.eval (p::t) (diag i :: l.map (encode x)) = M x i

/-! ## Cut compression -/

def splice (l : List (Fin s)) (x y : Bdy w s) : Bdy w s :=
  fun i => if i ∈ l then x i else y i

/-- At the given cut, a list of representative inputs generates every
slice with coefficients in {-1,0,1}. -/
def Spanned (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ rep : Label d → Bdy w s, ∀ x, ∃ c : Label d → ℤ,
    (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * c i

def Thin (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ (rep : Label d → Bdy w s) (M : Bdy w s → Label d → ℤ),
    Decoder l M ∧ ∀ x z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * M x i

variable {τ : Bdy w s → ℤ}

def Piece.term (t : Piece s) (x : Bdy w s) : ℝ := (2:ℝ)^t.e * (t.eval (encode x) : ℝ)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchPolygon
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable {X Y : Space} {α β : Type}

variable {N : ℕ}

variable {e : Edge N}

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

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchUncross
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable {N w s k : ℕ}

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

def aux : Space :=
  (Space.atom (Color t) spt.q.a).prod
    ((Space.atom (Color t) spt.q.b).prod
      ((Space.atom (Color t) spt.q.c).prod (Space.atom (Color t) spt.q.d)))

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

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchStraighten
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

open Filter

namespace Polygon

open Crossing

variable {N w s k C B : ℕ}

def Approx (P : Polygon N w s) (n d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (t i).small (1000*w)) ∧
    ∀ x, Almost n (P.eval x) (∑ i, (t i).term x)

end Polygon
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseA
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

abbrev Comp (slab : Slab s.arity) :=
  Grammar.Compression s z 100 (fun _ : Unit => slab)

variable {slab : Slab s.arity} (c : Comp slab)

abbrev bus : Bus s where
  D := c.D
  kit := c.kit ()
  gate := c.costGate

def Works (slab : Slab s.arity) (F : Host s) : Prop :=
  ∀ u, slab.value (s.ask u) = F.run u

end PhaseA

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

/-! ## Encoding budget and profile entropy -/

variable {s}

namespace Starter

variable (A : Starter s)

set_option maxRecDepth 4000000 in
theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1)))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 5))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

end Starter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseBSlabs
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

namespace Starter

variable (A : Starter s)

/-! ## Slab inputs -/

abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
abbrev Guess (n : Index s) := A.Field n × A.Vec

variable (n : Index s)

abbrev codec : Codec (A.Guess n) :=
  (A.data.key.prod (.pi fun _ => A.packetCodec)).prod (.pi fun _ => A.data.row.option)

def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩

def wt (g : A.Guess n) : ℤ :=
  if A.Pass (A.job n g) g.2 then A.weights (contents g.2) else 0

/-! ## Canonical formatting -/

/-! ## Summary check

A zero test on one big collection of sparse emissions:
those from all rows minus those from all packets.
-/

/-! ## Grid compilation -/

end Starter

/-! ## The compressed stage -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

/-- Anchor position in every slot. -/
def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩

namespace Starter

variable (A : Starter s)

abbrev Worker := A.Key × Index s
def worker (j : A.Job) : A.Worker := (j.key, j.index)

def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)

end Starter

namespace Stage

variable {A : Starter s}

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

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseBOutput
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
  {A : Starter s}

variable (p : A.Profile)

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

abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))

/-! ### Gate fees -/

/-! ### Local checks -/

/-! ### Exterior charges -/

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end


