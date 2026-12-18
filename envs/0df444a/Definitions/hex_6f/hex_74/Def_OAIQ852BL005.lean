-- Prove2me | Definitions.hex_6f.hex_74.Def_OAIQ852BL005
-- name    : OAIQ852BL005
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T01:50:08.519943+00:00
-- url     : https://prove2.me/theorems/6f741401-d5a5-5d48-9898-974a2e573f91
-- title:
--   Definitions bundle OAIQ852BL005 of the split of OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math) at commit d8a83e9, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1283 declarations of OpenAI's Lean: 447 definitions, 77 inductive types or structures, 23 instances, 735 theorems and 1 other declaration. The definitions and types are `OAI.NumberTheory.Beal.Bose`, `OAI.NumberTheory.Beal.Calibration.Act.mix`, `OAI.NumberTheory.Beal.Calibration.Act.neg`, `OAI.NumberTheory.Beal.Calibration.Act.pure`, `OAI.NumberTheory.Beal.Calibration.Calibrated`, `OAI.NumberTheory.Beal.Calibration.GS.C`, `OAI.NumberTheory.Beal.Calibration.GS.H`, `OAI.NumberTheory.Beal.Calibration.GS.Y`, `OAI.NumberTheory.Beal.Calibration.GS.backward`, `OAI.NumberTheory.Beal.Calibration.GS.basisA`, `OAI.NumberTheory.Beal.Calibration.GS.flg`, `OAI.NumberTheory.Beal.Calibration.GS.linear`, `OAI.NumberTheory.Beal.Calibration.GS.localJ`, `OAI.NumberTheory.Beal.Calibration.GS.negativeMove`, `OAI.NumberTheory.Beal.Calibration.GS.proj`, `OAI.NumberTheory.Beal.Calibration.GS.sent`, `OAI.NumberTheory.Beal.Calibration.GS.shearCol`, `OAI.NumberTheory.Beal.Calibration.GS.α`, `OAI.NumberTheory.Beal.Calibration.MovesAPI`, `OAI.NumberTheory.Beal.Calibration.Polar`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.ans`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.bundle`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.bwd`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.endpt`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.fwd`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.hi`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.hybrid`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.lo`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.mid`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.mult`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.path`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.price`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.taps`, `OAI.NumberTheory.Beal.Calibration.PolarAux.Row.testPrice`, `OAI.NumberTheory.Beal.Calibration.Rebate`, `OAI.NumberTheory.Beal.Calibration.Rebate.Valid`, `OAI.NumberTheory.Beal.Calibration.State`, `OAI.NumberTheory.Beal.Calibration.State.Good`, `OAI.NumberTheory.Beal.Calibration.State.Regular` and 484 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory, in whole or in part: `Beal_Bose`, `Beal_Bose_Query`, `Beal_Bose_SeedBasic`, `Beal_Calibration_Calibrated`, `Beal_Calibration_Move`, `Beal_Calibration_MoveBounds`, `Beal_Calibration_MoveCosts`, `Beal_Calibration_Polar`, `Beal_Calibration_PolarRow`, `Beal_Calibration_Primed`, `Beal_Calibration_State`, `Beal_Calibration_SweepDefinitions`, `Beal_Calibration_SweepInstantiate`, `Beal_Calibration_SweepProtocol`, `Beal_Calibration_SweepReduction`, `Beal_Calibration_SweepSetup`, `Beal_Calibration_TaperAuxPlace`, `Beal_Calibration_TaperCrop`, `Beal_Calibration_TaperDefinitions`, `Beal_Calibration_TaperHarvest`, `Beal_Calibration_TaperRamp`, `Beal_Calibration_TaperReadings`, `Beal_Calibration_TaperThermal`, `Beal_Calibration_TreeClose`, `Beal_Calibration_TreeDefinitions`, `Beal_Calibration_TreeFrame`, `Beal_Calibration_TreeMove`, `Beal_Cone`, `Beal_Cone_Batch`, `Beal_Cone_Entropy`, `Beal_Cone_Environment`, `Beal_Cone_Family`, `Beal_Cone_Geometry`, `Beal_Cone_Limit`, `Beal_Cone_PriceModel`, `Beal_Cone_Projection`, `Beal_Cone_Rear`, `Beal_Cone_Sector`, `Beal_Cone_Wire`, `Beal_Cyclic_BridgeStability`, `Beal_Cyclic_Gain`, `Beal_Cyclic_LocalBridge`, `Beal_Cyclic_LocalWitness`, `Beal_Degree_Action`, `Beal_Degree_Block`, `Beal_Degree_DegreeBound`, `Beal_Degree_ExposedDeterminant`, `Beal_Degree_Gain`, `Beal_Degree_OrdinaryDeterminant`, `Beal_Degree_Rear`, `Beal_Degree_Tensor`, `Beal_Edwards_Bounds`, `Beal_Edwards_Klein`, `Beal_Edwards_Search`, `Beal_Frobenius`, `Beal_Gauss_Box`, `Beal_Gauss_Coefficients`, `Beal_Gauss_Core`, `Beal_Gauss_Dominance`, `Beal_Gauss_Lift`, `Beal_Gauss_LocalModel`, `Beal_Gauss_PolynomialFormula`, `Beal_Gauss_PriceAt`, `Beal_Gauss_Scale`, `Beal_Gauss_System`, `Beal_Gauss_TensorTrials`, `Beal_Gauss_Trial`, `Beal_Gauss_Valid`, `Beal_JetBounds_BoundedProbes`, `Beal_JetBounds_Coefficients`, `Beal_JetBounds_Curved`, `Beal_JetBounds_Descent`, `Beal_JetBounds_Frame`, `Beal_JetBounds_FullRank`, `Beal_JetBounds_Jet`, `Beal_JetBounds_JetLaws`, `Beal_JetBounds_Lower`, `Beal_JetBounds_Mark`, `Beal_JetBounds_Strip`, `Beal_JetBounds_Sweep`, `Beal_Jets_Algebra`, `Beal_Jets_Base`, `Beal_Jets_BuildProfile`, `Beal_Jets_LateGhost`, `Beal_Jets_Main`, `Beal_Jets_Over`, `Beal_Jets_Place`, `Beal_Jets_Project`, `Beal_Jets_StageRings`, `Beal_Jets_Tap`, `Beal_Jets_WittScale`, `Beal_Jets_WittView`, `Beal_LocalModel`, `Beal_LocalModel_Construction`, `Beal_NeutralSubstitution_Syntax`, `Beal_Packet`, `Beal_Packet_Laws`, `Beal_Pair_Sieve`, `Beal_ProbeCalculus_Constructors`, `Beal_ProbeCalculus_Context`, `Beal_ProbeCalculus_Definitions`, `Beal_ProbeCalculus_Frames`, `Beal_ProbeCalculus_FreeProbes`, `Beal_ProbeCalculus_Pack`, `Beal_ProbeCalculus_Partition`, `Beal_ProbeCalculus_ProbeAngular`, `Beal_ProbeCalculus_ProbeBasic`, `Beal_ProbeCalculus_ProbeDefect`, `Beal_ProbeCalculus_ProbeDisplacement`, `Beal_ProbeCalculus_ProbeElementary`, `Beal_ProbeCalculus_ProbeFocus`, `Beal_ProbeCalculus_ProbeLinear`, `Beal_ProbeCalculus_ProbeMasks`, `Beal_ProbeCalculus_ProbePack`, `Beal_ProbeCalculus_ProbePort`, `Beal_ProbeCalculus_ProbeProducts`, `Beal_ProbeCalculus_ProbePull`, `Beal_ProbeCalculus_ProbeRestriction`, `Beal_ProbeCalculus_ProbeShift`, `Beal_ProbeCalculus_ProbeTap`, `Beal_ProbeCalculus_Push`, `Beal_ProbeCalculus_RawProducts`, `Beal_ProbeCalculus_ReadBounds`, `Beal_ProbeCalculus_ReadBridge`, `Beal_ProbeCalculus_ReadComap`, `Beal_ProbeCalculus_ReadEvaluation`, `Beal_ProbeCalculus_ReadFresh`, `Beal_ProbeCalculus_ReadInterpolation`, `Beal_ProbeCalculus_ReadLogic`, `Beal_ProbeCalculus_ReadModel`, `Beal_ProbeCalculus_ReadProduct`, `Beal_ProbeCalculus_ReadRealization`, `Beal_ProbeCalculus_ReadTap`, `Beal_ProbeCalculus_ReadTapBounds`, `Beal_ProbeCalculus_ReadingLaws`, `Beal_ProbeCalculus_Residue`, `Beal_ProbeCalculus_SaturationAssignments`, `Beal_ProbeCalculus_SaturationSupplies`, `Beal_ProbeCalculus_SaturationTransport`, `Beal_ProbeCalculus_SaturationTyping`, `Beal_ProbeCalculus_Sector`, `Beal_ProbeCalculus_TensorAction`, `Beal_Profile_Covers`, `Beal_Profile_Definitions`, `Beal_Profile_Energy`, `Beal_Profile_Laws`, `Beal_Profile_LogHaar`, `Beal_Profile_Radial`, `Beal_Profile_Raster`, `Beal_Profile_Rules`, `Beal_Profile_Shape`, `Beal_ReducedPowers`, `Beal_ScaledModel`, `Beal_ScaledModel_Construction`, `Beal_ScaledModel_Padic`, `Beal_ScaledModel_ProfileClosure`, `Beal_ScaledModel_ProfileRealization`, `Beal_ScaledModel_Series`, `Beal_ScaledModel_Val`, `Beal_SectorTap_Basic`, `Beal_SectorTap_Casting`, `Beal_SectorTap_Definitions`, `Beal_SectorTap_Exact`, `Beal_SectorTap_Extension`, `Beal_SectorTap_Site`, `Beal_Sensor_Multiplexing`, `Beal_Sensor_Parts`, `Beal_Sensor_Read`, `Beal_Sensor_Slots`, `Beal_Sensor_TapRead`, `Beal_Spectral`, `Beal_SpectralBound_MarkerError`, `Beal_SpectralBound_PrimeErrors`, `Beal_SpectralBound_Test`, `Beal_Width_Laws`, `Beal_WindowPrice_Local`, `Beal_WindowPrice_Read`, `Beal_WindowPrice_Sees`, `Beal_WindowPrice_Test`, `Beal_WindowPrice_TestPrice`, `Beal_WindowProtocol_Fee`, `Beal_WindowProtocol_Page`, `CountableIncompleteness`, `ExtendedRiemannHypothesis_Price_Defs`, `ExtendedRiemannHypothesis_Price_ProductFormula`, `ExtendedRiemannHypothesis_Price_Soft`, `Transcendence_Arith_Place_Defs`, `Transcendence_Arith_Place_Value`, `Transcendence_Shared_PolyAction_Basic`.
--
--   **Imports.** It imports the bundles `OAIQ852BL000`, `OAIQ852BL001` and `OAIQ852BL002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ852BL010`, `OAIQ852BL011` and `OAIQ852BL012`; the statements `OAI.NumberTheory.Beal.Calibration.State.Regular.q_pos_q852`, `OAI.NumberTheory.Beal.Calibration.State.Regular.top_pos_q852`, `OAI.NumberTheory.Beal.Calibration.State.denom_pos_q852`, `OAI_NumberTheory_Beal_Calibration_State_marks_pure`, `OAI.NumberTheory.Beal.Calibration.State.marks_pure_q852`, `OAI_NumberTheory_Beal_Calibration_State_oldMarks_pure`, `OAI.NumberTheory.Beal.Calibration.State.oldMarks_pure_q852`, `OAI_NumberTheory_Beal_Calibration_State_reserve_taps`, `OAI.NumberTheory.Beal.Calibration.State.reserve_taps_q852`, `OAI_NumberTheory_Beal_Calibration_State_taps_taps`, `OAI.NumberTheory.Beal.Calibration.State.taps_taps_q852`, `OAI.NumberTheory.Beal.Calibration.Taper.Aux.radical_q852`, `OAI_NumberTheory_Beal_Calibration_Tree_calibrate_q852`, `OAI_NumberTheory_Beal_Calibration_movesAPI_q852`, `OAI_NumberTheory_Beal_Degree_penaltyTheory_q852`, `OAI_NumberTheory_Beal_Degree_segreTheory_q852`, `OAI.NumberTheory.Beal.Edwards.Good.last_q852`, `OAI.NumberTheory.Beal.Edwards.ShortPair.boundB_q852`, `OAI.NumberTheory.Beal.Edwards.ShortPair.boundC_q852`, `OAI.NumberTheory.Beal.Edwards.ShortPair.box_q852`, `OAI.NumberTheory.Beal.Edwards.exclude345_q852`, `OAI.NumberTheory.Beal.Gauss.existence_q852`, `OAI_NumberTheory_Beal_Jets_jets_q852`, `OAI_NumberTheory_Beal_Klein_Pack_E_equal`, `OAI_NumberTheory_Beal_Klein_Phys_frameQ`, `OAI_NumberTheory_Beal_Klein_Phys_mainVol`, `OAI_NumberTheory_Beal_Klein_Phys_tensor_w`, `OAI_NumberTheory_Beal_Klein_Sieve_siftGoal`, `OAI_NumberTheory_Beal_Klein_physicalTheory`, `OAI.NumberTheory.Beal.NeutralSubstitution.tapped_conj_q852`, `OAI_NumberTheory_Beal_Pair_Ranges_verified`, `OAI.NumberTheory.Beal.Pair.exclude_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.Read.UB.sup_left_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_decouple_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_left_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_tap_id_atom_up_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.World.HasTapMod.sub_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.World.sees_finset_sup_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.World.sees_left_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.World.sees_right_q852`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_above`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_add`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_below`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_div`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_home`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_inter`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_le`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_lit`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_mul`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_natNN`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_sq`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_viaN`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_zero`, `OAI.NumberTheory.Beal.ScaledModel.RealizesProfile.congr_q852`, `OAI.NumberTheory.Beal.ScaledModel.RealizesProfile.sub_q852`, `OAI.NumberTheory.Beal.ScaledModel.RealizesProfile.up_of_exact_q852`, `OAI.NumberTheory.Beal.WindowPrice.Tap.sees_read_q852`, `OAI_NumberTheory_Beal_WindowPrice_Test_Taps_fee`, `OAI_NumberTheory_Beal_WindowPrice_Test_Taps_pure`, `OAI_NumberTheory_Beal_bose_q852`, `OAI.NumberTheory.Beal.exclude33k_q852` and `OAI.NumberTheory.Beal.profiles_q852`; the proofs of `OAI.NumberTheory.Beal.Calibration.State.Regular.q_pos_q852`, `OAI.NumberTheory.Beal.Calibration.State.Regular.top_pos_q852`, `OAI.NumberTheory.Beal.Calibration.State.denom_pos_q852`, `OAI_NumberTheory_Beal_Calibration_State_marks_pure`, `OAI.NumberTheory.Beal.Calibration.State.marks_pure_q852`, `OAI_NumberTheory_Beal_Calibration_State_oldMarks_pure`, `OAI.NumberTheory.Beal.Calibration.State.oldMarks_pure_q852`, `OAI_NumberTheory_Beal_Calibration_State_reserve_taps`, `OAI.NumberTheory.Beal.Calibration.State.reserve_taps_q852`, `OAI_NumberTheory_Beal_Calibration_State_taps_taps`, `OAI.NumberTheory.Beal.Calibration.State.taps_taps_q852`, `OAI.NumberTheory.Beal.Calibration.Taper.Aux.radical_q852`, `OAI_NumberTheory_Beal_Calibration_movesAPI_q852`, `OAI.NumberTheory.Beal.Cyclic.DegreeSix.local_estimate_q852`, `OAI.NumberTheory.Beal.Cyclic.degreeTwelve_of_global_q852`, `OAI.NumberTheory.Beal.Cyclic.rationalBounds_q852`, `OAI_NumberTheory_Beal_Degree_segreTheory_q852`, `OAI.NumberTheory.Beal.Edwards.Good.last_q852`, `OAI.NumberTheory.Beal.Edwards.ShortPair.boundB_q852`, `OAI.NumberTheory.Beal.Edwards.ShortPair.boundC_q852`, `OAI.NumberTheory.Beal.Edwards.ShortPair.box_q852`, `OAI.NumberTheory.Beal.Edwards.exclude345_q852`, `OAI.NumberTheory.Beal.Edwards.exists_good_q852`, `OAI_NumberTheory_Beal_Klein_Pack_E_equal`, `OAI_NumberTheory_Beal_Klein_Phys_changeModel`, `OAI_NumberTheory_Beal_Klein_Phys_eval_model`, `OAI_NumberTheory_Beal_Klein_Phys_frameQ`, `OAI_NumberTheory_Beal_Klein_Phys_hom`, `OAI_NumberTheory_Beal_Klein_Phys_mainVol`, `OAI_NumberTheory_Beal_Klein_Phys_tensor_k`, `OAI_NumberTheory_Beal_Klein_Phys_tensor_w`, `OAI_NumberTheory_Beal_NeutralSubstitution_tapped_conj`, `OAI.NumberTheory.Beal.NeutralSubstitution.tapped_conj_q852`, `OAI_NumberTheory_Beal_Pair_Ranges_verified`, `OAI_NumberTheory_Beal_Pair_exclude`, `OAI.NumberTheory.Beal.ProbeCalculus.Read.UB.sup_left_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_decouple_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_left_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.World.HasTapMod.sub_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.World.sees_finset_sup_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.World.sees_left_q852`, `OAI.NumberTheory.Beal.ProbeCalculus.World.sees_right_q852`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_above`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_add`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_below`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_div`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_home`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_inter`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_le`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_lit`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_mul`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_natNN`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_sq`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_viaN`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_zero`, `OAI.NumberTheory.Beal.ScaledModel.RealizesProfile.congr_q852`, `OAI.NumberTheory.Beal.ScaledModel.RealizesProfile.sub_q852`, `OAI.NumberTheory.Beal.ScaledModel.RealizesProfile.up_of_exact_q852`, `OAI.NumberTheory.Beal.WindowPrice.Tap.sees_read_q852`, `OAI_NumberTheory_Beal_WindowPrice_Test_Taps_fee`, `OAI.NumberTheory.Beal.WindowPrice.Test.Taps.fee_q852`, `OAI_NumberTheory_Beal_WindowPrice_Test_Taps_pure` and `OAI.NumberTheory.Beal.WindowPrice.Test.Taps.pure_q852`.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory at commit d8a83e9

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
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
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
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
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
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
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Order.WithTop
import Definitions.hex_c5.hex_bb.Def_OAIQ852BL000
import Definitions.hex_b1.hex_67.Def_OAIQ852BL001
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Defs
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap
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

lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

/-- Cold plane price, homogeneous in position. -/
structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_PriceModel
attribute [-instance] _root_.OAI.NumberTheory.Beal.Cone.Body.instAdd _root_.OAI.NumberTheory.Beal.Cone.Body.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Body.instZero _root_.OAI.NumberTheory.Beal.Cone.Leg.instAdd _root_.OAI.NumberTheory.Beal.Cone.Leg.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Leg.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Leg.instZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis

namespace PriceAt
variable {K : Type} [Field K] (p : PriceAt K)

theorem mem_int {a : K} : a ∈ p.int ↔ p.av a ≤ 1 := Iff.rfl

end PriceAt

namespace PriceModel
variable (L : PriceModel)

theorem mem_int {a : L.K} : a ∈ L.int ↔ L.av a ≤ 1 := Iff.rfl

end PriceModel
end OAI.NumberTheory.Beal.Cone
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

namespace Place

variable (v : Place K)

lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩

open Filter

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_LocalModel
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal
noncomputable section

open Cone Filter

namespace LocalModel
open scoped Classical

variable {B : Type}

theorem prec_pos (i : ι B) : 0 < prec i := Nat.succ_pos _

theorem eventually_ge_mem (k : ℕ) (s : Finset (ℕ → B)) :
    ∀ᶠ i in U B, k ≤ prec i ∧ s ⊆ i.2 := by
  filter_upwards [show ∀ᶠ (i : ι B) in U B, (k, s) ≤ (i : ℕ × Finset (ℕ → B)) from
    Ultrafilter.of_le (atTop : Filter (ℕ × Finset (ℕ → B))) (eventually_ge_atTop (k, s))] with i hi
  exact ⟨le_trans hi.1 (Nat.le_add_right ..), hi.2⟩

end LocalModel

namespace LocalModel
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) {i : ι B} {x y : B}
open scoped Classical

theorem mem_O_of_isIntegral (hx : IsIntegral ℤ x) : x ∈ L.O :=
  L.mem_O_of_alg
    (OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral L.ultra hx)
    (hx.tower_top.isAlgebraic)

theorem av_le_one (hx : x ∈ L.O) : L.av x ≤ 1 :=
  L.mem_int.mp (L.O_le_int hx)

theorem av_le_one_of_mem (hx : x ∈ L.S i) : L.av x ≤ 1 :=
  L.av_le_one (L.S_le_O i hx)

theorem eventually_mem_S (hx : x ∈ L.O) : ∀ᶠ i in U B, x ∈ L.S i :=
  L.eventually_mem_S_seq (fun _ => x) fun _ => hx

theorem av_p_pos : 0 < L.av p.val :=
  L.av.pos (Nat.cast_ne_zero.mpr p.property.ne_zero)

def threshold (i : ι B) : ℝ := L.av p.val ^ prec i

theorem threshold_lt (i : ι B) : L.threshold i < 1 :=
  pow_lt_one₀ (L.av.nonneg _) L.av_p_lt (prec_pos i).ne'

theorem π_eq_iff {x y : L.S i} :
    L.π i x = L.π i y ↔ L.av ((x : B) - y) ≤ L.threshold i := by
  rw [← sub_eq_zero, ← map_sub]
  exact L.π_eq_zero (x - y)

instance instNontrivialR (i : ι B) : Nontrivial (L.R i) :=
  nontrivial_of_ne (L.π i 1) 0 fun h =>
    (L.threshold_lt i).not_ge (by simpa [threshold] using (L.π_eq_zero _).mp h)

theorem red_eq_iff (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i x = L.red i y ↔ L.av (x - y) ≤ L.threshold i := by
  rw [L.red_of_mem hx, L.red_of_mem hy]
  exact L.π_eq_iff

theorem red_mul (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x * y) = L.red i x * L.red i y := by
  rw [L.red_of_mem ((L.S i).mul_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_mul (L.π i) ⟨x, hx⟩ ⟨y, hy⟩

theorem lift_mem (x : L.R i) : L.lift i x ∈ L.S i :=
  (L.lift_aux i x).choose_spec.1

theorem lift_av (x : L.R i) : L.av (L.lift i x) ≤ 1 :=
  L.av_le_one_of_mem (L.lift_mem x)

end LocalModel

end
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Sector
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_up _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

export OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory ProbabilityTheory

namespace Sector

variable {I J : Sector}

theorem mem_iff {s : ℝ} : s ∈ I ↔ I.lo ≤ s ∧ s ≤ I.hi := Iff.rfl

instance instIsConcreteLEReal : IsConcreteLE Sector ℝ := ⟨Iff.rfl⟩

end Sector

variable (s h k c : ℝ) (a b : Plane)

theorem up_neg : up (-h) = -up h := by
  ext i; simp [up, PiLp.single_apply]; split <;> simp

end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Family
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

namespace Fam
variable {K K' X Y I : Type}

/-- Change coefficients. -/
abbrev mapCoeff (t : Fam K X) (f : K → K') : Fam K' X :=
  ⟨t.idx, t.lay, fun x i => f (t.coeff x i)⟩

end Fam
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Environment
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

variable {X Y Z W κ : Type} {I J : Sector}

namespace Env

instance instInhabited : Inhabited (Env X) := ⟨atom default X⟩

end Env

end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Batch
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K X I : Type}

/-- Restrict a power to words in `s`. -/
abbrev Fam.batch [CommMonoid K] (t : Fam K X) {n : ℕ} (s : Finset (Fin n → X)) :
    Fam K s :=
  Fam.tpi (fun i => t.comap (fun x => x.val i))

end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Soft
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

@[fun_prop] lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Wire
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y I : Type}
variable {M N : Leg L X} {f g : I → X → L.K} {a p : Plane}

theorem soft_real [Fintype I] [Nonempty I] {D : ℝ} (h : D ≠ 0) (s : I → ℝ) :
    soft D (fun i => ↑(s i)) = ↑(D * Real.log (∑ i, Real.exp (s i / D))) := by
  simp only [soft, ite_eq_right h, scaleBot_coe,expBot_coe,div_eq_inv_mul]
  rw [logBot_of_ne_zero (by positivity),scaleBot_coe]

theorem leg_discount (a : Plane) (u : L.K) (hu : u ≠ 0)
    (h : ∀ f ∈ M.space, u • f ∈ N.space) :
    (M.atSite a).FrameLE (N.atSite a) (-Real.log (L.av u)) := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  refine send hf (fun _ => u⁻¹) (fun i => h _ (hf.mem i)) ?_ ?_
  · intro i x; rw [Pi.smul_apply, smul_eq_mul,mul_right_comm,mul_inv_cancel₀ hu,one_mul]
  · rw [dist_self,soft_zero,map_inv₀,
      logBot_of_ne_zero (inv_ne_zero (L.av.ne_zero hu)), Real.log_inv]
    exact Finset.sup_le fun _ _ => le_rfl

theorem wire [Finite X] [Fintype I] (hg : M.Gen f) (v : X → Y)
    (hv : ∀ x x', v x = v x' → ∀ i, f i x = f i x')
    (s : I → ℝ) (hs : ∀ i x, L.av (f i x) ≤ Real.exp (-s i))
    (hne : a ≠ p) :
    (tap L a v + M.atSite p).FrameLE (tap L a v)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p))) := by
  suffices h : (M.atSite p).FrameLE ((Leg.tap L v).atSite a)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p))) by
    simpa using h.add_left (tap L a v)
  choose d hd using fun i => L.onto _ (Real.exp_pos (-s i))
  refine send hg d (g := fun i x => f i x / d i) ?_ ?_ ?_
  · refine fun i => ⟨fun x => L.mem_int.mpr ?_, fun x y h => by simp only [hv x y h]⟩
    rw [map_div₀, hd]
    exact (div_le_one (Real.exp_pos _)).mpr (hs i x)
  · intro i x; rw [div_mul_cancel₀]
    exact L.av.ne_zero_iff.mp (by rw [hd]; positivity)
  · simp only [hd,logBot_exp]
    cases isEmpty_or_nonempty I
    · rw [soft_empty]; exact bot_le
    · exact (soft_real (dist_ne_zero.mpr hne) (fun i => -s i)).le

theorem ord_diag_le [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] [DecidableEq I]
    (M : Leg L X) (f g : I → X → L.K) (d : I → L.K)
    (hf : ∀ i, f i ∈ M.space)
    (hg : ∀ i x, g i x ∈ L.int)
    (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, ∑ x, g i x * f j x = if i = j then d i else 0)
    (hne : a ≠ p) :
    dist a p * Real.log (∑ i, Real.exp (Real.log (L.av (d i)) / dist a p)) ≤
      (tap L a id + M.atSite p).ord := by
  have hs : (tap L a id).out.Sim L.int (Fam.atom a g) := by
    rw [← Leg.tap_atSite]
    exact sim_atSite a (fun i => ⟨hg i, fun _ _ e => congrArg _ e⟩)
  rw [← WithBot.coe_le_coe, ← val_ord ((tap L a id).out_gen.add (M.atSite p).out_gen)
    ((sep_tap _).add_right _)]
  refine le_trans ?_ (val_le_of_sim (hs.tmul (sim_atSite p hf)))
  have et : ((Fam.atom a g).tmul (Fam.atom p f)).total =
      fun v => if v.1 = v.2 then d v.1 else 0 :=
    funext fun v => (Fam.total_apply _ v).trans (h v.1 v.2)
  rw [et]
  refine le_trans ?_ (diag a p d).ge
  simp only [fun i => logBot_of_ne_zero (L.av.ne_zero (hd i))]
  exact (soft_real (dist_ne_zero.mpr hne) _).ge

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Geometry
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Env.atom_rel _root_.OAI.NumberTheory.Beal.Cone.Env.local_atom _root_.OAI.NumberTheory.Beal.Cone.Env.pi_rel _root_.OAI.NumberTheory.Beal.Cone.Env.prod_rel _root_.OAI.NumberTheory.Beal.Cone.Env.rel_refl _root_.OAI.NumberTheory.Beal.Cone.Env.typed_atom _root_.OAI.NumberTheory.Beal.Cone.Rows.env_atom _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Slope integration and sectorial widths

Companion to `OAI.NumberTheory.Beal.Cone.Sector`. Link Gaussian width and slope integration;
deduce an elementary formula for the slope mass of an interval via a test
two-point width (integral of an absolute value) and its derivative.
-/

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

open MeasureTheory ProbabilityTheory
open Filter Topology
open OAI.NumberTheory.Transcendence.Tensor.Flat
open scoped RealInnerProductSpace Classical

variable {S T : Finset Plane} {a : Plane}

namespace Sector

theorem mass_eq (I : Sector) : I.mass =
    (I.hi / √(1+I.hi^2) - I.lo / √(1+I.lo^2)) / 2 :=
  slopeVol_Icc I.lt.le

theorem mass_mvt (I : Sector) :
    ∃ s ∈ I, I.mass = (I.hi-I.lo)/(2*√(1+s^2)^3) := by
  have d (x : ℝ) : HasDerivAt (fun y => y / √(1+y^2)) (1 / √(1+x^2)^3) x := by
    have sq : √(1+x^2)^2 = 1+x^2 := Real.sq_sqrt (by positivity)
    convert! (hasDerivAt_id' x).fun_div (normDeriv x) (by positivity) using 1
    all_goals try with_reducible_and_instances rfl
    field_simp
    linarith
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ _ I.lt
    (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => d x)
  refine ⟨s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
  rw [mass_eq, ← (eq_div_iff (sub_ne_zero.mpr I.lt.ne')).mp he]
  ring

lemma mass_pos (I : Sector) : 0 < I.mass := by
  obtain ⟨s, _, he⟩ := I.mass_mvt
  rw [he]
  have := sub_pos.mpr I.lt
  positivity

lemma mass_le_sub (I : Sector) : I.mass ≤ I.hi-I.lo := by
  obtain ⟨s, _, he⟩ := I.mass_mvt
  rw [he]
  exact div_le_self (sub_nonneg.mpr I.lt.le) (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (Real.one_le_sqrt.mpr (by nlinarith))))

lemma mass_le_one (I : Sector) : I.mass ≤ 1 := measureReal_le_one

end Sector

instance instIsOpenPosMeasureRealSlopeVol : Measure.IsOpenPosMeasure slopeVol := by
  constructor
  rintro s hs ⟨x,hx⟩
  obtain ⟨b,hb,h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hx))
  have pos := (Sector.mk x b hb).mass_pos
  exact (lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp pos).1 (measure_mono h)).ne'

/-! ### Working directly with sector widths -/

namespace Sector

variable {I J : Sector}

lemma isClosed (I : Sector) : IsClosed (I : Set ℝ) := isClosed_Icc

variable {f g : ℝ → ℝ}

lemma width_nonneg (h : ∀ s ∈ I, 0 ≤ f s) : 0 ≤ I.width f :=
  setIntegral_nonneg I.measurableSet h

lemma width_mono (h : ∀ s ∈ I, f s ≤ g s) (hf : Continuous f := by fun_prop)
    (hg : Continuous g := by fun_prop) : I.width f ≤ I.width g :=
  setIntegral_mono_on (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact) I.measurableSet h

variable (I)

lemma width_add (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    I.width (fun s => f s + g s) = I.width f + I.width g :=
  integral_add (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact)

lemma dot_add (a b : Plane) : I.dot (a + b) = I.dot a + I.dot b := by
  simp only [dot, temp_add]
  exact width_add I

end Sector
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Rear
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open MeasureTheory Filter Topology
variable {I J : Sector} {S T : Finset Plane} {r : ℝ}

theorem width_mono (hs : S.Nonempty) (h : S ⊆ T) : Flat.width S ≤ Flat.width T := by
  rw [width_eq_integral_add,width_eq_integral_add]
  exact add_le_add
    (integral_mono (integrable_topTemp _) (integrable_topTemp _) (topTemp_mono hs h))
    (integral_mono (integrable_topTemp _) (integrable_topTemp _)
      (topTemp_mono (hs.image _) (Finset.image_subset_image h)))

/-! ### Rear support values -/

/-! ### Width increment -/

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Limit
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X]
variable {b c : Body L X}

omit [Finite X] [Nonempty X] in
theorem drift_mix (A : Env X) (s t : ℝ) (a p : Plane) :
    A.drift (s • a + t • p) = s * A.drift a + t * A.drift p := by
  simp only [Env.drift,Rows.drift,Sector.dot_add,Sector.dot_smul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

/-! ### Translation -/

/-! ### Products -/

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Projection
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y Z : Type} {b c : Body L X}

theorem power_add (b c : Body L X) (n : ℕ) :
    power (b+c) n = power b n + power c n := by
  simp only [power,comap_add,Finset.sum_add_distrib]

theorem Holds.power (h : Holds b c) (n : ℕ) : Holds (power b n) (power c n) := by
  rw [Holds, ← power_add, h.eq]

variable [Finite X]

theorem full_total (a : Plane) (t : Fam L.K X) (x : X) (j : t.idx) :
    ((Fam.basis (.atom a X) id).tmul t).total (x,j) = t.coeff x j := by
  let := Fintype.ofFinite X
  simp [Fam.total_apply, Fam.tmul,Fam.basis]

variable [Nonempty X]

/-- With a tap of the full assignment, one can locally project to any subset. -/
theorem ord_injection [Finite Y] [Nonempty Y] {a : Plane} (h : Holds b (tap L a id))
    {e : Y → X} (he : Function.Injective e) :
    (b.comap e).ord ≤ b.ord := by
  have k : (tap L a id).comap e = tap L a id := by
    rw [comap_tap,Function.id_comp,← taps_singleton,← taps_singleton]
    exact taps_congr (fun _ _ => he.eq_iff)
  rw [← h.eq,add_comm b,comap_add,k,← WithBot.coe_le_coe,
    ← val_ord ((full_gen a).add b.out_gen) ((sep_tap _).add_right _),
    ← val_ord ((full_gen a).add (b.out_gen.comap e)) ((sep_tap _).add_right _)]
  apply L.price.val_le_of_pull (f := fun p => (e p.1,p.2))
  · exact fun _ _ _ h => ⟨fun ha => congrArg e (h.1 ha),h.2⟩
  · rintro ⟨x,j⟩
    rw [full_total,full_total]

theorem ord_batch_le (b : Body L X) (R : Rows X) (r : ℝ) {n : ℕ}
    {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    ((b.backed R r).batch s).ord ≤ n * (b.backed R r).ord := by
  have := hs.to_subtype
  rw [batch_power,← ord_power (sep_backed ..), power_backed]
  exact ord_injection ((holds_common ..).left _) Subtype.val_injective

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Entropy
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y Z : Type}
variable {I : Sector} {S : Finset Plane} {f : X → Y}
variable {r : ℝ} {R : Rows X} {b : Body L X} {n : ℕ}

theorem diff_nonneg (I : Sector) (S T : Finset Plane) (r : ℝ) : 0 ≤ diff I S T r :=
  sub_nonneg.mpr (width_mono ((tail_ne ..).mono Finset.subset_union_right)
    (Finset.union_subset_union Finset.subset_union_left Finset.Subset.rfl))

/-- Ordinary bound on a projection. Pay width difference with tail, since there's
a free rear copy. Use only the label image on the projection. -/
theorem ord_diff [Finite X] [Finite Z] [Nonempty Z] {e : Z → X}
    (hf : R.env.Typed I f) (htap : Holds b (taps L S f)) (T : Finset Plane)
    (hr : 0 ≤ r) (he : Function.Injective e) :
    (((b + taps L T f).backed R r).comap e).ord ≤
      ((b.backed R r).comap e).ord + diff I S T r * Real.log (Nat.card (Set.range (f ∘ e))) := by
  let d := (b.backed R r).comap e
  let d' := d + taps L (tail I r) (f ∘ e)
  have hd : d.Sep := (sep_backed ..).comap he
  have hfree : d'.ord ≤ d.ord := free_rear hr hd ((holds_view.left b).comap e) hf
  have h : Holds d (taps L S (f ∘ e)) := by
    rw [← comap_taps]
    exact (htap.right _).comap e
  have h' : Holds d' (taps L (S ∪ tail I r) (f ∘ e)) :=
    (h.right _).union (holds_taps.left _)
  have k := ord_taps_image (hd.add_right _) ((tail_ne ..).mono Finset.subset_union_right) h' T
  rw [Finset.union_right_comm] at k
  rw [backed,add_right_comm,← backed,comap_add,comap_taps]
  exact (ord_mono (hd.add_right _) (add_le_add (d.le_add _) le_rfl)).trans
    (k.trans (add_le_add hfree le_rfl))

theorem cost_taps_eq [Finite X] [Nonempty X] {A : Env X} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (ht : ∀ s ∈ I, ∀ a ∈ T, temp s a ≤ topTemp S s) :
    (b + taps L T f).cost A = b.cost A := by
  refine le_antisymm ?_ (cost_mono A hb (hb.add_right _) (b.le_add _))
  obtain ⟨R,rfl⟩ := A.rows_exists
  have he : I.w (S ∪ T) = I.w S := by
    apply Sector.width_congr
    intro s hs'
    exact le_antisymm (topTemp_le (hs.mono Finset.subset_union_left) fun a ha =>
      (Finset.mem_union.mp ha).elim (fun k => le_topTemp k s) (ht s hs' a))
      (topTemp_mono hs Finset.subset_union_left s)
  have hl := (diff_limit I hs T).mul_const (Real.log (Nat.card (Set.range f)))
  rw [he,sub_self,zero_mul] at hl
  rw [← sub_nonpos]
  refine le_of_tendsto_of_tendsto (tendsto_delta R (hb.add_right _) hb) hl ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [sub_le_iff_le_add']
  simpa only [Body.comap_id,Function.comp_id] using
    ord_diff hf htap T hr Function.injective_id

theorem batch_diff [Finite X]
    (hf : R.env.Typed I f) (htap : Holds b (taps L S f)) (T : Finset Plane)
    (hr : 0 ≤ r) {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    (((b + taps L T f).backed R r).batch s).ord ≤
      ((b.backed R r).batch s).ord + diff I S T r *
        Real.log (Nat.card (Set.range (word f n ∘ (Subtype.val : s → _)))) := by
  have := hs.to_subtype
  have h : (words R n).env.Typed I (word f n) := by
    rw [words,Rows.env_pi]
    exact fun _ _ k => funext fun i => hf (k i)
  have k := htap.power n
  rw [power_taps] at k
  rw [batch_power,batch_power,power_backed,power_backed,power_add,power_taps]
  exact ord_diff h k T hr Subtype.val_injective

theorem cost_entropy [Fintype X] [Nonempty X] [Fintype Y] (hb : b.Sep)
    (hf : R.env.Typed I f) (hs : S.Nonempty) (htap : Holds b (taps L S f))
    (T : Finset Plane) (c : Y → ℝ) (hc : ∑ y, Real.exp (-c y) ≤ 1) :
    (b + taps L T f).cost R.env ≤ b.cost R.env +
      (I.w (S ∪ T) - I.w S) * ((∑ x, c (f x)) / Nat.card X) := by
  have hc0 (y : Y) : 0 ≤ c y :=
    neg_nonpos.mp <| Real.exp_le_one_iff.mp <| le_trans
      (Finset.single_le_sum (f := fun y => Real.exp (-c y))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ y)) hc
  let C := (∑ x, c (f x)) / Nat.card X
  have ht : Tendsto (fun ε => (I.w (S ∪ T) - I.w S) * ((1+ε)*C) + ε)
      (𝓝[>] 0) (𝓝 ((I.w (S ∪ T) - I.w S) * C)) := by
    have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((t.const_add 1).mul_const C).const_mul (I.w (S ∪ T) - I.w S)).add t
  rw [← sub_le_iff_le_add']
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine le_of_tendsto_of_tendsto (tendsto_delta R (hb.add_right _) hb)
    (((diff_limit I hs T).mul_const ((1+ε)*C)).add_const ε) ?_
  -- At a sufficiently late stage, take a near-full projection post-increment.
  filter_upwards [concentration R (hb.add_right (taps L T f)) ε hε,
    eventually_ge_atTop 0] with r k hr
  obtain ⟨n,s,hn,hs',hnear,hpay⟩ := k
  have := hs'.to_subtype
  -- The projected f-word alphabet has controlled size.
  have hbnd : Real.log (Nat.card (Set.range (word f n ∘ (Subtype.val : s → _)))) ≤
      n * (1+ε)*C := by
    refine (kraft Subtype.val_injective c (d := 0) (by rwa [Real.exp_zero])
      (B := n * (1+ε)*C) ?_).trans (by rw [mul_zero,add_zero])
    rintro ⟨_,w,rfl⟩
    exact hpay w.val w.2 (fun x => c (f x)) (fun _ => hc0 _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n from Nat.cast_pos.mpr hn)
  linear_combination hnear + batch_diff hf htap T hr hs' + ord_batch_le b R r hs' +
    mul_le_mul_of_nonneg_left hbnd (diff_nonneg I S T r)

theorem cost_taps_le [Finite X] [Nonempty X] {A : Env X} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (c : Y → ℝ)
    (hc : ∀ y : Finset Y, (y : Set Y) ⊆ Set.range f → ∑ z ∈ y, Real.exp (-c z) ≤ 1) :
    (b + taps L T f).cost A ≤ b.cost A +
      (I.w (S ∪ T) - I.w S) * ((∑' x, c (f x)) / Nat.card X) := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  let := Fintype.ofFinite X
  have he (S) : taps L S f = taps L S (Set.rangeFactorization f) :=
    taps_congr (fun _ _ => by rw [Subtype.ext_iff]; rfl)
  rw [he] at htap ⊢
  have h : R.env.Typed I (Set.rangeFactorization f) := fun _ _ k => Subtype.ext (hf k)
  rw [tsum_fintype]
  apply cost_entropy hb h hs htap T (fun y => c y.val)
  let S' := Finset.univ.image (Subtype.val : Set.range f → Y)
  have k : (S' : Set Y) ⊆ Set.range f := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact z.2
  have k' := hc S' k
  unfold S' at k'
  rwa [Finset.sum_image Subtype.val_injective.injOn] at k'

/-- Below a separating view, each view-observation taps for free. -/
theorem free_low [Finite X] (hb : b.Sep) (I : Sector) :
    ∃ h : ℝ, ∀ {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y} {f : Y → X},
      A.Typed I f → ∀ c : Body L Y, (c + b.comap f).Sep → ∀ T : Finset Plane,
      (∀ a ∈ T, ∀ s ∈ I, temp s a ≤ h) →
      (c + b.comap f + taps L T f).cost A = (c + b.comap f).cost A := by
  obtain ⟨V,hb,hV⟩ := hb
  let := V.finite_supp.fintype
  let g (p : V.supp) (x : X) := V.encode x p.val
  have hg (p : V.supp) : Holds b (taps L {p.val} (g p)) := by
    rw [taps_singleton]
    apply Holds.mono hb
    apply view_mono
    intro a x y k ha
    subst a
    exact (V.rel_layout_encode ..).mpr k
  choose t ht using (fun p : V.supp =>
    I.isCompact.bddBelow_image (continuous_temp p.val).continuousOn)
  obtain ⟨h,hh⟩ := Finite.exists_ge t
  use h
  intro Y _ _ A f hf c hc T hT
  refine le_antisymm ?_ (cost_mono A hc (hc.add_right _) (le_add ..))
  have e (x y : Y) : f x = f y ↔ ∀ p, (g p ∘ f) x = (g p ∘ f) y := by
    refine ⟨fun k p => congrArg (g p) k,fun k => hV _ _ (fun a => ?_)⟩
    by_cases ha : a ∈ V.supp
    · exact (V.rel_layout_encode ..).mp (k ⟨a,ha⟩)
    · exact V.rel_of_notMem ha _ _
  rw [taps_split _ e]
  refine price_free_sum (fun v => cost v A) _ (fun p d => ?_)
  have hhold := (((hg p).comap f).left c).right d
  rw [comap_taps] at hhold
  refine (cost_taps_eq (hc.add_right d) (hf.post _) (Finset.singleton_nonempty _)
    hhold T ?_).le
  intro s hs a ha
  rw [topTemp_singleton]
  exact (hT a ha s hs).trans ((hh p).trans (ht p ⟨s,hs,rfl⟩))

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Cone

/-- Laws of cone prices. -/
theorem costs : Costs where
  ord_eq := Proof.ord_eq
  total_ne_zero := Proof.total_ne_zero
  ord_shift := Proof.ord_shift
  ord_prod := Proof.ord_prod
  ord_pi := Proof.ord_pi
  ord_equiv := Proof.ord_equiv
  ord_mono := Proof.ord_mono
  tendsto_cost := Proof.tendsto_cost
  cost_le_stage R hb r _ := Proof.cost_le_stage R hb r
  cost_shift := Proof.cost_shift
  drift L _ _ _ R := Proof.drift L R
  drift_mix := Proof.drift_mix
  cost_tap_zero L _ _ _ A := Proof.cost_tap_zero L A
  cost_iso := Proof.cost_iso
  cost_prod := Proof.cost_prod
  cost_pi := Proof.cost_pi
  cost_atom := Proof.cost_atom
  cost_taps_le := Proof.cost_taps_le
  cost_taps_eq := Proof.cost_taps_eq
  free_low := Proof.free_low
  cost_slide := Proof.cost_slide
  ord_slide h ht _ _ _ := Proof.slide_ord h ht
  wire hg v hv s hs _ _ hne := Proof.wire hg v hv s hs hne
  leg_discount := Proof.leg_discount
  ord_diag_le M f g d hf hg hd h _ _ hne := Proof.ord_diag_le M f g d hf hg hd h hne
  cost_ge_ord := Proof.cost_ge_ord
  ord_batch_le := Proof.ord_batch_le
  concentration := Proof.concentration

end OAI.NumberTheory.Beal.Cone
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Sector
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cone.Sector

variable {I J K : Sector}

theorem Split.apart (h : I.Split J K) : J.Apart K := .inl h.2.1.le

end OAI.NumberTheory.Beal.Cone.Sector
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Partition
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Env.atom_rel _root_.OAI.NumberTheory.Beal.Cone.Env.local_atom _root_.OAI.NumberTheory.Beal.Cone.Env.pi_rel _root_.OAI.NumberTheory.Beal.Cone.Env.prod_rel _root_.OAI.NumberTheory.Beal.Cone.Env.rel_refl _root_.OAI.NumberTheory.Beal.Cone.Env.typed_atom _root_.OAI.NumberTheory.Beal.Cone.Rows.env_atom _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting sectors

Further properties of sectors and their partitions. In particular:

* `subsector_induction`: the relation of being a subsector generated by
  taking children in a binary split;
* `Partition.induction`: partition induction by splitting off the leftmost
  piece;
* `Partition.width`, `Partition.mass`: sector widths and masses add over
  partitions.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cone.Sector

variable {I J K I' J' : Sector} {p q : Finset Sector}

theorem Apart.ne (h : I.Apart J) : I ≠ J :=
  fun e => h.not_le e.le

theorem Split.bisect (h : I.Split J K) : I.Bisect J K := .inl h

theorem Bisect.apart (h : I.Bisect J K) : J.Apart K :=
  h.elim Split.apart fun e => e.apart.symm

theorem Bisect.mem (h : I.Bisect J K) (r : ℝ) :
    r ∈ I ↔ r ∈ J ∨ r ∈ K :=
  h.elim (fun e => e.mem r) fun e => (e.mem r).trans or_comm

theorem partition_singleton (I : Sector) : I.Partition {I} where
  le := by simp
  apart := by simp
  cover := by simp

theorem Partition.eq_singleton (hp : I.Partition p) (hi : I ∈ p) :
    p = {I} := by
  ext J
  rw [Finset.mem_singleton]
  refine ⟨fun hj => ?_, fun e => e.symm ▸ hi⟩
  by_contra ne
  exact (hp.apart hj hi ne).not_le (hp.le hj)

section
variable [DecidableEq Sector]

theorem Bisect.union (h : I.Bisect J K) (hp : J.Partition p) (hq : K.Partition q) :
    I.Partition (p ∪ q) where
  le _ hm :=
    (Finset.mem_union.mp hm).elim
      (fun a => (hp.le a).trans h.left_le)
      (fun a => (hq.le a).trans h.right_le)
  apart := by
    intro _ hm _ hn ne
    rcases Finset.mem_union.mp hm with a | a <;>
      rcases Finset.mem_union.mp hn with b | b
    · exact hp.apart a b ne
    · exact h.apart.mono (hp.le a) (hq.le b)
    · exact h.apart.symm.mono (hq.le a) (hp.le b)
    · exact hq.apart a b ne
  cover := by
    intro r hr
    rcases (h.mem r).mp hr with a | a
    · obtain ⟨_,hJ,e⟩ := hp.cover r a
      exact ⟨_, Finset.mem_union.mpr (.inl hJ), e⟩
    · obtain ⟨_,hK,e⟩ := hq.cover r a
      exact ⟨_, Finset.mem_union.mpr (.inr hK), e⟩

theorem Bisect.insert (h : I.Bisect J K) (hp : K.Partition p) :
    I.Partition (insert J p) := by
  simpa using h.union (partition_singleton J) hp

theorem Bisect.pair (h : I.Bisect J K) : I.Partition {J,K} :=
  h.insert (partition_singleton K)

theorem Partition.split_off (hp : I.Partition p) (s : I.Split J K)
    (hj : J ∈ p) : K.Partition (p.erase J) := by
  constructor
  · intro U hU
    obtain ⟨ne,hu⟩ := Finset.mem_erase.mp hU
    obtain ⟨h₁,h₂⟩ := le_iff.mp (hp.le hu)
    have lo := (hp.apart hu hj ne).resolve_left
      (not_le.mpr (lt_of_le_of_lt (s.1.ge.trans h₁) U.lt))
    exact le_iff.mpr ⟨s.2.1.ge.trans lo, h₂.trans s.2.2.ge⟩
  · exact fun _ hu _ hv => hp.apart (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv)
  · have hcl : IsClosed (⋃ U ∈ p.erase J, (U : Set ℝ)) :=
      (p.erase J).finite_toSet.isClosed_biUnion fun U _ => U.isClosed
    have hin : Set.Ioc K.lo K.hi ⊆ ⋃ U ∈ p.erase J, (U : Set ℝ) := by
      intro r hr
      have hrk : r ∈ K := ⟨hr.1.le, hr.2⟩
      obtain ⟨U,hu,hru⟩ := hp.cover r (s.right_le hrk)
      have ne : U ≠ J := by
        rintro rfl
        exact hr.1.not_ge (hru.2.trans s.2.1.le)
      exact Set.mem_iUnion₂.mpr ⟨U, Finset.mem_erase.mpr ⟨ne,hu⟩, hru⟩
    have hcov := closure_minimal hin hcl
    rw [closure_Ioc K.lt.ne] at hcov
    intro r hr
    obtain ⟨U,hU,e⟩ := Set.mem_iUnion₂.mp (hcov hr)
    exact ⟨U,hU,e⟩

/-- Induction by splitting off the leftmost piece. -/
theorem Partition.induction
    {motive : ∀ I p, Partition I p → Prop} (h : I.Partition p)
    (singleton : ∀ I, motive I {I} (partition_singleton I))
    (split : ∀ {I J K p} (s : Split I J K) (hp : Partition K p),
      J ∉ p → motive K p hp →
      motive I (insert J p) (s.bisect.insert hp)) :
    motive I p h := by
  induction p using Finset.strongInductionOn generalizing I with
  | _ p ih =>
    obtain ⟨J,hj,e⟩ := h.cover _ I.lo_mem
    obtain ⟨hl,hh⟩ := le_iff.mp (h.le hj)
    have lo := hl.antisymm e.1
    rcases hh.eq_or_lt with eq | lt
    · obtain rfl := Sector.ext lo eq.symm
      obtain rfl := h.eq_singleton hj
      exact singleton _
    obtain ⟨K,s⟩ := split_of_left lo lt
    have hc := split s (h.split_off s hj) (Finset.notMem_erase _ _)
      (ih _ (Finset.erase_ssubset hj) _)
    simpa only [Finset.insert_erase hj] using hc

end

theorem Partition.sum {α : Type*} [AddCommMonoid α] (hp : I.Partition p)
    (f : Sector → α)
    (hf : ∀ ⦃I J K : Sector⦄, I.Split J K → f I = f J + f K) :
    f I = ∑ J ∈ p, f J := by
  classical
  induction hp using Partition.induction with
  | singleton => simp
  | split s _ hn ih => rw [hf s, ih, Finset.sum_insert hn]

end OAI.NumberTheory.Beal.Cone.Sector
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Frames
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instIsDirectedOrderElemChartIci _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instPreorderChart _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.instNeBotChartCharts _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.Chart.map_sectionMap _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : ι → Type}
variable {b c d b' c' : ∀ i, Body (L.lab i) (X i)}

/-! ### Weak validity -/

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

/-! ### Construction -/

theorem weak_zero : Weak L (fun i => (0 : Body (L.lab i) (X i))) where
  taps := Eventually.of_forall fun _ => ⟨∅, Body.nonneg _⟩
  neg := fle_eq (Eventually.of_forall fun _ => by simp)
  shear := fle_eq (Eventually.of_forall fun _ => by simp)

theorem weak_sum {κ : Type*} (p : Finset κ) {b : κ → ∀ i, Body (L.lab i) (X i)}
    (h : ∀ j, Weak L (b j)) : Weak L (fun i => ∑ j ∈ p, b j i) := by
  classical
  induction p using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact weak_zero
  | @insert j p hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Constructors
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instIsDirectedOrderElemChartIci _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instPreorderChart _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.instNeBotChartCharts _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {A : Env X} {B : Env Y}

theorem additiveEnv_pi {κ : Type} [Finite κ] {X : κ → Type}
    [∀ j, AddCommGroup (X j)] {A : ∀ j, Env (X j)}
    (h : ∀ j, AdditiveEnv (A j)) :
    AdditiveEnv (Env.pi A) where
  add _ _ _ _ _ hx hy j := (h j).add (hx j) (hy j)
  neg _ _ _ hx j := (h j).neg (hx j)

end

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {b : ∀ i, Body (L.lab i) (X i)} {b' : ∀ i, Body (L.lab i) (Y i)}

theorem valid_sum {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {b : ∀ j i, Body (L.lab i) (X j i)}
    (hb : ∀ j, Valid L (b j))
    {f : ∀ j i, Z i → X j i}
    (add : ∀ j i x y, f j i (x+y) = f j i x + f j i y)
    (inj : ∀ i x y, (∀ j, f j i x = f j i y) → x = y) :
    Valid L (fun i => ∑ j, (b j i).comap (f j i)) := by
  apply (weak_sum _ fun j => (weak (hb j)).comap (add j)).valid
  have hs : ∀ᶠ i in u, ∀ j, (b j i).Sep :=
    eventually_all.mpr fun j => valid_sep (hb j)
  filter_upwards [hs] with i hi
  let g (z : Z i) (j : κ) := f j i z
  have hg : Function.Injective g := fun x y e => inj i x y (congrFun e)
  simpa only [Body.comap_sum, Body.comap_comap, Function.comp_def, g] using (Body.sep_pi hi).comap hg

namespace Raw

abbrev pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (P : ∀ j, Raw L (X j)) :
    Raw L (fun i => ∀ j, X j i) where
  Y i := ∀ j, (P j).Y i
  B i := Env.pi (fun j => (P j).B i)
  addB _ := additiveEnv_pi (fun j => (P j).addB _)
  b i := ∑ j, ((P j).b i).comap (fun p => (p.1 j, p.2 j))
  valid := by
    apply valid_sum (fun j => (P j).valid)
    · intros; rfl
    · intro i x y h
      exact Prod.ext (funext fun j => (Prod.mk.inj (h j)).1)
        (funext fun j => (Prod.mk.inj (h j)).2)

end Raw
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Context
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instIsDirectedOrderElemChartIci _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instPreorderChart _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.instNeBotChartCharts _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

namespace Ctx

/-! ### Extension and isomorphism -/

theorem iso_swap (Γ : Ctx L C) (Δ : Ctx L D) :
    (Γ.prod Δ).Iso (Δ.prod Γ) (fun _ => Equiv.prodComm ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_comm
  body := Eventually.of_forall fun _ => by
    simp only [prod_b, Body.comap_add, Body.comap_comap]
    exact add_comm ..

/-! ### Shifting -/

/-! ### Typing -/

/-! ### Price -/

end Ctx

/-! ### Drift -/

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_FreeProbes
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instIsDirectedOrderElemChartIci _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instPreorderChart _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.instNeBotChartCharts _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.Chart.map_sectionMap _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

theorem tap_pi {κ : Type} [Fintype κ] (K : PriceModel)
    {X : Type} [Finite X] {Y : κ → Type} (a : Plane)
    (f : X → ∀ j, Y j) :
    Body.tap K a f = ∑ j, Body.tap K a (fun x => f x j) := by
  unfold Body.tap
  rw [← Body.view_join]
  refine congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext fun b x y => ?_)
  exact ⟨fun h j e => congrFun (h e) j, fun h e => funext fun j => h j e⟩

namespace Ctx

variable {b c : ∀ i, Body (L.lab i) (C i)}

variable [Costs]

theorem free_sum {κ : Type*} {p : Finset κ} {b : κ → ∀ i, Body (L.lab i) (C i)} :
    Γ.Free (fun i => ∑ j ∈ p, b j i) ↔ ∀ j ∈ p, Γ.Free (b j) := by
  classical
  induction p using Finset.induction with
  | empty => simp [free_zero]
  | @insert j p hj ih => simp [hj, free_add, ih]

theorem at_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : ∀ i, C i → ∀ j, X j i} :
    Γ.At s x ↔ ∀ j, Γ.At s (fun i c => x i c j) := by
  let := Fintype.ofFinite κ
  simp_rw [At, tap_pi _ _ (x _)]
  rw [free_sum]
  simp

end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_RawProducts
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instIsDirectedOrderElemChartIci _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instPreorderChart _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.instNeBotChartCharts _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]

theorem Ctx.price_pi {κ : Type} [Fintype κ] {C : κ → ι → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx L (C j)) : (Ctx.pi Γ).price = ∑ j, (Γ j).price := by
  unfold price
  rw [← Asymptotic.mk_sum]
  have h : ∀ᶠ i in u, ∀ j, ((Γ j).b i).Sep :=
    eventually_all.mpr fun j => (Γ j).sep
  exact Asymptotic.mk_congr (h.mono fun _ h => Costs.cost_pi _ h)

section

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]

theorem Raw.seed_price_pi (P : ∀ j, Raw L (X j)) :
    (Raw.pi P).seed.price = ∑ j, (P j).seed.price := by
  have he : (Raw.pi P).seed = Ctx.pi (fun j => (P j).seed) := by
    refine Ctx.ext rfl ?_
    funext i
    simp only [seed_b, pi, Ctx.pi_b, Body.comap_sum, Body.comap_comap]
    rfl
  rw [he, Ctx.price_pi]

end
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationTyping
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instIsDirectedOrderElemChartIci _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.instNeBotChartCharts _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

theorem adm_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.Adm x ↔ ∀ j, W.Adm (fun i w => x i w j) :=
  ⟨fun h j => h.map fun _ x => x j,
   fun h => (eventually_all.mpr h).mono fun _ hc =>
    (eventually_all.mpr hc).mono fun _ h ω => funext fun j => h j ω⟩

theorem Local.congr (hx : W.Local A x) (h : ∀ᶠ i in u, x i = x' i) : W.Local A x' :=
  ⟨hx.1.congr h, hx.2.mono fun _ hc => (hc.and h).mono fun i hi => by
    show Env.Local _ _ (fun _ => x' i _)
    rw [← hi.2]
    exact hi.1⟩

theorem local_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Local (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Local (A j) (fun i w => x i w j) := by
  refine ⟨fun h j => h.map (.of_forall fun _ _ _ _ r => r j), ?_⟩
  intro h
  exact ⟨adm_pi.mpr fun j => (h j).1,
    (eventually_all.mpr fun j => (h j).2).mono fun _ hc =>
      (eventually_all.mpr hc).mono fun _ hi _ _ _ r j => hi j r⟩

theorem Typed.of_factors (hx : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Typed I y :=
  ⟨hx.1.of_factors h, hx.2.mono fun _ hc =>
    (hc.and h).mono fun _ hi _ _ r => hi.2 _ _ (hi.1 r)⟩

theorem Typed.congr (hx : W.Typed I x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Typed I x' :=
  local_atom.mp ((local_atom.mpr hx).congr h)

theorem typed_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.Typed I x ↔ ∀ j, W.Typed I (fun i w => x i w j) := by
  refine ⟨fun h j => h.map fun _ x => x j, ?_⟩
  intro h
  exact ⟨adm_pi.mpr fun j => (h j).1,
    (eventually_all.mpr fun j => (h j).2).mono fun _ hc =>
      (eventually_all.mpr hc).mono fun _ hi _ _ r => funext fun j => hi j r⟩

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationTransport
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

variable {c d : Chart L}

variable [Costs]

variable {x : ∀ i, c.C i → X i}

theorem lift_at (hc : W.root ≤ c) (h : (W.ctx c).At s x) :
    W.AtSeq s (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationAssignments
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

theorem Assigns.loc (hx : W.Assigns A x) : W.Local A x := (assigns_iff.mp hx).1

theorem Assigns.typed (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    W.Typed I (fun i w => f i (x i w)) :=
  hx.loc.typed hf

theorem assigns_atom :
    W.Assigns (fun i => Env.atom I (X i)) x ↔ W.Typed I x ∧ W.At 0 x := by
  rw [assigns_iff, local_atom]

variable [Costs]

theorem AtSeq.congr (hx : W.AtSeq s x) (h : ∀ᶠ i in u, x i = x' i) :
    W.AtSeq s x' :=
  hx.of_factors (h.mono fun i hi => by rw [hi]; simp)

theorem AtSeq.pair (hx : W.AtSeq s x) (hy : W.AtSeq s y) :
    W.AtSeq s (fun i w => (x i w, y i w)) :=
  ⟨hx.1.pair hy.1, (hx.2.and hy.2).mono fun _ hc => hc.1.pair hc.2⟩

theorem AtSeq.map₂ (hx : W.AtSeq s x) (hy : W.AtSeq s y)
    (f : ∀ i, X i → Y i → Z i) :
    W.AtSeq s (fun i w => f i (x i w) (y i w)) :=
  (hx.pair hy).map fun i z => f i z.1 z.2

theorem atSeq_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.AtSeq s x ↔ ∀ j, W.AtSeq s (fun i w => x i w j) := by
  refine ⟨fun h j => h.map fun _ x => x j, ?_⟩
  intro h
  exact ⟨adm_pi.mpr fun j => (h j).1,
    (eventually_all.mpr fun j => (h j).2).mono fun _ hc => Ctx.at_pi.mpr hc⟩

theorem At.of_factors (hx : W.At a x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.At a y :=
  AtSeq.of_factors hx h

theorem At.congr (hx : W.At a x) (h : ∀ᶠ i in u, x i = x' i) :
    W.At a x' :=
  AtSeq.congr hx h

theorem At.pair (hx : W.At a x) (hy : W.At a y) :
    W.At a (fun i w => (x i w, y i w)) :=
  AtSeq.pair hx hy

theorem At.map₂ (hx : W.At a x) (hy : W.At a y)
    (f : ∀ i, X i → Y i → Z i) :
    W.At a (fun i w => f i (x i w) (y i w)) :=
  AtSeq.map₂ hx hy f

theorem at_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.At a x ↔ ∀ j, W.At a (fun i w => x i w j) :=
  atSeq_pi

theorem Assigns.map (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    W.Assigns B (fun i w => f i (x i w)) :=
  assigns_iff.mpr ⟨hx.loc.map hf,hx.zero.map _⟩

theorem assigns_prod {z : W.Val (fun i => X i × Y i)} :
    W.Assigns (fun i => (A i).prod (B i)) z ↔
      W.Assigns A (fun i w => (z i w).1) ∧ W.Assigns B (fun i w => (z i w).2) := by
  constructor
  · exact fun h => ⟨h.map (.of_forall fun _ => Env.local_fst),
                     h.map (.of_forall fun _ => Env.local_snd)⟩
  · rintro ⟨hx,hy⟩
    exact assigns_iff.mpr ⟨local_prod.mpr ⟨hx.loc, hy.loc⟩, hx.zero.pair hy.zero⟩

theorem Adm.exists_at (h : W.Adm x) : ∃ t : ι → ℝ, W.AtSeq (fun i => up (t i)) x := by
  obtain ⟨c,hc,r⟩ := (W.eventually_root_le.and h).exists
  obtain ⟨t,ht⟩ := (W.ctx c).exists_at
  exact ⟨t, (lift_at hc (ht.map (c.eval x))).congr (r.mono fun _ hi => funext hi)⟩

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationSupplies
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

section
variable {b b' : ∀ i, Body (L.lab i) (X i)}

theorem free_sum [Costs] {κ : Type} [Fintype κ]
    {b : κ → ∀ i, Body (L.lab i) (X i)} :
    W.Free (fun i => ∑ j, b j i) x ↔ W.Adm x ∧ ∀ j, W.Free (b j) x := by
  unfold Free
  simp only [Body.comap_sum, Ctx.free_sum, Finset.mem_univ, forall_true_left, eventually_all]
  exact ⟨fun h => ⟨h.1, fun j => ⟨h.1,h.2 j⟩⟩, fun h => ⟨h.1, fun j => (h.2 j).2⟩⟩

end

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Raw L X} {Q : Raw L Y}

variable [Costs]

theorem supplies_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Raw L (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Supplies (Raw.pi P) x ↔ ∀ j, W.Supplies (P j) (fun i w => x i w j) := by
  simp_rw [supplies_iff]
  constructor
  · rintro ⟨y, hy, hf⟩ j
    exact ⟨_, local_pi.mp hy j, (free_comap.mp ((free_sum.mp hf).2 j)).2⟩
  · intro h
    choose y hy hf using h
    have had := (adm_pi (x := x)).mpr fun j => (hf j).1.map fun _ => Prod.fst
    have hloc : W.Local (Raw.pi P).B (fun i w j => y j i w) := local_pi.mpr hy
    exact ⟨_, hloc, free_sum.mpr ⟨had.pair hloc.1, fun j =>
      free_comap.mpr ⟨had.pair hloc.1, hf j⟩⟩⟩

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeBasic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup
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

variable {P Q : Probe L I X}

namespace World

theorem Has.congr (hx : W.Has P x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Has P x' := by
  rw [has_iff] at hx ⊢
  exact ⟨hx.1.congr h, hx.2.congr h⟩

variable [Costs]

theorem Has.sub (hx : W.Has P x) (hx' : W.Has P x') :
    W.Has P (x - x') := by rw [sub_eq_add_neg]; exact hx.add hx'.neg

theorem has_sum {κ : Type*} {x : κ → W.Val X} {d : Finset κ}
    (h : ∀ j ∈ d, W.Has P (x j)) :
    W.Has P (∑ j ∈ d, x j) := by
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

end World

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeElementary
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

variable {P : Probe L I X}

namespace Probe

def pi {κ : Type} [Finite κ] {Y : κ → ι → Type}
    [∀ j i, Finite (Y j i)] [∀ j i, AddCommGroup (Y j i)]
    (Q : ∀ j, Probe L I (Y j)) : Probe L I (fun i => ∀ j, Y j i) :=
  letI := Fintype.ofFinite κ
  mk I (Raw.pi (fun j => (Q j).rep))

end Probe

variable [Costs]

namespace World

theorem has_tap :
    W.Has (Probe.tap a : Probe L I X) x ↔ W.Typed I x ∧ W.At a x :=
  has_tapSeq

theorem has_shift :
    (W.shift a).Has (P.shift a) x ↔ W.Has P x :=
  has_shiftSeq

theorem has_mk_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Raw L (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Has (Probe.mk I (Raw.pi P)) x ↔
      ∀ j, W.Has (Probe.mk I (P j)) (fun i w => x i w j) := by
  simp only [has_mk]
  rw [typed_pi, supplies_pi, forall_and]

theorem has_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Probe L I (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Has (Probe.pi P) x ↔ ∀ j, W.Has (P j) (fun i w => x i w j) := by
  simp only [Probe.pi, has_mk_pi, Probe.mk_rep]

end World

namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

theorem mk_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (P : ∀ j, Raw L (X j)) :
    mk I (Raw.pi P) = pi (fun j => mk I (P j)) :=
  ext fun _ _ => has_mk_pi.trans has_pi.symm

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeLinear
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

namespace Probe

def pull (P : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) : Probe L I X :=
  (tap a).ask P f

def transfer (Q : Probe L I Y) (f : ∀ i, X i →+ Y i)
    (P : Probe L I X) : Probe L I Y :=
  P.tr Q f

end Probe

variable [Costs]

namespace World

variable {P : Probe L I X} {Q : Probe L J Y}

theorem has_pull {P : Probe L I Y} {f : ∀ i, X i →+ Y i} :
    W.Has (P.pull a f) x ↔ W.Has (Probe.tap a : Probe L I X) x ∧
      W.Has P (fun i w => f i (x i w)) :=
  has_ask le_rfl

theorem has_transfer {Q : Probe L I Y} {f : ∀ i, X i →+ Y i} :
    W.Has (Q.transfer f P) y ↔
      ∃ x : W.Val X, W.Has P x ∧ W.Has Q (fun i w => y i w - f i (x i w)) :=
  has_tr le_rfl

end World

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbePort
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

namespace Probe

variable [Costs]

variable {P Q : Probe L I X}

theorem eq_of_len_le (h : P ≤ Q) (hl : Q.len ≤ P.len) : P = Q :=
  eq_of_len h (le_antisymm (len_mono h) hl)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeProducts
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

namespace Raw

theorem port_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (I : Sector) (P : ∀ j, Raw L (X j)) :
    (Ctx.pi (fun j => (P j).port I)).Iso ((pi P).port I)
      (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) where
  env := .of_forall fun i _ _ _ =>
    ⟨fun h j => ⟨fun k => congrFun (h.1 k) j, h.2 j⟩,
      fun h => ⟨fun k => funext fun j => (h j).1 k, fun j => (h j).2⟩⟩
  body := .of_forall fun i => by
    rw [port_b, Ctx.pi_b, Body.comap_sum]
    simp only [port_b, Body.comap_comap]
    rfl

end Raw

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem len_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (P : ∀ j, Probe L I (X j)) :
    (pi P).len = ∑ j, (P j).len := by
  have he := mk_pi (I := I) (fun j => (P j).rep)
  simp only [mk_rep] at he
  rw [← he, len_mk]
  simp_rw [len_def]
  unfold Raw.len
  rw [(Raw.port_pi ..).price, Ctx.price_pi, Raw.seed_price_pi, Finset.sum_sub_distrib]

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeDefect
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

theorem defect_tap_right (h : tap a ≤ P) : P.defect (tap a) = P.cap a :=
  defect_of_ge h

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeTap
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

namespace Probe

theorem tap_mono (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    (tap a : Probe L I X) ≤ tap b :=
  tapSeq_mono (.of_forall fun _ => h)

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeShift
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

theorem shiftSeq_sup (P Q : Probe L I X) (a : ι → Plane) :
    (P ⊔ Q).shiftSeq a = P.shiftSeq a ⊔ Q.shiftSeq a := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  simp only [has_sup, has_shiftSeq]

theorem defect_sub_defect (P Q : Probe L I X) :
    P.defect Q - Q.defect P = P.len - Q.len := by
  rw [defect,defect,sup_comm]
  abel

end

theorem shift_tap (a b : Plane) :
    (tap a : Probe L I X).shift b = tap (a+b) :=
  shiftSeq_tapSeq _ _

theorem shift_sup (P Q : Probe L I X) (a : Plane) :
    (P ⊔ Q).shift a = P.shift a ⊔ Q.shift a :=
  shiftSeq_sup _ _ _

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbePull
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

theorem tap_le_pull (a : Plane) : tap a ≤ F.pull a f :=
  le_iff.mpr fun _ _ h => (has_pull.mp h).1

theorem pull_tap (a : Plane) : (tap a : Probe L I Y).pull a f = tap a := by
  refine le_antisymm ?_ (tap_le_pull f _ a)
  rw [le_iff]
  intro W x hx
  obtain ⟨ht,ha⟩ := has_tap.mp hx
  exact has_pull.mpr ⟨hx, has_tap.mpr ⟨ht.map _, ha.map _⟩⟩

theorem pull_sup (a : Plane) :
    (F ⊔ G).pull a f = F.pull a f ⊔ G.pull a f := by
  refine ext fun _ _ => ?_
  rw [has_pull,has_sup,has_sup,has_pull,has_pull]
  rw [and_and_and_comm, and_self]

theorem pull_mono {F G : Probe L I Y} (h : F ≤ G) :
    F.pull a f ≤ G.pull a f := by
  rw [← sup_eq_right, ← pull_sup, sup_eq_right.mpr h]

theorem shift_pull (a b : Plane) :
    (F.pull a f).shift b = (F.shift b).pull (a+b) f := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  change (W.shift b).Has _ _ ↔ _
  rw [has_pull, ← shift_tap, has_shift, has_shift, has_pull]

theorem pull_raise (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    F.pull b f = F.pull a f ⊔ tap b := by
  refine ext fun _ _ => ?_
  rw [has_pull,has_sup,has_pull]
  exact ⟨fun k => ⟨⟨k.1.mono (tap_mono h),k.2⟩,k.1⟩, fun k => ⟨k.2,k.1.2⟩⟩

theorem has_pull_send :
    W.Has (F.pull a f) x ↔
      W.Has (tap a : Probe L I X) x ∧ W.Has F (W.send f x) :=
  has_pull

theorem has_transfer_send :
    W.Has (F.transfer f P) y ↔
      ∃ x, W.Has P x ∧ W.Has F (y - W.send f x) :=
  has_transfer

theorem transfer_le (P : Probe L I X) : F.transfer f P ≤ F := by
  rw [le_iff]
  intro W x hx
  rw [has_transfer_send]
  exact ⟨0, has_zero, by simpa⟩

theorem len_transfer (h : tap a ≤ P) :
    (F.transfer f P).len = F.len - (F.pull a f).defect P := by
  have hsup : F.pull a f ⊔ P = P.ask F f := by
    refine ext fun W x => ?_
    rw [has_sup, has_pull_send, has_ask le_rfl]
    exact ⟨fun k => ⟨k.2,k.1.2⟩, fun k => ⟨⟨k.1.mono h,k.2⟩,k.1⟩⟩
  rw [transfer, defect, hsup, sub_sub_eq_add_sub, eq_sub_iff_add_eq]
  rw [add_comm, len_ask_add_tr _ _ _ le_rfl, add_comm]

theorem pull_transfer (h : tap a ≤ P) :
    (F.transfer f P).pull a f = P ⊓ F.pull a f := by
  refine ext fun W x => ?_
  rw [has_pull_send, has_transfer_send, has_inf]
  constructor
  · rintro ⟨hx,z,hz,hf⟩
    refine ⟨z,hz,?_⟩
    rw [has_pull_send, map_sub]
    exact ⟨hx.sub (hz.mono h),hf⟩
  · rintro ⟨z,hz,hg⟩
    rw [has_pull_send,map_sub] at hg
    exact ⟨by simpa using hg.1.add (hz.mono h), z, hz, hg.2⟩

theorem le_transfer_iff (h : tap a ≤ P) :
    G ≤ F.transfer f P ↔ G ≤ F ∧ G.pull a f ≤ P := by
  constructor
  · intro k
    refine ⟨k.trans (transfer_le f F P), (pull_mono f k).trans ?_⟩
    rw [pull_transfer f F h]
    exact inf_le_left
  · rintro ⟨h₁,h₂⟩
    rw [le_iff]
    intro W y
    rw [has_transfer_send]
    rintro ⟨x,hx,hy⟩
    have k := hx.mono h₂
    rw [has_pull_send] at k
    simpa using (hy.mono h₁).add k.2

theorem defect_pull_le (a : Plane) :
    (F.pull a f).defect (G.pull a f) ≤ F.defect G := by
  have ht := tap_le_pull f G a
  have k := len_mono ((le_transfer_iff f F (F ⊓ G) ht).mpr
    ⟨inf_le_left,pull_mono f inf_le_right⟩)
  rw [len_transfer f F ht, le_sub_comm] at k
  rw [defect_eq_sub_inf F G]
  exact k

theorem cap_pull_le (h : tap a ≤ F) : (F.pull a f).cap a ≤ F.cap a := by
  rw [← defect_tap_right (tap_le_pull f F a), ← defect_tap_right h, ← pull_tap (Y := Y) f a]
  exact defect_pull_le _ _ _ _

theorem cap_pull_of_surjective (h : tap a ≤ F)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull a f).cap a = F.cap a := by
  have e : F.transfer f (tap a) = tap a := by
    refine le_antisymm ?_ ((le_transfer_iff f F _ le_rfl).mpr ⟨h,(pull_tap f a).le⟩)
    rw [le_iff]
    intro W y hy
    rw [has_transfer]
    let g := fun i => Function.invFun (f i)
    obtain ⟨ht,ha⟩ := has_tap.mp hy
    refine ⟨_, has_tap.mpr ⟨ht.map g,ha.map g⟩, has_zero.congr ?_⟩
    filter_upwards [hf] with i hi
    funext w
    rw [Function.rightInverse_invFun hi, sub_self]
    rfl
  have k := len_transfer f F (a := a) le_rfl
  rw [e, defect_tap_right (tap_le_pull f F a)] at k
  change _ = F.len - (tap a : Probe L I Y).len
  rw [k, sub_sub_cancel]

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeDisplacement
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

namespace Raw

end Raw
variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem shift_mono (P : Probe L I X) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    P.shift a ≤ P.shift b :=
  P.shiftSeq_mono (.of_forall fun _ => h)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeRestriction
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

namespace Probe
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World
variable {P Q : Probe L I X}

theorem res_tap (a : Plane) (h : J ≤ I) :
    (tap a : Probe L I X).res J = tap a := res_tapSeq _ h

variable [Costs]

theorem res_ask (P : Probe L I X) (Q : Probe L I Y) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (P.ask Q f).res J = (P.res J).ask (Q.res J) f := by
  refine ext fun W x => ?_
  rw [has_res h, has_ask le_rfl, has_ask le_rfl, has_res h, has_res h]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩, h.1.send _, h.2.2⟩,
    fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem res_pull (Q : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.pull a f).res J = (Q.res J).pull a f := by
  rw [pull, res_ask _ _ _ h, res_tap _ h]
  rfl

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeAngular
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup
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

namespace Probe
open MeasureTheory Topology

variable [Costs]
variable {P Q : Probe L I X}

theorem len_partition (P : Probe L I X) {p : Finset Sector} (h : I.Partition p) :
    P.len = ∑ J ∈ p, (P.res J).len := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  exact (h.sum (fun I => (mk I P).len)
    (fun _ _ _ s => by rw [len_split _ s, ← mk_res _ s.left_le, ← mk_res _ s.right_le])).trans
      (Finset.sum_congr rfl fun _ hj => by rw [← mk_res _ (h.le hj)])

theorem defect_partition (P Q : Probe L I X) {p : Finset Sector} (h : I.Partition p) :
    P.defect Q = ∑ J ∈ p, (P.res J).defect (Q.res J) := by
  rw [defect, len_partition _ h, len_partition Q h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ hj => ?_
  rw [res_sup _ _ (h.le hj)]
  rfl

/-- If identical outside J, the defect is all in J. -/
theorem defect_local (h : J ≤ I) (hout : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) :
    P.defect Q = (P.res J).defect (Q.res J) := by
  induction h using Sector.subsector_induction with
  | self => simp
  | @split I I' K s h _ ih =>
    rw [defect_partition _ _ s.pair, Finset.sum_pair s.apart.ne,
      defect_eq_zero.mpr (hout K s.right_le (s.apart.mono h le_rfl)), add_zero, ih,
      res_res _ s.left_le h, res_res _ s.left_le h]
    intro U hu ha
    rw [res_res _ s.left_le hu, res_res _ s.left_le hu]
    exact hout U (hu.trans s.left_le) ha

/-- Test on a subsector and its exterior. -/
theorem le_of_res (h : J ≤ I) (h₁ : P.res J ≤ Q.res J)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) :
    P ≤ Q := by
  rwa [← defect_eq_zero, defect_local h h₂, defect_eq_zero]

theorem eq_of_res (h : J ≤ I) (h₁ : P.res J = Q.res J)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K = Q.res K) :
    P = Q :=
  le_antisymm
    (le_of_res h h₁.le (fun K k a => (h₂ K k a).le))
    (le_of_res h h₁.ge (fun K k a => (h₂ K k a).ge))

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeFocus
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

theorem res_focus_apart (P : Probe L J X) (a : Plane) (h : J ≤ I)
    (k : K ≤ I) (hk : J.Apart K) :
    (P.focus I a).res K = tap a := by
  rw [focus, dite_eq_left h]
  exact ((surgery P _ h).choose_spec.2 K k hk).trans (res_tap _ k)

theorem eq_focus {P : Probe L J X} (h : J ≤ I)
    (hj : Q.res J = P) (hk : ∀ K ≤ I, J.Apart K → Q.res K = tap a) :
    Q = P.focus I a :=
  eq_of_res h (hj.trans (res_focus _ _ h).symm) (fun K k ha =>
    (hk K k ha).trans (res_focus_apart _ _ h k ha).symm)

theorem defect_focus (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).defect (Q.focus I a) = P.defect Q := by
  rw [defect_local h, res_focus _ _ h, res_focus _ _ h]
  intro K k ha
  rw [res_focus_apart _ _ h k ha, res_focus_apart _ _ h k ha]

theorem focus_mono {P Q : Probe L J X} (h : J ≤ I) (hle : P ≤ Q) :
    P.focus I a ≤ Q.focus I a := by
  rwa [← defect_eq_zero, defect_focus _ _ _ h, defect_eq_zero]

theorem focus_le_iff {P : Probe L J X} (h : J ≤ I) (hq : tap a ≤ Q) :
    P.focus I a ≤ Q ↔ P ≤ Q.res J :=
  ⟨fun hp => (res_focus _ _ h).ge.trans (res_mono h hp),
    fun hp => le_of_res h ((res_focus _ _ h).le.trans hp) (fun _ k ha => by
      rw [res_focus_apart _ _ h k ha, ← res_tap _ k]
      exact res_mono k hq)⟩

theorem focus_tap (a : Plane) (h : J ≤ I) :
    (tap a : Probe L J X).focus I a = tap a :=
  (eq_focus h (res_tap _ h) (fun _ k _ => res_tap _ k)).symm

theorem cap_focus (P : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).cap a = P.cap a := by
  rw [cap, ← focus_tap _ h, ← defect_sub_defect, defect_focus _ _ _ h,
    defect_focus _ _ _ h, defect_sub_defect]
  rfl

theorem focus_sup (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P ⊔ Q).focus I a = P.focus I a ⊔ Q.focus I a := by
  symm
  apply eq_focus h
  · rw [res_sup _ _ h, res_focus _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_sup _ _ k, res_focus_apart _ _ h k ha, res_focus_apart _ _ h k ha, sup_idem]

theorem pull_focus (Q : Probe L J Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.focus I a).pull a f = (Q.pull a f).focus I a := by
  apply eq_focus h
  · rw [res_pull _ _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_pull _ _ _ k, res_focus_apart _ _ h k ha, pull_tap]

/-! ## Masks -/

theorem res_mask (a b : Plane) (h : J ≤ I) :
    (mask J a b : Probe L I X).res J = tap b := res_focus _ _ h

theorem res_mask_apart (a b : Plane) (h : J ≤ I)
    (k : K ≤ I) (hk : J.Apart K) :
    (mask J a b : Probe L I X).res K = tap a :=
  res_focus_apart _ _ h k hk

theorem mask_mono (h : J ≤ I) (hbc : ∀ r ∈ J, temp r b ≤ temp r c) :
    (mask J a b : Probe L I X) ≤ mask J a c :=
  focus_mono h (tap_mono hbc)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbePack
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

variable {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}
variable {I J : Sector}

namespace Probe

variable [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
variable (P Q : ∀ i, Probe (L i) I (X i))

def pack (P : ∀ i, Probe (L i) I (X i)) :
    Probe (Series.pack u L) I (fun z => X z.1 z.2) :=
  mk I (Raw.pack u (fun i => (P i).rep))

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadLogic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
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
variable {R S : Read L A} {p q : ProbeRequest L X} {x x' : W.Val X}

variable [Costs]

namespace World

theorem Sees.mono (hx : W.Sees S x) (h : R ≤ S) : W.Sees R x :=
  Read.le_iff.mp h W x hx

end World

theorem Read.mk_join : mk A (p.join q) = mk A p ⊔ mk A q :=
  ext fun _ _ _ => World.sees_join.trans World.sees_sup.symm

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadEvaluation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run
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

variable {p q : ProbeRequest L X}

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [Costs]

namespace Ctx

theorem eval_mono (hx : Γ.Assigns A x) (h : R ≤ S) :
    Γ.eval R x ≤ Γ.eval S x :=
  charge_mono hx (by simpa)

theorem eval_nonneg (Γ : Ctx L D) (R : Read L A) (x : ∀ i, D i → X i) :
    0 ≤ Γ.eval R x :=
  inc_nonneg _ _ _

/-- Evaluate the sup by requesting the first ticket. -/
theorem eval_mk_sup (hx : Γ.Assigns A x) (p : ProbeRequest L X) (S : Read L A) :
    Γ.eval (Read.mk A p ⊔ S) x =
      Γ.charge p x + (Γ.request p x).eval S (fun i z => x i z.1) := by
  cases S
  rw [← Read.mk_join, eval_mk hx, eval_mk (hx.ext (Γ.request_ext p x))]
  exact inc_prod ..

end Ctx

theorem Ctx.eval_sup (hx : Γ.Assigns A x) (R S : Read L A) :
    Γ.eval (R ⊔ S) x =
      Γ.eval R x + (Γ.request R.rep x).eval S (fun i z => x i z.1) := by
  simpa [eval] using eval_mk_sup hx R.rep S

theorem Read.le_of_eval (h : ∀ (D : ι → Type)
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (Γ : Ctx L D) (x : ∀ i, D i → X i), Γ.Assigns A x →
    Γ.eval S x = 0 → Γ.eval R x ≤ 0) :
    R ≤ S := by
  rw [← mk_rep R, ← mk_rep S, mk_le_iff]
  intro D _ _ Γ x hx k D' _ _ Δ f e
  exact le_antisymm (h _ _ _ (hx.ext e) (k.ext e).inc) (Δ.eval_nonneg R _)

theorem Ctx.Iso.eval {f : ∀ i, H i ≃ D i} (h : Γ.Iso Δ f)
    (R : Read L A) (x : ∀ i, D i → X i) :
    Δ.eval R (fun i z => x i (f i z)) = Γ.eval R x :=
  h.inc R.rep.P (fun i z => R.rep.f i (x i z))

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBounds
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

namespace Ctx

variable [Costs]

theorem price_base (L : Series u) (A : ∀ i, Env (X i)) :
    (base L A).price = 0 := by
  simp [price, Costs.cost_tap_zero, Asymptotic.mk_const]

end Ctx

namespace Read

def UB (R S : Read L A) (d : Asymptotic u) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Γ : Ctx L D⦄ ⦃x : ∀ i, D i → X i⦄,
    Γ.Assigns A x → Γ.eval R x ≤ Γ.eval S x + d

variable [Costs]

def Bound (R S : Read L A) (d : Asymptotic u) : Prop :=
  ∀ T, (R ⊔ T).cost ≤ (S ⊔ T).cost + d

theorem cost_mono (h : R ≤ S) : R.cost ≤ S.cost :=
  Ctx.eval_mono (Ctx.assigns_base ..) h

theorem le_iff_ub_zero : R ≤ S ↔ R.UB S 0 := by
  constructor
  · intro h D _ _ Γ x hx
    rw [add_zero]
    exact Ctx.eval_mono hx h
  · intro h
    apply le_of_eval
    intro D _ _ Γ x hx k
    simpa only [k, add_zero] using h hx

theorem UB.cost (h : R.UB S d) : R.cost ≤ S.cost + d :=
  h (Ctx.assigns_base ..)

theorem ub_zero (h : R ≤ S) : R.UB S 0 :=
  le_iff_ub_zero.mp h

theorem ub_refl (R : Read L A) : R.UB R 0 := ub_zero le_rfl

omit [Costs] in
theorem UB.trans (h : R.UB S d) (k : S.UB T e) : R.UB T (d+e) := by
  intro D _ _ Γ x hx
  rw [add_comm d, ← add_assoc]
  exact (h hx).trans (add_le_add (k hx) le_rfl)

omit [Costs] in
theorem UB.weaken (h : R.UB S d) (hd : d ≤ e) : R.UB S e :=
  fun _ _ _ _ _ hx => (h hx).trans (add_le_add le_rfl hd)

theorem UB.sup_left (h : R.UB S d) (T : Read L A) :
    (T ⊔ R).UB (T ⊔ S) d := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  exact add_le_add le_rfl (h (hx.ext (Γ.request_ext T.rep x)))

theorem UB.sup_right (h : R.UB S d) (T : Read L A) :
    (R ⊔ T).UB (S ⊔ T) d := by
  rw [sup_comm R, sup_comm S]
  exact h.sup_left T

theorem UB.sup (h : R.UB S d) (k : R'.UB S' e) :
    (R ⊔ R').UB (S ⊔ S') (d+e) :=
  (h.sup_right _).trans (k.sup_left _)

omit [Costs] in
theorem ub_of_approx (h : ∀ ε : ℝ, 0 < ε → R.UB S (d + Asymptotic.const u ε)) :
    R.UB S d := by
  intro D _ _ Γ x hx
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  rw [add_assoc]
  exact h ε hε hx

theorem UB.bound (h : R.UB S d) : R.Bound S d :=
  fun T => (h.sup_right T).cost

theorem Bound.trans (h : R.Bound S d) (k : S.Bound T e) : R.Bound T (d+e) := by
  intro U
  rw [add_comm d, ← add_assoc]
  exact (h U).trans (add_le_add (k U) le_rfl)

theorem Bound.weaken (h : R.Bound S d) (hd : d ≤ e) : R.Bound S e :=
  fun T => (h T).trans (add_le_add le_rfl hd)

theorem Bound.sup_right (h : R.Bound S d) (T : Read L A) :
    (R ⊔ T).Bound (S ⊔ T) d := by
  intro U
  rw [sup_assoc, sup_assoc]
  exact h _

theorem Bound.sup_left (h : R.Bound S d) (T : Read L A) :
    (T ⊔ R).Bound (T ⊔ S) d := by
  rw [sup_comm T R, sup_comm T S]
  exact h.sup_right T

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadComap
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run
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

theorem Ctx.Assigns.typed {x : ∀ i, D i → X i} (hx : Γ.Assigns A x)
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    Γ.Typed I (fun i z => f i (x i z)) := by
  filter_upwards [hx.1,hf] with i hi ki using ki.comp hi

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

variable [Costs]

namespace World

variable {x : W.Val X}

theorem sees_comap
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Local (B i) (f i))
    {T : Read L B} :
    W.Sees (T.comap f : Read L A) x ↔
      W.Assigns A x ∧ W.Sees T (fun i w => f i (x i w)) := by
  rw [Read.comap, sees_mk]
  refine and_congr_right fun hx => ?_
  conv_rhs => rw [← Read.mk_rep T]
  rw [sees_mk, and_iff_right (hx.map hf)]

end World

theorem Ctx.eval_comap (hx : Γ.Assigns A x)
    (S : Read L B) (f : ∀ i, X i → Y i) :
    Γ.eval (S.comap f : Read L A) x = Γ.eval S (fun i z => f i (x i z)) :=
  eval_mk hx (S.rep.comap f)

namespace Read
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

section

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_mk (p : ProbeRequest L X) :
    ((mk A p).comap f : Read L B) = mk B (p.comap f) := by
  refine ext fun W x hx => ?_
  simp only [sees_comap hf, sees_mk, hx, hx.map hf, true_and]

theorem comap_sup (R S : Read L A) :
    ((R ⊔ S).comap f : Read L B) = R.comap f ⊔ S.comap f := by
  refine ext fun W x hx => ?_
  simp [sees_comap hf, hx]

theorem comap_comap [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    {g : ∀ i, Z i → Y i} (hg : ∀ᶠ i in u, (C i).Local (B i) (g i))
    (R : Read L A) :
    ((R.comap f : Read L B).comap g : Read L C) = R.comap (fun i z => f i (g i z)) := by
  have h : ∀ᶠ i in u, (C i).Local (A i) (fun z => f i (g i z)) := by
    filter_upwards [hf,hg] with i hi ki using hi.comp ki
  refine ext fun W x hx => ?_
  simp [sees_comap hg, sees_comap hf, sees_comap h, hx, hx.map hg]

theorem comap_mono (h : R ≤ S) : (R.comap f : Read L B) ≤ S.comap f := by
  rw [le_iff]
  intro W x
  rw [sees_comap hf, sees_comap hf]
  exact fun hx => ⟨hx.1, hx.2.mono h⟩

end

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadRealization
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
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

def Realizes (R : Read L A) (b : ∀ i, Body (L.lab i) (X i)) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Γ : Ctx L D⦄ ⦃x : ∀ i, D i → X i⦄,
    Γ.Assigns A x →
    Γ.eval R x = (Γ.more (fun i => (b i).comap (x i))).price - Γ.price

variable [Costs] {x : ∀ i, D i → X i}

theorem Realizes.cost (h : R.Realizes b) :
    R.cost = Asymptotic.mk u (fun i => (Body.tap (L.lab i) 0 id + b i).cost (A i)) := by
  rw [Read.cost, h (assigns_base ..), price_base, sub_zero]
  simp only [Body.comap_id]
  rfl

omit [Costs] in
theorem Realizes.congr (h : R.Realizes b) (hbc : ∀ᶠ i in u, b i = c i) :
    R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  exact congrArg (· - Γ.price)
    (price_congr rfl (hbc.mono fun _ hi => by simp only [more_b, hi]))

end Read

section Body

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {b : ∀ i, Body (L.lab i) (Y i)}

theorem Read.realizes_mk_ofBody [Costs] [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (h : Valid L b) (f : ∀ i, X i → Y i) :
    (mk A (ProbeRequest.ofBody h f)).Realizes (fun i => (b i).comap (f i)) := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_mk hx]
  simp only [Body.comap_comap]
  exact Γ.inc_ofBody h _

end Body

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadModel
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run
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
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
variable {R S : Read L A} {x : ∀ i, D i → X i}

theorem Ctx.run_ext (Γ : Ctx L D) (r : Rig L X B) (x : ∀ i, D i → X i) :
    Γ.Ext (Γ.run r x) (fun _ => Prod.fst) :=
  ⟨.of_forall fun _ => Env.local_fst, .of_forall fun _ => ⟨_,rfl⟩⟩

namespace Ctx

theorem run_ticket (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    Γ.run (.ticket p) x = Γ.request p x :=
  Ctx.ext (by funext; simp [request]) (by funext; simp [request, Function.comp_def])

theorem run_swap (Γ : Ctx L D) (r : Rig L X B) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    ((Γ.run r x).request p (fun i z => x i z.1)).Iso
      ((Γ.request p x).run r (fun i z => x i z.1)) (fun _ => swap3 ..) where
  env := .of_forall fun _ _ _ _ => and_right_comm
  body := .of_forall fun _ => by
    simp only [run_b, request, att_b, Body.comap_add, Body.comap_comap]
    exact add_right_comm ..

theorem run_join (Γ : Ctx L D) (r : Rig L X B) (s : Rig L X C) (x : ∀ i, D i → X i) :
    (Γ.run (r.join s) x).Iso ((Γ.run r x).run s (fun i z => x i z.1))
      (fun _ => Equiv.prodAssoc ..) where
  env := .of_forall fun _ _ _ _ => and_assoc
  body := .of_forall fun _ => by
    simp only [run_b, Rig.join_b, Body.comap_add, Body.comap_comap]
    exact add_assoc ..

end Ctx

namespace Read
open Ctx

variable [Costs] {r : Rig L X B}

theorem models_ticket (p : ProbeRequest L X) : (mk A p).Models (.ticket p) := by
  intro D _ _ Γ x hx
  rw [eval_mk hx, run_ticket]
  rfl

/-- Telescope with a rig. -/
theorem Models.eval_sup (h : R.Models r) (hx : Γ.Assigns A x) (S : Read L A) :
    Γ.eval (R ⊔ S) x =
      Γ.eval R x + (Γ.run r x).eval S (fun i z => x i z.1) := by
  rw [sup_comm, Ctx.eval_sup hx, h hx, h (hx.ext (Γ.request_ext S.rep x))]
  rw [(Γ.run_swap r S.rep x).price]
  change ((Γ.request S.rep x).price - Γ.price - S.rep.P.seed.price) + _ =
    _ + (((Γ.run r x).request S.rep (fun i z => x i z.1)).price -
      (Γ.run r x).price - S.rep.P.seed.price)
  abel

theorem Models.sup {s : Rig L X C} (h : R.Models r) (k : S.Models s) :
    (R ⊔ S).Models (r.join s) := by
  intro D _ _ Γ x hx
  rw [h.eval_sup hx, h hx, k (hx.ext (Γ.run_ext r x)), (Γ.run_join r s x).price,
    Rig.join_fee]
  abel

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadTap
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

theorem realizes_tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) :
    (tapSeq s f : Read L A).Realizes (fun i => Body.tap (L.lab i) (s i) (f i)) := by
  refine (realizes_mk_ofBody (valid_tap s) (fun i => tapCode (f i))).congr (.of_forall fun _ => ?_)
  rw [Body.comap_tap, Function.id_comp]
  exact le_antisymm (Body.tap_mono _ _ fun _ _ => tapCode_eq.mpr)
    (Body.tap_mono _ _ fun _ _ => tapCode_eq.mp)

theorem cost_tapSeq_atom (a : ι → Plane) :
    (tapSeq a (fun _ => id) : Read L (fun i => Env.atom I (X i))).cost =
      Asymptotic.mk u (fun i => I.width (fun r => max (temp r (a i)) 0) *
        Real.log (Nat.card (X i))) := by
  classical
  rw [(realizes_tapSeq ..).cost]
  refine Asymptotic.mk_congr (.of_forall fun i => ?_)
  beta_reduce
  rw [add_comm, ← Body.taps_singleton, ← Body.taps_singleton _ 0,
    ← Body.taps_union, Finset.singleton_union, Costs.cost_atom _ _ _ (Finset.insert_nonempty ..)]
  simp [Sector.w_pair]

theorem cost_tap_atom (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => Env.atom I (X i))).cost =
      Asymptotic.mk u (fun i => I.width (fun r => max (temp r a) 0) *
        Real.log (Nat.card (X i))) :=
  cost_tapSeq_atom _

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_tapSeq (s : ι → Plane) (g : ∀ i, X i → Z i) :
    ((tapSeq s g : Read L A).comap f : Read L B) =
      tapSeq s (fun i y => g i (f i y)) := by
  refine ext fun W x hx => ?_
  simp [World.sees_comap hf, World.sees_tapSeq, hx, hx.map hf]

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadInterpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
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

theorem mix_eq (t : ℝ) (x : Asymptotic u) :
    (1 - t) • x + t • x = x := by rw [← add_smul, sub_add_cancel, one_smul]

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

def Interp (t : ℝ) (R₀ R₁ Rm : Read L A) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ S₀ S₁ Sm : Read L A, Nonempty (Blend t S₀ S₁ Sm) ∧
      S₀.UB R₀ (Asymptotic.const u ε) ∧ S₁.UB R₁ (Asymptotic.const u ε) ∧
      Rm.UB Sm (Asymptotic.const u ε)

variable [Costs] {x : ∀ i, D i → X i}

theorem Blend.interp (h : Blend t R₀ R₁ Rm) :
    Interp t R₀ R₁ Rm := by
  intro ε hε
  have k : 0 ≤ Asymptotic.const u ε := Asymptotic.const_nonneg.mpr hε.le
  exact ⟨_,_,_,⟨h⟩,(ub_refl _).weaken k,(ub_refl _).weaken k,(ub_refl _).weaken k⟩

theorem blend_refl (t : ℝ) (R : Read L A) :
    Nonempty (Blend t R R R) := by
  cases R
  exact ⟨⟨_, _, _, _, _, models_ticket _, models_ticket _, models_ticket _,
    .of_forall fun _ => .refl _, (mix_eq ..).symm⟩⟩

theorem Blend.sup (h : Blend t R₀ R₁ Rm) (k : Blend t S₀ S₁ Sm) :
    Nonempty (Blend t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm)) := by
  refine ⟨⟨_, _, _, _, _, h.h₀.sup k.h₀, h.h₁.sup k.h₁, h.hm.sup k.hm, ?_, ?_⟩⟩
  · filter_upwards [h.slide, k.slide] with i hi ki
    exact (hi.comap _).add (ki.comap _)
  · rw [Rig.join_fee, Rig.join_fee, Rig.join_fee, smul_add, smul_add, h.fee, k.fee]
    exact add_add_add_comm ..

theorem interp_refl (t : ℝ) (R : Read L A) : Interp t R R R :=
  (blend_refl t R).some.interp

theorem Interp.sup (h : Interp t R₀ R₁ Rm) (k : Interp t S₀ S₁ Sm) :
    Interp t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm) := by
  intro ε hε
  obtain ⟨_,_,_,⟨bh⟩,h₀,h₁,hm⟩ := h _ (half_pos hε)
  obtain ⟨_,_,_,⟨bk⟩,k₀,k₁,km⟩ := k _ (half_pos hε)
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, bh.sup bk, h₀.sup k₀, h₁.sup k₁, hm.sup km⟩

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBridge
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

section

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace World

variable {x : W.Val X}

theorem sees_read
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    {P : Probe L I Y} :
    W.Sees (P.read f : Read L A) x ↔
      W.Assigns A x ∧ W.Has P (fun i w => f i (x i w)) := by
  rw [Probe.read, sees_mk, has_iff]
  exact and_congr_right fun hx => (and_iff_right (hx.typed hf)).symm

end World

end

variable [Costs]

namespace Probe
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem cost_read_id (P : Probe L I Y) :
    (P.read (fun _ => id) : Read L (fun i => Env.atom I (Y i))).cost =
      P.defect (tap 0) := by
  rw [Read.cost, read, Ctx.eval_mk (Ctx.assigns_base ..)]
  have h := defect_mk_tap I P.rep 0
  rw [mk_rep] at h
  exact h.symm

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))

include hf

/-- Defect bound. -/
theorem read_ub (P Q : Probe L I Y) :
    (P.read f : Read L A).UB (Q.read f) (P.defect Q) := by
  intro D _ _ Γ x hx
  rw [read, read, Ctx.eval_mk hx, Ctx.eval_mk hx]
  apply Ctx.charge_le_add hx
  intro D' _ _ Δ y hy hq
  have k := Ctx.inc_le_defect (P := P.rep) (Q := Q.rep) (hy.typed hf) hq
  rw [mk_rep, mk_rep] at k
  exact k

theorem read_sup (P Q : Probe L I Y) :
    ((P ⊔ Q).read f : Read L A) = P.read f ⊔ Q.read f :=
  Read.ext fun _ _ hx => by simp [sees_read hf, hx]

theorem read_tapSeq (s : ι → Plane) :
    ((tapSeq s : Probe L I Y).read f : Read L A) = Read.tapSeq s f :=
  Read.ext fun _ _ hx => by simp [sees_read hf, sees_tapSeq, has_tapSeq, hx.typed hf]

theorem read_tap (a : Plane) :
    ((tap a : Probe L I Y).read f : Read L A) = Read.tap a f :=
  read_tapSeq hf _

theorem read_ub_bot (P : Probe L I Y) :
    (P.read f : Read L A).UB ⊥ (P.defect (tap 0)) := by
  simpa [read_tap hf] using read_ub hf P (tap 0)

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Definitions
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

/-- A collection of probe readings on functions defined on the assignment
space of letters `X` typed according to `A`. Always with the convention that
the entire letter is tapped at site 0.

Readings are quotiented by equivalence so form an upper semilattice:
join for union of lists, bottom for asking nothing. -/
def Read (L : Series u) {X : ι → Type} (A : ∀ i, Env (X i))
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] : Type 1 :=
  Internal.Read L A

/-- Saturated world. Models supply with literal witnesses for positive
primitive conditions like meet. -/
def World (L : Series u) : Type 1 :=
  Internal.World L

def Samples (L : Series u) : Type 1 :=
  Internal.Samples L

variable {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane}

namespace World

/-- World assignment space. Same across worlds in L for convenience. -/
abbrev Ω (_W : World L) := Samples L

/-- World values in X: ordinary dependent functions of two arguments, no
quotient. Thus one can use pointwise operations directly. The typing and
supply predicates below include an implicit condition of admissibility. -/
abbrev Val (W : World L) (X : ι → Type) := ∀ i, W.Ω → X i

/-- x is of type I. -/
def Typed (W : World L) (I : Sector) (x : W.Val X) : Prop :=
  Internal.World.Typed W I x

/-- x is tapped at the specified site sequence. -/
def AtSeq (W : World L) (s : ι → Plane) (x : W.Val X) : Prop :=
  Internal.World.AtSeq W s x

/-- x is tapped at site a. -/
@[expose] def At (W : World L) (a : Plane) (x : W.Val X) : Prop :=
  W.AtSeq (fun _ => a) x

/-- x is admissible for the specified letter environment and tapped at zero. -/
def Assigns (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  Internal.World.Assigns W A x

/-- The world supplies probe P on x. Includes `W.Typed I x`. -/
def Has [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (W : World L) (P : Probe L I X) (x : W.Val X) : Prop :=
  Internal.World.Has W P x

/-- The world supplies reading R on letter x. Includes `W.Assigns A x`. -/
def Sees [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (W : World L) (R : Read L A) (x : W.Val X) : Prop :=
  Internal.World.Sees W R x

/-- Shift the world in site space. -/
def shiftSeq (W : World L) (s : ι → Plane) : World L :=
  Internal.World.shiftSeq W s

@[expose] def shift (W : World L) (a : Plane) : World L :=
  W.shiftSeq (fun _ => a)

end World

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

@[no_expose] instance instLattice : Lattice (Probe L I X) :=
  Internal.Probe.instLattice

def len (P : Probe L I X) : Asymptotic u :=
  Internal.Probe.len P

@[expose] def defect (P Q : Probe L I X) : Asymptotic u :=
  (P ⊔ Q).len - Q.len

def tapSeq (s : ι → Plane) : Probe L I X :=
  Internal.Probe.tapSeq s

@[expose] def tap (a : Plane) : Probe L I X :=
  tapSeq (fun _ => a)

@[expose] def cap (P : Probe L I X) (a : Plane) : Asymptotic u :=
  P.len - (tap a : Probe L I X).len

def shiftSeq (P : Probe L I X) (s : ι → Plane) : Probe L I X :=
  Internal.Probe.shiftSeq P s

@[expose] def shift (P : Probe L I X) (a : Plane) : Probe L I X :=
  P.shiftSeq (fun _ => a)

/-- Pull at floor a (includes tap on input). No condition on P. -/
def pull (P : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) : Probe L I X :=
  Internal.Probe.pull P a f

/-- On y, asks ∃x supplying P(x) and Q(y-fx). -/
def transfer (Q : Probe L I Y) (f : ∀ i, X i →+ Y i)
    (P : Probe L I X) : Probe L I Y :=
  Internal.Probe.transfer Q f P

/-- Tuple probe. -/
def pi {κ : Type} [Finite κ] {Y : κ → ι → Type}
    [∀ j i, Finite (Y j i)] [∀ j i, AddCommGroup (Y j i)]
    (Q : ∀ j, Probe L I (Y j)) : Probe L I (fun i => ∀ j, Y j i) :=
  Internal.Probe.pi Q

/-- Restrict to subsector (meaningful when J ≤ I). -/
def res (P : Probe L I X) (J : Sector) : Probe L J X :=
  Internal.Probe.res P J

/-- Extend by a tap outside J (meaningful when J ≤ I). -/
def focus (P : Probe L J X) (I : Sector) (a : Plane) : Probe L I X :=
  Internal.Probe.focus P I a

/-- When J ≤ I: b on J, a outside. -/
@[expose] def mask (J : Sector) (a b : Plane) : Probe L I X :=
  (tap b : Probe L J X).focus I a

/-- Symmetric bound on defects. -/
@[expose] def Close (P Q : Probe L I X) (d : Asymptotic u) : Prop :=
  P.defect Q ≤ d ∧ Q.defect P ≤ d

end Probe

/-- Ask for P on f. Constructor does not require proof of typing,
but the specification `World.sees_read` does. -/
def Probe.read [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    (P : Probe L I Y) (f : ∀ i, X i → Y i) : Read L A :=
  Internal.Probe.read P f

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]

@[no_expose] instance instSemilatticeSup : SemilatticeSup (Read L A) :=
  Internal.Read.instSemilatticeSup
@[no_expose] instance instOrderBot : OrderBot (Read L A) :=
  (inferInstance : OrderBot (Internal.Read L A))

def cost (R : Read L A) : Asymptotic u :=
  Internal.Read.cost R

def tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) : Read L A :=
  Internal.Read.tapSeq s f

/-- Ask for a tap of f at site a. -/
@[expose] def tap (a : Plane) (f : ∀ i, X i → Y i) : Read L A :=
  tapSeq (fun _ => a) f

/-- Substitute f for the letter. Specification assumes (eventually) Local f. -/
def comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (R : Read L A) (f : ∀ i, Y i → X i) : Read L B :=
  Internal.Read.comap R f

/-- R costs at most d extra compared to S, in any list. -/
@[expose] def Bound (R S : Read L A) (d : Asymptotic u) : Prop :=
  ∀ T, (R ⊔ T).cost ≤ (S ⊔ T).cost + d

/-- Universal bound (strengthens Bound, stable under substitution). -/
def UB (R S : Read L A) (d : Asymptotic u) : Prop :=
  Internal.Read.UB R S d

/-- Interpolation relation on readings.
Orientation: cost m ≤ (1-t) cost 0 + t cost 1. -/
def Interp (t : ℝ) (R₀ R₁ Rm : Read L A) : Prop :=
  Internal.Read.Interp t R₀ R₁ Rm

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_TensorAction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor interface for the reading calculus

We allow *approximate* shears in raw probes, and assume the body can
always be made locally from taps.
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

/-- Probe from raw body (assuming Valid). -/
def Probe.ofBody (L : Series u) (I : Sector) {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (b : ∀ i, Body (L.lab i) (X i)) : Probe L I X :=
  Internal.Probe.ofBody L I b

/-- realizes the price increments of this reading, by adding this body
(no seed/subtraction). Uniformly, i.e. also in larger contexts. -/
def Read.Realizes [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (R : Read L A) (b : ∀ i, Body (L.lab i) (X i)) : Prop :=
  Internal.Read.Realizes R b

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Shape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile

namespace Shape

variable {R A : Type} [CommRing R] [CommRing A] (S : Shape)

abbrev mul : Bilin id id id where
  f := AddMonoidHom.mul
  map_f φ := map_mul φ
  scale_l c x y := mul_assoc c x y
  scale_r c x y := mul_left_comm x c y

end Shape
end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Query
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel

open Cone ProbeCalculus Profile

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

/-- Inner laboratory series. -/
abbrev series : Series (U B) := ⟨fun _ => L.lab⟩

/-- The device also includes the tap at floor `a`. -/
@[expose] def queryBody (S : Shape) (a c : Plane) (s : ℝ) (i : ι B) :
    Body L.lab (S.X (L.R i)) :=
  Body.tap L.lab a id + (L.queryLeg S s i).atSite c

/-- Query from `a` to `c`. Use with `0 ≤ s`. -/
def query (I : Sector) (S : Shape) (a c : Plane) (s : ℝ) :
    Probe L.series I (fun i => S.X (L.R i)) :=
  Probe.ofBody L.series I (L.queryBody S a c s)

/-- Scalar query. -/
abbrev ask (I : Sector) (a c : Plane) (s : ℝ) : Probe L.series I L.R :=
  L.query I .id a c s

/-- Scalar capacity along a vertical line (for positive score). -/
@[expose] def pot (I : Sector) (h s : ℝ) : ℝ :=
  Asymptotic.st ((L.ask I 0 (up h) s).cap 0)

end OAI.NumberTheory.Beal.LocalModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_SeedBasic
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

variable (p : Nat.Primes) (n : ℕ)

section Labels
variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
variable {p n}

@[simp] theorem teich_zero : teich A (0 : Fin (q p n)) = 0 := ite_eq_left rfl

end Labels

end Seed

/-- Common seed alphabet for zoom index b. -/
def Seed (b : ℝ) := ∀ p : Seed.Index b, Fin (Seed.q p.val (Seed.cutoff b))

namespace Seed
variable {b : ℝ}

instance instFinite : Finite (Seed b) := by unfold Seed; infer_instance
instance instNonempty : Nonempty (Seed b) := by unfold Seed; infer_instance

section Value

variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]

attribute [local instance] OAI.NumberTheory.Beal.Seed.instFintypeIndex
/-- Seed value, a root of unity. -/
def value (x : Seed b) : A := ∏ p, slot A (x p)

end Value

end Seed
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeMasks
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup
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

namespace World
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe

theorem Has.mask_map
    (hx : W.Has (Probe.mask J a b : Probe L I X) x)
    (h : J ≤ I) (f : ∀ i, X i →+ Y i) :
    W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w)) := by
  -- Check on pieces that asking for the image adds nothing.
  have e : (mask J a b : Probe L I X).ask (mask J a b : Probe L I Y) f = mask J a b := by
    apply eq_of_res h
    · rw [res_ask _ _ _ h, res_mask _ _ h, res_mask _ _ h]
      exact pull_tap ..
    · intro K k ha
      rw [res_ask _ _ _ k, res_mask_apart _ _ h k ha, res_mask_apart _ _ h k ha]
      exact pull_tap ..
  exact ((has_ask le_rfl).mp (e.symm ▸ hx)).2

theorem has_mask_of_injective (h : J ≤ I) (f : ∀ i, X i →+ Y i)
    (hf : ∀ᶠ i in u, Function.Injective (f i))
    (hx : W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w))) :
    W.Has (Probe.mask J a b : Probe L I X) x := by
  have ht : W.Typed I x := hx.typed.of_factors (hf.mono fun _ hi _ _ e => hi e)
  obtain ⟨P,hp⟩ : ∃ P : Probe L I X, W.Has P x := by
    obtain ⟨_,ha⟩ := ht.1.exists_at
    exact ⟨_,has_tapSeq.mpr ⟨ht,ha⟩⟩
  -- Now test by asking for P and also for the masked image.
  have key {K} (Q : Probe L K X) (c : Plane) :
      tap c ≤ Q.ask (tap c : Probe L K Y) f := by
    intro W z hz
    obtain ⟨hq,hc⟩ := (has_ask le_rfl).mp hz
    exact has_tap.mpr ⟨hq.typed, (has_tap.mp hc).2.of_factors (hf.mono fun _ hi _ _ e => hi e)⟩
  have le : mask J a b ≤ P.ask (mask J a b : Probe L I Y) f := by
    apply le_of_res h
    · rw [res_ask _ _ _ h, res_mask _ _ h, res_mask _ _ h]
      exact key _ _
    · intro K k ha
      rw [res_ask _ _ _ k, res_mask_apart _ _ h k ha, res_mask_apart _ _ h k ha]
      exact key _ _
  exact le _ _ ((has_ask le_rfl).mpr ⟨hp,hx⟩)

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadProduct
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup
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

theorem Ctx.Assigns.prod [Costs] {x : ∀ i, D i → X i} {y : ∀ i, H i → Y i}
    (hx : Γ.Assigns A x) (hy : Δ.Assigns B y) :
    (Γ.prod Δ).Assigns (fun i => (A i).prod (B i)) (grid x y) := by
  refine ⟨?_, (hx.2.ext (Γ.prod_ext_left Δ)).pair (hy.2.ext (Γ.prod_ext_right Δ))⟩
  filter_upwards [hx.1, hy.1] with i hx hy
  exact fun _ _ _ h => ⟨hx h.1, hy h.2⟩

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {y : ∀ i, H i → Y i}

namespace Read

abbrev left (B : ∀ i, Env (Y i)) (R : Read L A) :
    Read L (fun i => (A i).prod (B i)) :=
  R.comap fun _ => Prod.fst

abbrev right (A : ∀ i, Env (X i)) (S : Read L B) :
    Read L (fun i => (A i).prod (B i)) :=
  S.comap fun _ => Prod.snd

end Read

theorem Ctx.base_prod (L : Series u) (A : ∀ i, Env (X i)) (B : ∀ i, Env (Y i)) :
    base L (fun i => (A i).prod (B i)) = (base L A).prod (base L B) := by
  refine Ctx.ext rfl ?_
  funext i
  simp only [prod_b, base_b, Body.comap_tap, Function.id_comp, ← Body.tap_pair]
  rfl

variable [Costs]

namespace Ctx
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read

theorem eval_left (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (S : Read L A) :
    (Γ.prod Δ).eval (S.left B) (grid x y) = Γ.eval S x := by
  rw [left, eval_comap (hx.prod hy)]
  exact inc_prod_left _ _ _ (fun i z => S.rep.f i (x i z))

/-- Telescope with a reading only on the right: can evaluate it in
isolation on the right, then the main reading on the product context
with this ticket requested on the right. -/
theorem eval_sup_right (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (T : Read L B) (R : Read L (fun i => (A i).prod (B i))) :
    (Γ.prod Δ).eval (T.right A ⊔ R) (grid x y) =
      Δ.eval T y + (Γ.prod (Δ.request T.rep y)).eval R (grid x (fun i z => y i z.1)) := by
  have t : T.right A = Read.mk _ (T.rep.comap (fun _ => Prod.snd)) := by
    rw [← comap_mk (Eventually.of_forall fun _ => Env.local_snd), mk_rep]
  rw [t, eval_mk_sup (hx.prod hy)]
  let r i z := T.rep.f i (y i z)
  exact congrArg₂ _ (inc_prod_right _ _ _ r)
    ((Γ.prod_att_right Δ _ r).eval R (grid x (fun i z => y i z.1)))

end Ctx

namespace Read
open Ctx

omit [Costs] in
theorem cost_on_prod (R : Read L (fun i => (A i).prod (B i))) :
    R.cost = ((base L A).prod (base L B)).eval R (grid (fun _ => id) (fun _ => id)) := by
  rw [cost, base_prod]; rfl

theorem cost_left (B : ∀ i, Env (Y i)) (R : Read L A) : (R.left B).cost = R.cost := by
  rw [cost_on_prod, eval_left (assigns_base ..) (assigns_base ..)]; rfl

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadFresh
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

namespace Ctx

/-- Advice that has already been supplied does not change evaluation
even when combined with another demand. -/
theorem eval_sup_comap (hx : Γ.Assigns A x)
    (R : Read L A) {T : Read L B} {f : ∀ i, X i → Y i}
    (h : Γ.Fills T.rep (fun i z => f i (x i z))) :
    Γ.eval (R ⊔ T.comap f) x = Γ.eval R x := by
  rw [eval_sup hx, eval_comap (hx.ext (Γ.request_ext R.rep x))]
  exact add_eq_left.mpr (h.ext (Γ.request_ext R.rep x)).inc

variable {R : Read L (fun i => (A i).prod (B i))} {S : Read L A} {T : Read L B}

theorem eval_unlock (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (U : Read L B) (hs : S.left B ≤ R ⊔ U.right A) :
    Γ.eval S x ≤ (Γ.prod Δ).eval R (grid x y) := by
  -- Go high enough on the right that the advice is supplied.
  obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop 0).and
    (Δ.supplies_shift_up U.rep.P (fun i z => U.rep.f i (y i z)))).exists
  let Δ' := Δ.shift (fun i => up (t i))
  have hy' : Δ'.Assigns B y :=
    ⟨hy.1, at_shift.mpr (hy.2.cool (Eventually.of_forall fun i _ => by simpa using ht i))⟩
  calc
    Γ.eval S x = (Γ.prod Δ').eval (S.left B) (grid x y) :=
      (eval_left hx hy' _).symm
    _ ≤ (Γ.prod Δ').eval (R ⊔ U.right A) (grid x y) :=
      eval_mono (hx.prod hy') hs
    _ = (Γ.prod Δ').eval R (grid x y) :=
      eval_sup_comap (hx.prod hy') _ (h.ext (Γ.prod_ext_right Δ'))
    _ ≤ _ := inc_prod_shift_le _ _ _ _ ht

theorem eval_decouple (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (ht : T.right A ≤ R) (U : Read L B) (hs : S.left B ≤ R ⊔ U.right A) :
    Γ.eval S x + Δ.eval T y ≤ (Γ.prod Δ).eval R (grid x y) := by
  -- Request T on the right before evaluating R, and unlock.
  rw [← sup_eq_right.mpr ht, eval_sup_right hx hy, add_comm]
  exact add_le_add le_rfl (eval_unlock hx (hy.ext (Δ.request_ext T.rep y)) U hs)

theorem eval_decouple' (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (hs : S.left B ≤ R) (U : Read L A) (ht : T.right A ≤ R ⊔ U.left B) :
    Γ.eval S x + Δ.eval T y ≤ (Γ.prod Δ).eval R (grid x y) := by
  let f i := Prod.swap (α := Y i) (β := X i)
  have hf : ∀ᶠ i in u, ((B i).prod (A i)).Local ((A i).prod (B i)) (f i) :=
    Eventually.of_forall fun _ _ _ _ h => ⟨h.2,h.1⟩
  rw [add_comm]
  have he : (Δ.prod Γ).eval (R.comap f : Read L (fun i => (B i).prod (A i))) (grid y x) =
      (Γ.prod Δ).eval R (grid x y) := by
    rw [eval_comap (hy.prod hx)]
    exact (Γ.iso_swap Δ).eval R (grid x y)
  rw [← he]
  refine eval_decouple hy hx ?_ U ?_
  · have h := Read.comap_mono hf hs
    rw [Read.left, Read.comap_comap (Eventually.of_forall fun _ => Env.local_fst) hf] at h
    exact h
  · have h := Read.comap_mono hf ht
    rw [Read.comap_sup hf, Read.left, Read.right,
      Read.comap_comap (Eventually.of_forall fun _ => Env.local_fst) hf,
      Read.comap_comap (Eventually.of_forall fun _ => Env.local_snd) hf] at h
    exact h

end Ctx

namespace Read
open Ctx

theorem cost_decouple' {S : Read L A} {T : Read L B}
    {R : Read L (fun i => (A i).prod (B i))}
    (hs : S.left B ≤ R) (D : Read L A) (ht : T.right A ≤ R ⊔ D.left B) :
    S.cost + T.cost ≤ R.cost := by
  rw [cost_on_prod R]
  exact eval_decouple' (assigns_base ..) (assigns_base ..) hs D ht

theorem ub_fresh {D : Read L A} {T : Read L B}
    {E : Read L (fun i => (A i).prod (B i))}
    (he : E.UB ⊥ e) (ht : T.right A ≤ E ⊔ D.left B)
    (h : (R.left B).UB (S.left B ⊔ E) d) :
    R.UB S (d + (e - T.cost)) := by
  have h' : (R.left B ⊔ E).UB (S.left B) (d+e) := by
    have h1 := h.sup_right E
    have h2 := he.sup_left (S.left B)
    rw [sup_assoc, sup_idem] at h1
    rw [sup_bot_eq] at h2
    exact h1.trans h2
  intro X _ _ Γ x hx
  rw [← add_sub_assoc, ← add_sub_assoc, le_sub_iff_add_le]
  have hy := assigns_base L B
  have k := h' (hx.prod hy)
  rw [eval_left hx hy] at k
  exact le_trans (eval_decouple' hx hy le_sup_left D
    (ht.trans (sup_le_sup le_sup_right le_rfl))) k

theorem bound_fresh {D : Read L A} {T : Read L B}
    {E : Read L (fun i => (A i).prod (B i))}
    (he : E.Bound ⊥ e) (ht : T.right A ≤ E ⊔ D.left B)
    (h : (R.left B).Bound (S.left B ⊔ E) d) :
    R.Bound S (d + (e - T.cost)) := by
  have h' : (R.left B ⊔ E).Bound (S.left B) (d+e) := by
    have h1 := h.sup_right E
    have h2 := he.sup_left (S.left B)
    rw [sup_assoc, sup_idem] at h1
    rw [sup_bot_eq] at h2
    exact h1.trans h2
  intro U
  rw [← add_sub_assoc, ← add_sub_assoc, le_sub_iff_add_le]
  have k := h' (U.left B)
  have left_sup (R U : Read L A) : (R ⊔ U).left B = R.left B ⊔ U.left B :=
    comap_sup (Eventually.of_forall fun _ => Env.local_fst) _ _
  rw [sup_right_comm, ← left_sup, ← left_sup, cost_left] at k
  exact le_trans (cost_decouple' le_sup_left D
    (ht.trans (sup_le_sup le_sup_right le_rfl))) k

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadTapBounds
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

section

variable {X Y : Type}

theorem move_tap_le [Costs] {K : PriceModel} [Finite X] [Nonempty X]
    {d : Body K X} (hd : d.Sep) {A : Env X} {f : X → Y} (hf : A.Typed I f)
    (a b : Plane) (c : Y → ℝ)
    (hc : ∀ s : Finset Y, (s : Set Y) ⊆ Set.range f → ∑ y ∈ s, Real.exp (-c y) ≤ 1) :
    (d + Body.tap K a f).cost A ≤ (d + Body.tap K b f).cost A +
      I.width (fun r => max (temp r a - temp r b) 0) * ((∑' x, c (f x)) / Nat.card X) := by
  classical
  have h := Costs.cost_taps_le (hd.add_right (Body.tap K b f))
    hf (Finset.singleton_nonempty b) (by simp [add_assoc]) {a} c hc
  rw [Body.taps_singleton, Finset.union_comm, Finset.singleton_union,
      Sector.w_singleton, Sector.w_pair_sub, Sector.w_pair] at h
  simp only [temp_sub,temp_zero] at h
  exact (Costs.cost_mono A (hd.add_right _) ((hd.add_right _).add_right _)
    (add_le_add (Body.le_add ..) le_rfl)).trans h

end

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
variable [Costs]

namespace Read

theorem eval_move_tap_le (hx : Γ.Assigns A x) (a b : ι → Plane)
    {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    Γ.eval (tapSeq a f : Read L A) x ≤ Γ.eval (tapSeq b f : Read L A) x +
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) *
          ((∑' z, c i (f i (x i z))) / Nat.card (D i))) := by
  rw [realizes_tapSeq a f hx, realizes_tapSeq b f hx, sub_add_eq_add_sub]
  refine sub_le_sub ?_ le_rfl
  rw [Ctx.price, Ctx.price, ← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [Γ.sep, hx.typed hf, hc] with i hg hi hc
  simp only [Ctx.more_b, Ctx.more_A, Body.comap_tap, Function.comp_def]
  refine move_tap_le hg hi _ _ _ (fun s hs => hc s ?_)
  exact hs.trans (Set.range_comp_subset_range _ _)

theorem tapSeq_ub (a b : ι → Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (tapSeq a f : Read L A).UB (tapSeq b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) *
          Real.log (Set.range (f i)).ncard)) := by
  intro D _ _ Γ x hx
  simpa only [mean_const] using eval_move_tap_le hx a b hf
    (fun i _ => Real.log (Set.range (f i)).ncard) (.of_forall fun i => kraft_range (f i))

theorem tap_ub (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (tap a f : Read L A).UB (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          Real.log (Set.range (f i)).ncard)) :=
  tapSeq_ub _ _ hf

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadingLaws
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run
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

theorem Typed.mono (hx : W.Typed I x) (h : I ≤ J) : W.Typed J x :=
  Internal.World.Typed.mono hx h

theorem Typed.congr (hx : W.Typed I x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Typed I x' :=
  Internal.World.Typed.congr hx h

theorem Typed.map (hx : W.Typed I x) (f : ∀ i, X i → Y i) :
    W.Typed I (fun i w => f i (x i w)) :=
  Internal.World.Typed.map hx f

theorem Typed.map₂ (hx : W.Typed I x) (hy : W.Typed I y)
    (f : ∀ i, X i → Y i → Z i) :
    W.Typed I (fun i w => f i (x i w) (y i w)) :=
  Internal.World.Typed.map₂ hx hy f

theorem AtSeq.map (hx : W.AtSeq s x) (f : ∀ i, X i → Y i) :
    W.AtSeq s (fun i w => f i (x i w)) :=
  Internal.World.AtSeq.map hx f

theorem at_const (W : World L) (a : Plane) (f : ∀ i, X i) :
    W.At a (fun i _ => f i) :=
  Internal.World.at_const W a f

theorem At.of_factors (hx : W.At a x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.At a y :=
  Internal.World.At.of_factors hx h

theorem At.congr (hx : W.At a x) (h : ∀ᶠ i in u, x i = x' i) :
    W.At a x' :=
  Internal.World.At.congr hx h

theorem At.map (hx : W.At a x) (f : ∀ i, X i → Y i) :
    W.At a (fun i w => f i (x i w)) :=
  Internal.World.At.map hx f

theorem At.pair (hx : W.At a x) (hy : W.At a y) :
    W.At a (fun i w => (x i w, y i w)) :=
  Internal.World.At.pair hx hy

theorem At.map₂ (hx : W.At a x) (hy : W.At a y)
    (f : ∀ i, X i → Y i → Z i) :
    W.At a (fun i w => f i (x i w) (y i w)) :=
  Internal.World.At.map₂ hx hy f

theorem at_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.At a x ↔ ∀ j, W.At a (fun i w => x i w j) :=
  Internal.World.at_pi

theorem Typed.add [∀ i, Add (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x + x') :=
  hx.map₂ hx' fun _ a b => a + b

@[simp] theorem at_zero [∀ i, Zero (X i)] : W.At a (0 : W.Val X) :=
  W.at_const _ (fun _ => 0)

theorem At.add [∀ i, Add (X i)] (hx : W.At a x) (hx' : W.At a x') :
    W.At a (x + x') :=
  hx.map₂ hx' fun _ a b => a + b

theorem Assigns.zero (hx : W.Assigns A x) : W.At 0 x :=
  Internal.World.Assigns.zero hx

theorem Assigns.typed (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    W.Typed I (fun i w => f i (x i w)) :=
  Internal.World.Assigns.typed hx hf

theorem assigns_atom :
    W.Assigns (fun i => Env.atom I (X i)) x ↔ W.Typed I x ∧ W.At 0 x :=
  Internal.World.assigns_atom

theorem assigns_prod {z : W.Val (fun i => X i × Y i)} :
    W.Assigns (fun i => (A i).prod (B i)) z ↔
      W.Assigns A (fun i w => (z i w).1) ∧ W.Assigns B (fun i w => (z i w).2) :=
  Internal.World.assigns_prod

@[simp] theorem shiftSeq_zero (W : World L) : W.shiftSeq 0 = W :=
  Internal.World.shiftSeq_zero W
@[simp] theorem shift_zero (W : World L) : W.shift 0 = W := W.shiftSeq_zero

@[simp] theorem shiftSeq_typed : (W.shiftSeq s).Typed I x ↔ W.Typed I x :=
  Internal.World.shiftSeq_typed
@[simp] theorem shift_typed : (W.shift a).Typed I x ↔ W.Typed I x :=
  Internal.World.shift_typed

end World

/-! ## Worlds and probe logic -/

section Logic

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : Probe L I X}

theorem Probe.le_iff :
    P ≤ Q ↔ ∀ (W : World L) (x : W.Val X), W.Has Q x → W.Has P x :=
  Internal.Probe.le_iff

namespace World

theorem Has.mono (hx : W.Has Q x) (h : P ≤ Q) : W.Has P x :=
  Probe.le_iff.mp h W x hx

theorem Has.typed (hx : W.Has P x) : W.Typed I x :=
  Internal.World.Has.typed hx

theorem Has.congr (hx : W.Has P x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Has P x' :=
  Internal.World.Has.congr hx h

theorem has_const (W : World L) (P : Probe L I X) (f : ∀ i, X i) :
    W.Has P (fun i _ => f i) :=
  Internal.World.has_const W P f

@[simp] theorem has_zero : W.Has P 0 :=
  W.has_const _ (fun _ => 0)

theorem Has.add (hx : W.Has P x) (hx' : W.Has P x') :
    W.Has P (x + x') :=
  Internal.World.Has.add hx hx'

theorem Has.neg (hx : W.Has P x) : W.Has P (-x) :=
  Internal.World.Has.neg hx

theorem Has.sub (hx : W.Has P x) (hx' : W.Has P x') :
    W.Has P (x - x') := by rw [sub_eq_add_neg]; exact hx.add hx'.neg

theorem has_sum {κ : Type*} {x : κ → W.Val X} {d : Finset κ}
    (h : ∀ j ∈ d, W.Has P (x j)) :
    W.Has P (∑ j ∈ d, x j) :=
  Internal.World.has_sum h

@[simp] theorem has_sup : W.Has (P ⊔ Q) x ↔ W.Has P x ∧ W.Has Q x :=
  Internal.World.has_sup

theorem has_tapSeq :
    W.Has (Probe.tapSeq s : Probe L I X) x ↔ W.Typed I x ∧ W.AtSeq s x :=
  Internal.World.has_tapSeq

theorem has_tap :
    W.Has (Probe.tap a : Probe L I X) x ↔ W.Typed I x ∧ W.At a x :=
  has_tapSeq

theorem has_pull {P : Probe L I Y} {f : ∀ i, X i →+ Y i} :
    W.Has (P.pull a f) x ↔ W.Has (Probe.tap a : Probe L I X) x ∧
      W.Has P (fun i w => f i (x i w)) :=
  Internal.World.has_pull

theorem has_transfer {Q : Probe L I Y} {f : ∀ i, X i →+ Y i} :
    W.Has (Q.transfer f P) y ↔
      ∃ x : W.Val X, W.Has P x ∧ W.Has Q (fun i w => y i w - f i (x i w)) :=
  Internal.World.has_transfer

theorem has_res (h : J ≤ I) :
    W.Has (P.res J) x ↔ W.Typed J x ∧ W.Has P x :=
  Internal.World.has_res h

theorem has_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Probe L I (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Has (Probe.pi P) x ↔ ∀ j, W.Has (P j) (fun i w => x i w j) :=
  Internal.World.has_pi

end World
end Logic

/-! ## Length, lattice, defect -/

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q R : Probe L I X}

theorem len_strictMono : StrictMono (len : Probe L I X → Asymptotic u) :=
  Internal.Probe.len_strictMono

theorem len_mono : Monotone (len : Probe L I X → Asymptotic u) :=
  len_strictMono.monotone

theorem eq_of_len (h : P ≤ Q) (hl : P.len = Q.len) : P = Q :=
  Internal.Probe.eq_of_len h hl

theorem eq_of_len_le (h : P ≤ Q) (hl : Q.len ≤ P.len) : P = Q :=
  Internal.Probe.eq_of_len_le h hl

theorem len_sup_add_len_inf (P Q : Probe L I X) :
    (P ⊔ Q).len + (P ⊓ Q).len = P.len + Q.len :=
  Internal.Probe.len_sup_add_len_inf P Q

@[simp] theorem defect_eq_zero : P.defect Q = 0 ↔ P ≤ Q :=
  Internal.Probe.defect_eq_zero

@[simp] theorem defect_self (P : Probe L I X) : P.defect P = 0 := by simp

theorem defect_of_ge (h : Q ≤ P) : P.defect Q = P.len - Q.len := by
  rw [defect, sup_eq_left.mpr h]

theorem defect_tap_right (h : tap a ≤ P) : P.defect (tap a) = P.cap a :=
  defect_of_ge h

theorem len_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (P : ∀ j, Probe L I (X j)) :
    (pi P).len = ∑ j, (P j).len :=
  Internal.Probe.len_pi P

section

variable {a b : ι → Plane}

@[simp] theorem shiftSeq_zero (P : Probe L I X) : P.shiftSeq 0 = P :=
  Internal.Probe.shiftSeq_zero P

@[simp] theorem defect_shiftSeq (P Q : Probe L I X) (a : ι → Plane) :
    (P.shiftSeq a).defect (Q.shiftSeq a) = P.defect Q :=
  Internal.Probe.defect_shiftSeq P Q a

@[simp] theorem shiftSeq_le_shiftSeq_iff : P.shiftSeq a ≤ Q.shiftSeq a ↔ P ≤ Q :=
  Internal.Probe.shiftSeq_le_shiftSeq_iff

end

section

variable {a b : Plane}

theorem len_tap (a : Plane) :
    (tap a : Probe L I X).len =
      Asymptotic.mk u (fun i => I.dot a * Real.log (Nat.card (X i))) :=
  Internal.Probe.len_tap a

theorem tap_mono (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    (tap a : Probe L I X) ≤ tap b :=
  Internal.Probe.tap_mono h

@[simp] theorem shift_zero (P : Probe L I X) : P.shift 0 = P :=
  Internal.Probe.shift_zero P

@[simp] theorem defect_shift (P Q : Probe L I X) (a : Plane) :
    (P.shift a).defect (Q.shift a) = P.defect Q :=
  Internal.Probe.defect_shift P Q a

@[simp] theorem shift_le_shift_iff : P.shift a ≤ Q.shift a ↔ P ≤ Q :=
  Internal.Probe.shift_le_shift_iff

theorem shift_sup (P Q : Probe L I X) (a : Plane) :
    (P ⊔ Q).shift a = P.shift a ⊔ Q.shift a :=
  Internal.Probe.shift_sup P Q a

theorem shift_mono (P : Probe L I X) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    P.shift a ≤ P.shift b :=
  Internal.Probe.shift_mono P h

end

@[simp] theorem len_tap_zero : (tap 0 : Probe L I X).len = 0 :=
  Internal.Probe.len_tap_zero

@[simp] theorem cap_zero (P : Probe L I X) : P.cap 0 = P.len := by simp [cap]

theorem exists_le_tapSeq (P : Probe L I X) :
    ∃ t : ι → ℝ, P ≤ tapSeq (fun i => up (t i)) :=
  Internal.Probe.exists_le_tapSeq P

/-! ## Pull and transfer -/

section

variable (f : ∀ i, X i →+ Y i) (F G : Probe L I Y)

theorem tap_le_pull (a : Plane) : tap a ≤ F.pull a f :=
  Internal.Probe.tap_le_pull f F a

theorem pull_tap (a : Plane) : (tap a : Probe L I Y).pull a f = tap a :=
  Internal.Probe.pull_tap f a

theorem pull_sup (a : Plane) :
    (F ⊔ G).pull a f = F.pull a f ⊔ G.pull a f :=
  Internal.Probe.pull_sup f F G a

theorem shift_pull (a b : Plane) :
    (F.pull a f).shift b = (F.shift b).pull (a+b) f :=
  Internal.Probe.shift_pull f F a b

theorem pull_raise (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    F.pull b f = F.pull a f ⊔ tap b :=
  Internal.Probe.pull_raise f F h

theorem cap_pull_le (h : tap a ≤ F) : (F.pull a f).cap a ≤ F.cap a :=
  Internal.Probe.cap_pull_le f F h

theorem cap_pull_of_surjective (h : tap a ≤ F)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull a f).cap a = F.cap a :=
  Internal.Probe.cap_pull_of_surjective f F h hf

theorem transfer_le (P : Probe L I X) : F.transfer f P ≤ F :=
  Internal.Probe.transfer_le f F P

theorem len_transfer (h : tap a ≤ P) :
    (F.transfer f P).len = F.len - (F.pull a f).defect P :=
  Internal.Probe.len_transfer f F h

theorem le_transfer_iff (h : tap a ≤ P) :
    G ≤ F.transfer f P ↔ G ≤ F ∧ G.pull a f ≤ P :=
  Internal.Probe.le_transfer_iff f F G h

end

/-! ## Sector restrictions -/

@[simp] theorem res_self (P : Probe L I X) : P.res I = P :=
  Internal.Probe.res_self P

theorem res_sup (P Q : Probe L I X) (h : J ≤ I) :
    (P ⊔ Q).res J = P.res J ⊔ Q.res J :=
  Internal.Probe.res_sup P Q h

theorem res_tapSeq (s : ι → Plane) (h : J ≤ I) :
    (tapSeq s : Probe L I X).res J = tapSeq s :=
  Internal.Probe.res_tapSeq s h

theorem res_tap (a : Plane) (h : J ≤ I) :
    (tap a : Probe L I X).res J = tap a := res_tapSeq _ h

/-! ## Focus -/

@[simp] theorem focus_self (P : Probe L I X) (a : Plane) :
    P.focus I a = P :=
  Internal.Probe.focus_self P a

theorem res_focus (P : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).res J = P :=
  Internal.Probe.res_focus P a h

theorem cap_focus (P : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).cap a = P.cap a :=
  Internal.Probe.cap_focus P a h

theorem focus_mono {P Q : Probe L J X} (h : J ≤ I) (hle : P ≤ Q) :
    P.focus I a ≤ Q.focus I a :=
  Internal.Probe.focus_mono h hle

theorem focus_le_iff {P : Probe L J X} (h : J ≤ I) (hq : tap a ≤ Q) :
    P.focus I a ≤ Q ↔ P ≤ Q.res J :=
  Internal.Probe.focus_le_iff h hq

theorem focus_tap (a : Plane) (h : J ≤ I) :
    (tap a : Probe L J X).focus I a = tap a :=
  Internal.Probe.focus_tap a h

theorem focus_sup (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P ⊔ Q).focus I a = P.focus I a ⊔ Q.focus I a :=
  Internal.Probe.focus_sup P Q a h

theorem pull_focus (Q : Probe L J Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.focus I a).pull a f = (Q.pull a f).focus I a :=
  Internal.Probe.pull_focus Q a f h

/-! ## Masks -/

@[simp] theorem mask_self (a b : Plane) : (mask I a b : Probe L I X) = tap b :=
  focus_self _ _

theorem res_mask (a b : Plane) (h : J ≤ I) :
    (mask J a b : Probe L I X).res J = tap b := res_focus _ _ h

theorem mask_mono (h : J ≤ I) (hbc : ∀ r ∈ J, temp r b ≤ temp r c) :
    (mask J a b : Probe L I X) ≤ mask J a c :=
  Internal.Probe.mask_mono h hbc

end Probe

namespace World

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem Has.mask_map
    (hx : W.Has (Probe.mask J a b : Probe L I X) x)
    (h : J ≤ I) (f : ∀ i, X i →+ Y i) :
    W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w)) :=
  Internal.World.Has.mask_map hx h f

theorem has_mask_of_injective (h : J ≤ I) (f : ∀ i, X i →+ Y i)
    (hf : ∀ᶠ i in u, Function.Injective (f i))
    (hx : W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w))) :
    W.Has (Probe.mask J a b : Probe L I X) x :=
  Internal.World.has_mask_of_injective h f hf hx

end World

/-! ## Reading order and logic -/

section ReadLogic

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S : Read L A}

theorem Read.le_iff :
    R ≤ S ↔ ∀ (W : World L) (x : W.Val X), W.Sees S x → W.Sees R x :=
  Internal.Read.le_iff

theorem Read.ext (h : ∀ (W : World L) (x : W.Val X), W.Assigns A x →
    (W.Sees R x ↔ W.Sees S x)) : R = S :=
  Internal.Read.ext h

namespace World

theorem Sees.assigns (hx : W.Sees R x) : W.Assigns A x :=
  Internal.World.Sees.assigns hx

theorem Sees.mono (hx : W.Sees S x) (h : R ≤ S) : W.Sees R x :=
  Read.le_iff.mp h W x hx

@[simp] theorem sees_bot : W.Sees (⊥ : Read L A) x ↔ W.Assigns A x :=
  Internal.World.sees_bot

@[simp] theorem sees_sup : W.Sees (R ⊔ S) x ↔ W.Sees R x ∧ W.Sees S x :=
  Internal.World.sees_sup

theorem sees_tapSeq {f : ∀ i, X i → Y i} :
    W.Sees (Read.tapSeq s f : Read L A) x ↔
      W.Assigns A x ∧ W.AtSeq s (fun i w => f i (x i w)) :=
  Internal.World.sees_tapSeq

theorem sees_tap {f : ∀ i, X i → Y i} :
    W.Sees (Read.tap a f : Read L A) x ↔
      W.Assigns A x ∧ W.At a (fun i w => f i (x i w)) :=
  sees_tapSeq

theorem sees_read [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    {P : Probe L I Y} :
    W.Sees (P.read f : Read L A) x ↔
      W.Assigns A x ∧ W.Has P (fun i w => f i (x i w)) :=
  Internal.World.sees_read hf

theorem sees_comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Local (B i) (f i))
    {T : Read L B} :
    W.Sees (T.comap f : Read L A) x ↔
      W.Assigns A x ∧ W.Sees T (fun i w => f i (x i w)) :=
  Internal.World.sees_comap hf

end World
end ReadLogic

/-! ## Read bounds -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}

theorem le_iff_ub_zero : R ≤ S ↔ R.UB S 0 :=
  Internal.Read.le_iff_ub_zero

theorem UB.bound (h : R.UB S d) : R.Bound S d :=
  Internal.Read.UB.bound h

theorem Bound.weaken (h : R.Bound S d) (hd : d ≤ e) : R.Bound S e :=
  Internal.Read.Bound.weaken h hd

theorem UB.cost (h : R.UB S d) : R.cost ≤ S.cost + d :=
  Internal.Read.UB.cost h

theorem ub_zero (h : R ≤ S) : R.UB S 0 :=
  Internal.Read.ub_zero h

theorem UB.weaken (h : R.UB S d) (hd : d ≤ e) : R.UB S e :=
  Internal.Read.UB.weaken h hd

theorem ub_of_approx (h : ∀ ε : ℝ, 0 < ε → R.UB S (d + Asymptotic.const u ε)) :
    R.UB S d :=
  Internal.Read.ub_of_approx h

/-! ## Basic costs -/

@[simp] theorem cost_bot : (⊥ : Read L A).cost = 0 :=
  Internal.Read.cost_bot

theorem cost_mono (h : R ≤ S) : R.cost ≤ S.cost :=
  Internal.Read.cost_mono h

@[simp] theorem tap_zero (f : ∀ i, X i → Y i) : (tap 0 f : Read L A) = ⊥ :=
  Internal.Read.tap_zero f

theorem cost_tap_atom (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => Env.atom I (X i))).cost =
      Asymptotic.mk u (fun i => I.width (fun r => max (temp r a) 0) *
        Real.log (Nat.card (X i))) :=
  Internal.Read.cost_tap_atom a

theorem tap_ub (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (tap a f : Read L A).UB (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          Real.log (Set.range (f i)).ncard)) :=
  Internal.Read.tap_ub a b hf

/-! ## Substitution -/

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

section

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_sup (R S : Read L A) :
    ((R ⊔ S).comap f : Read L B) = R.comap f ⊔ S.comap f :=
  Internal.Read.comap_sup hf R S

theorem comap_comap [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    {g : ∀ i, Z i → Y i} (hg : ∀ᶠ i in u, (C i).Local (B i) (g i))
    (R : Read L A) :
    ((R.comap f : Read L B).comap g : Read L C) = R.comap (fun i z => f i (g i z)) :=
  Internal.Read.comap_comap hf hg R

theorem comap_tapSeq (s : ι → Plane) (g : ∀ i, X i → Z i) :
    ((tapSeq s g : Read L A).comap f : Read L B) =
      tapSeq s (fun i y => g i (f i y)) :=
  Internal.Read.comap_tapSeq hf s g

theorem comap_tap (a : Plane) (g : ∀ i, X i → Z i) :
    ((tap a g : Read L A).comap f : Read L B) =
      tap a (fun i y => g i (f i y)) :=
  comap_tapSeq hf _ _

end

/-! ## Products, decoupling and fresh variables -/

abbrev left (B : ∀ i, Env (Y i)) (R : Read L A) :
    Read L (fun i => (A i).prod (B i)) :=
  R.comap fun _ => Prod.fst

abbrev right (A : ∀ i, Env (X i)) (S : Read L B) :
    Read L (fun i => (A i).prod (B i)) :=
  S.comap fun _ => Prod.snd

theorem ub_fresh {D : Read L A} {T : Read L B}
    {E : Read L (fun i => (A i).prod (B i))}
    (he : E.UB ⊥ e) (ht : T.right A ≤ E ⊔ D.left B)
    (h : (R.left B).UB (S.left B ⊔ E) d) :
    R.UB S (d + (e - T.cost)) :=
  Internal.Read.ub_fresh he ht h

theorem bound_fresh {D : Read L A} {T : Read L B}
    {E : Read L (fun i => (A i).prod (B i))}
    (he : E.Bound ⊥ e) (ht : T.right A ≤ E ⊔ D.left B)
    (h : (R.left B).Bound (S.left B ⊔ E) d) :
    R.Bound S (d + (e - T.cost)) :=
  Internal.Read.bound_fresh he ht h

end Read

/-! ## Reading comparison by defect -/

namespace Probe

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem cost_read_id (P : Probe L I Y) :
    (P.read (fun _ => id) : Read L (fun i => Env.atom I (Y i))).cost =
      P.defect (tap 0) :=
  Internal.Probe.cost_read_id P

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))

include hf

theorem read_ub_bot (P : Probe L I Y) :
    (P.read f : Read L A).UB ⊥ (P.defect (tap 0)) :=
  Internal.Probe.read_ub_bot hf P

theorem read_sup (P Q : Probe L I Y) :
    ((P ⊔ Q).read f : Read L A) = P.read f ⊔ Q.read f :=
  Internal.Probe.read_sup hf P Q

end Probe

/-! ## Joint convexity -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

theorem interp_refl (t : ℝ) (R : Read L A) : Interp t R R R :=
  Internal.Read.interp_refl t R

theorem Interp.sup (h : Interp t R₀ R₁ Rm) (k : Interp t S₀ S₁ Sm) :
    Interp t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm) :=
  Internal.Read.Interp.sup h k

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_LogHaar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter Real
open scoped ENNReal

variable {a b : ℝ}

lemma logHaar_ae_pos : ∀ᵐ r ∂logHaar, 0 < r := by
  rw [logHaar, ae_map_iff exp_measurableEmbedding.measurable.aemeasurable measurableSet_Ioi]
  exact Eventually.of_forall exp_pos

lemma logHaar_mul (ha : 0 < a) :
    MeasurePreserving (fun r => a * r) logHaar logHaar := by
  have m := (measurePreserving_add_left volume (log a))
  refine ⟨by fun_prop, ?_⟩
  rw [logHaar, Measure.map_map (by fun_prop) continuous_exp.measurable,
    show (fun r => a * r) ∘ exp = exp ∘ (fun x => log a + x) from by
      ext x; simp only [Function.comp_apply, exp_add, exp_log ha],
    ← Measure.map_map continuous_exp.measurable m.measurable, m.map_eq]

lemma logHaar_integral_mul (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ r, f (a * r) ∂logHaar = ∫ r, f r ∂logHaar :=
  (logHaar_mul ha).integral_comp (mul_me ha) _

lemma logHaar_integrable_mul (ha : 0 < a) (f : ℝ → ℝ) :
    Integrable (fun r => f (a * r)) logHaar ↔ Integrable f logHaar :=
  (logHaar_mul ha).integrable_comp_emb (mul_me ha)

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Cone ProbeCalculus Profile Filter MeasureTheory
open scoped ENNReal Topology

namespace Seed

/-- Upper bound for the shortfall when testing a power query on the common seed. -/
@[expose] def loss (p : Nat.Primes) (h b s : ℝ) : ℝ :=
  if p.val < cutoff b then
    boseCost h (q p (cutoff b) * s) + max h 0 * bitFee (q p (cutoff b))
  else
    boseCost h s

end Seed

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

namespace LocalModel

/-- Radial Bose measure in a sector, at zoom parameter `b`. -/
def μ (L : LocalModel B p) (I : Sector) : ℝ → Measure ℝ :=
  BoseDist.zoom (fun h => L.pot I h 1)

/-- Query laws. -/
structure QueryLaws (L : LocalModel B p) : Prop where
  shift_query {I S a c s} (hs : 0 ≤ s) (d) :
    (L.query I S a c s).shift d = L.query I S (a+d) (c+d) s
  res_query {I J S a c s} (hs : 0 ≤ s) (h : J ≤ I) :
    (L.query I S a c s).res J = L.query J S a c s
  tap_le_query {I S a c s} (hs : 0 ≤ s) :
    Probe.tap a ≤ L.query I S a c s
  query_le_taps {I S a c s} (hs : 0 ≤ s) :
    L.query I S a c s ≤ Probe.tap a ⊔ Probe.tap c
  query_floor {I S a b c s} (hs : 0 ≤ s) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    L.query I S a c s ⊔ Probe.tap b = L.query I S b c s
  query_mono {I S a c c' s s'} (hs' : 0 ≤ s') (hs : s' ≤ s)
      (h : ∀ r ∈ I, temp r c ≤ temp r c') :
    L.query I S a c s ≤ L.query I S a c' s'
  query_interp {I S a c d s s' t} (hs : 0 ≤ s) (hs' : 0 ≤ s')
      (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    L.query I S a ((1-t) • c + t • d) ((1-t)*s + t*s') ≤
      L.query I S a c s ⊔ L.query I S a d s'
  pull_query_scale {I S a c s k u} (hs : 0 ≤ s)
      (hu : u ∈ L.O) (hk : L.av u = Real.exp (-k)) :
    (L.query I S a c s).pull a (fun i => S.scale (L.red i u)) = L.query I S a c (s+k)
  pull_query_unary_le {I S T a c s} {m n : ℕ} (g : Shape.Unary m n S T) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) ≤ L.query I S a c (m*s)
  pull_query_unary {I S T a c s} {m n : ℕ} {g : Shape.Unary m n S T}
      (hg : g.Reflects) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) = L.query I S a c (m*s)
  has_query_coord {W : World L.series} {I S a c s x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔
      ∀ d, W.Has (L.ask I a c (S.w d * s)) (fun i z => S.coord (x i z) d)
  has_query_bilin {W : World L.series} {I S T V a c s t x y} (g : Shape.Bilin S T V)
      (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : W.Has (L.query I S a c s) x)
      (hy : W.Has (L.query I T a c t) y) :
    W.Has (L.query I V a c (s+t)) (fun i z => g.f (x i z) (y i z))
  cap_query {I a c s} (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = ∑ d, (L.ask I a c (S.w d * s)).cap a
  /-- Raw realization using any lifts in the stage subring (floor 0). -/
  realizes_read_ask {I c s u} {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
      {A : ∀ i, Env (X i)} {x : ∀ i, X i → B}
      (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
      (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    ((L.ask I 0 c s).read (fun i z => L.red i (x i z)) : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => u * x i z)).atSite c)
  /-- Likewise at general floor `a`, including an auxiliary tap on the actual lift at `a`. -/
  realizes_tap_sup_read_ask {I a c s u} {X : ι B → Type} [∀ i, Finite (X i)]
      [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)} {x : ∀ i, X i → B}
      (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
      (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    (Read.tap a x ⊔ (L.ask I a c s).read (fun i z => L.red i (x i z)) :
      Read L.series A).Realizes
        (fun i => Body.tap L.lab a (x i) + (Leg.power L.lab (fun z => u * x i z)).atSite c)
  /-- Vandermonde rescue for labels with distinct residues. -/
  ub_tap_read_ask {I a c s} {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
      {A : ∀ i, Env (X i)} {Y : Type} [Finite Y]
      {f : ∀ i, X i → Y} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
      {x : ∀ i, Y → L.R i}
      (hx : ∀ᶠ i in U B, Pairwise (fun y z => L.av (L.lift i (x i y) - L.lift i (x i z)) = 1))
      (hs : 0 ≤ s) :
    (Read.tap c f : Read L.series A).UB
      ((L.ask I a c s).read (fun i z => x i (f i z)))
      (Asymptotic.const (U B) (((Nat.card Y : ℝ) - 1) * s))

/-- Single-lab laws. -/
structure BoseLaws (L : LocalModel B p) : Prop extends QueryLaws L where
  μ_le_logHaar (I b) :
    L.μ I b ≤ logHaar
  μ_Ici_lt_top (I b) {r} (hr : 0 < r) :
    L.μ I b (Set.Ici r) < ∞
  μ_mul (I b) {t} (ht : 0 < t) :
    L.μ I (b*t) = (L.μ I b).map (fun r => t*r)
  μ_split {I J K : Sector} (h : I.Split J K) (b) :
    L.μ I b = L.μ J b + L.μ K b
  μ_partition {I : Sector} {s} (h : I.Partition s) (b) :
    L.μ I b = ∑ J ∈ s, L.μ J b
  integrable_hinge (I b h) {s} (hs : 0 < s) :
    Integrable (fun r => max (h - s / r) 0) (L.μ I b)
  cap_ask (I a h) {s b} (hb : 0 < b) (hs : 0 < s) :
    (L.ask I a (a + up h) (s/b)).cap a =
      Asymptotic.const (U B) (∫ r, max (h - s / r) 0 ∂L.μ I b)
  cap_ask_le (I a h) {s} (hs : 0 < s) :
    (L.ask I a (a + up h) s).cap a ≤ Asymptotic.const (U B) (boseCost h s)
  ask_seed (I h b) {s} {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
      (emb : A →+* B) (hs : 0 < s) :
    (L.ask I 0 (up h) s).cap 0 ≤
      ((L.ask I 0 (up h) s).read (fun i x => L.red i (emb (Seed.value A x))) :
        Read L.series (fun _ => Env.atom I (Seed b))).cost +
          Asymptotic.const (U B) (Seed.loss p h b s)

end LocalModel

/-- Law class: query principles, radial measure and common seed. -/
class Bose : Prop where
  laws {B : Type} [Field B] [CharZero B] {p} (L : LocalModel B p) : L.BoseLaws
  tends_μ {B : Type} [Field B] [CharZero B] {p} {Z : Type} {z : Filter Z} {b}
      (L : Z → LocalModel B p) (I) (hb : Tendsto b z atTop)
      {f : ℝ → ℝ} (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ r, f r ∂(L i).μ I (b i)) z
      (𝓝 (I.mass * ∫ r, f r ∂logHaar))
  tends_seed_loss {Z : Type} {z : Filter Z} (p h) {b s : Z → ℝ} (hb : Tendsto b z atTop)
      {c} (hc : 0 < c) (hs : ∀ᶠ i in z, c ≤ b i * s i) :
    Tendsto (fun i => Seed.loss p h (b i) (s i)) z (𝓝 0)

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Spectral
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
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

namespace Flag
variable (F : Flag)

/-- The local gain integral on a half-open frequency band,
with Haar measure d u / u. -/
def psi (band : Band) : ℝ :=
  ∫ u in band, min F.w (min (2 * F.c / u - F.w) (F.d / u))
    ∂(volume.map exp)

end Flag

def Stable (band : Band) (flag : FinPlace K → Flag) : Prop :=
  ∃ ρ > band.width, ∀ z : Fin 2 → K, z ≠ 0 →
    ρ ≤ ∑ᶠ v, v.place.weight *
        (if (flag v).cross z = 0 then -(flag v).w/2 else (flag v).w/2)

/-- Input data for the spectral inequality. Includes padding: the
rows not targeted by slots may be arbitrary, with two zero rows. -/
structure Input (K : Type) [Field K] [NumberField K] where
  band : Band
  x : Fin 2 → 𝓞 K
  x_ne_zero : x ≠ 0
  flag : FinPlace K → Flag
  fits : ∀ v, (flag v).Fits v (fun i ↦ x i)
  stable : Stable band flag
  finite : {v | ¬ (flag v).Null}.Finite
  m : ℕ
  L : Matrix (Fin m ⊕ Fin 2) (Fin 2) (𝓞 K)
  slot : Gal(K/ℚ) → Fin m ⊕ Fin 2
  slot_eq : ∀ τ i, L (slot τ) i = τ (x i : K)
  Ldummy : ∀ i j, L (.inr i) j = 0

namespace Input

variable (s : Input K)

abbrev Rows := Fin s.m ⊕ Fin 2

def Xi (σ : K →+* ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let T := s.L.map fun x ↦ σ x
  1 + Tᴴ * T

def j : ℝ :=
  𝔼 σ : K →+* ℂ, log ‖(s.Xi σ).det‖ / 2

def S (v : FinPlace K) : ℝ :=
  𝔼 σ : K →+* ℂ, (s.flag v).fee (s.Xi σ)

def δ (v : FinPlace K) : ℝ :=
  delta v (fun i ↦ s.x i)

end Input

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

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

open Spectral OAI.NumberTheory.Transcendence.Arith

variable (s : Input K)

/-- Cipher change of basis; last two rows are y. -/
def cipher : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 1

/-- As cipher, incorporating the flag basis. -/
def cipherFlag (v : FinPlace K) : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 ((s.flag v).mat.map fun z => (z : 𝓞 K))

/-- Depth increments at a uniform flag depth. -/
def pureH (U t : ℝ) : Coord s.m → ℝ :=
  Sum.elim (fun _ => U) (fun _ => t)

/-- Depth increments with flag variation. -/
def flagH (U t : ℝ) (v : FinPlace K) : Coord s.m → ℝ :=
  Sum.elim (fun _ => U) ![t + (s.flag v).w / 2, t - (s.flag v).w / 2]

def Act.pure (U t : ℝ) : Act K s.m :=
  .xOnly (cipher s) (pureH s U t)

def Act.mix (U t : ℝ) (v : FinPlace K) : Act K s.m where
  mat := .fromBlocks (cipherFlag s v) (cipherFlag s v) 0 1
  h := Sum.elim (flagH s U t v) (fun _ => 0)

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Test
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_up _root_.OAI.NumberTheory.Beal.Cone.Sector.width_const _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

namespace OAI.NumberTheory.Beal.WindowPrice
open Cone

variable {K : Type} [Field K] [NumberField K] {X Y : Type} {A : Env X} {E : Env Y}

namespace Test

variable (t t' : Test K A)

section
omit [NumberField K]

variable (p : Win K A → Prop)

@[simp] theorem all_add : (t + t').All p ↔ t.All p ∧ t'.All p := by
  simp [All, or_imp, forall_and]
@[simp] theorem all_sum {ι : Type*} (s : Finset ι) (f : ι → Test K A) :
    (∑ i ∈ s, f i).All p ↔ ∀ i ∈ s, (f i).All p := by
  induction s using Finset.induction_on <;> simp_all

@[simp] theorem all_scale (g : ℝ) : (t.scale g).All p ↔ t.All p := by
  induction t using induct2 <;> simp_all
@[simp] theorem all_discount (κ : ℝ) : (t.discount κ).All p ↔ t.All p := by
  induction t using induct2 <;> simp_all

end

@[simp] theorem fee_scale [Finite X] (g : ℝ) : (t.scale g).fee = t.fee := by
  induction t using induct <;> simp_all

end Test

end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Packet
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField
open scoped Matrix BigOperators

namespace OAI.NumberTheory.Beal
open WindowPrice Cone

section
variable (K : Type) [Field K] (q : ℕ) (A : Type)

/-- Whole array of packets. -/
structure Packet where
  angle : Angle
  stage : Stage K q
  leaf : A → Leaf K q

/-- Slot. Input signal is conjugated by `σ⁻¹` and read across `angle.leaf band`. -/
@[ext] structure Slot (K : Type) [Field K] [CharZero K] where
  σ : K ≃ₐ[ℚ] K
  /-- Target band. -/
  band : Band

end

variable {K : Type} [Field K] {q : ℕ} {A : Type}

namespace Leaf
variable [NumberField K] (R : Leaf K q)

def Shaped (ε : ℝ) : Prop :=
  Real.log (1 + 𝔼 i, 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ (R.sig x i)‖ ^ 2) / 2 ≤
    R.width + OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - Real.log (2 * Real.pi * Real.exp 1) / 2 + ε
end Leaf

namespace Packet
variable (P : Packet K q A)

abbrev Assign := ∀ a, Bool → (P.leaf a).α

/-- Independent variables. -/
def env [Finite A] : Env P.Assign :=
  .pi fun a => .pi fun b => .atom (P.angle.side b) (P.leaf a).α

def sig (a : A) (b : Bool) (i : Fin q) (x : P.Assign) : 𝓞 K :=
  (P.leaf a).sig (x a b) i

/-- Output. -/
def out (a : A) (i : Fin q) (x : P.Assign) : 𝓞 K :=
  P.stage.gate ((P.leaf a).sig (x a false)) ((P.leaf a).sig (x a true)) i

/-- Linear combination of outputs. -/
def row [Fintype A] (u : A → 𝓞 K) (i : Fin q) (x : P.Assign) : 𝓞 K :=
  ∑ a, u a * P.out a i x

section
variable [Finite A]

theorem typed_proj (a : A) (b : Bool) :
    P.env.Typed (P.angle.side b) (fun x => x a b) :=
  fun _ _ h => h a b le_rfl

theorem typed_sig (a : A) (b : Bool) (i : Fin q) :
    P.env.Typed (P.angle.side b) (P.sig a b i) :=
  (P.typed_proj a b).post (fun x => (P.leaf a).sig x i)

theorem typed {Y : Type} (f : P.Assign → Y) :
    P.env.Typed P.angle.all f :=
  fun _ _ h => congrArg f (funext fun a => funext fun b => h a b (P.angle.side_le b))

end

theorem typed_row [Fintype A] (u : A → 𝓞 K) (i : Fin q) :
    P.env.Typed P.angle.all (P.row u i) :=
  P.typed _

section

variable [NumberField K] [Fintype A]

def markerWin (a : A) (s : Slot K) (b : Bool) (i : Fin q) : Win K P.env :=
  Win.marker (P.angle.side b) (fun x => s.σ⁻¹ • P.sig a b i x)
    ((P.typed_sig a b i).post (s.σ⁻¹ • ·))

/-- Mark one slot on both leaves. -/
def marker (a : A) (s : Slot K) (h : ℝ) : Test K P.env :=
  ∑ b : Bool, ∑ i : Fin q, Test.win (P.markerWin a s b i) (P.angle.leaf s.band) h

/-- Mark slots on the packet leaves. -/
def markers (s : A → Multiset (Slot K)) (h : ℝ) : Test K P.env :=
  ∑ a, ((s a).map (fun z => P.marker a z h)).sum

def rowTap (u : A → 𝓞 K) (i : Fin q) (m : ℕ) : Tap K P.env :=
  ⟨P.angle.cut, P.row u i, P.typed_row u i, m⟩

/-- Tap all batch coordinates of the row, exactly or modulo `m`. -/
def tap (u : A → 𝓞 K) (h : ℝ) (m : ℕ := 0) : Test K P.env :=
  ∑ i, Test.tap (P.rowTap u i m) h

/-- Array of taps after taking linear combinations. -/
def taps (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ := 0) : Test K P.env :=
  ∑ a, P.tap (B a) (h a) m
end

end Packet
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_State
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

/-- A calibration snapshot with past data and a current band. The index
`A` carries the other tensor factors (outside the current level). -/
structure State (s : Input K) (q : ℕ) (A : Type) where
  P : Packet K q (A × Letter s.m)
  /-- Priming basis on the A-index. -/
  B : Matrix A A (𝓞 K)
  /-- Basal tap depths. -/
  d : A → ℝ
  /-- Priming marker slots, the same for all letters in the current factor. -/
  old : A → Multiset (Slot K)
  /-- Frequency scale for current level: markers generating jets on κ times
  the spectral band. This will be the thermal coefficient in synthesis. -/
  κ : ℝ
  κ_pos : 0 < κ
  /-- Marker depth. -/
  top : ℝ

variable {s : Input K}

/-- Current slots assign marker τ to the `slot τ` row in the first block
of packets ("X"). -/
def currentSlots (s : Input K) (D : Band) (i : Letter s.m) : Multiset (Slot K) :=
  (Finset.univ.filter (fun τ => i = .inl (.inl (s.slot τ)))).val.map fun τ => ⟨τ, D⟩

namespace State

variable {q : ℕ} {A : Type} (S : State s q A)

/-- Current band (target, actual frequencies). -/
def band : Band := s.band.scale S.κ S.κ_pos

def oldSlots (j : A × Letter s.m) : Multiset (Slot K) :=
  S.old j.1

def newSlots (j : A × Letter s.m) : Multiset (Slot K) :=
  currentSlots s S.band j.2

variable [Fintype A]

/-- Normalize system costs by the output sector mass times batch size
times #A. Costs for different letters are summed, not averaged. -/
def denom : ℝ := S.P.angle.ω * q * Fintype.card A

def oldMarks : Test K S.P.env :=
  S.P.markers S.oldSlots S.top

def newMarks : Test K S.P.env :=
  S.P.markers S.newSlots S.top

def marks : Test K S.P.env :=
  S.oldMarks + S.newMarks

/-- Exact taps after priming basis and current move. -/
def taps (a : Act K s.m) : Test K S.P.env :=
  S.P.taps (S.B ⊗ₖ a.mat) (fun j => S.d j.1 + a.h j.2)

/-- Reserve after priming basis and current move. -/
def reserve (a : Act K s.m) (m : ℕ) (H : ℝ) : Test K S.P.env :=
  S.P.taps (S.B ⊗ₖ a.mat) (fun _ => H) m

/-- Capacity increment from the exact taps to the reserve, in system
normalization (assuming H above all depths). -/
def resCost (a : Act K s.m) (m : ℕ) (H : ℝ) : ℝ :=
  𝔼 x : A, ∑ i, (H - (S.d x + a.h i)) * (Module.finrank ℚ K * log m)

/-- Mean number of old markers per packet per leaf. -/
def h : ℝ := 𝔼 x : A, (Multiset.card (S.old x) : ℝ)

/-- Average X packet width (we impose agreement across X letters). -/
def width : ℝ :=
  𝔼 x : A, (S.P.leaf (x, .inl (.inr 0))).width

/-- Budget for all markers, ignoring leaf band enlargement, normalized. -/
def budget : ℝ :=
  2 * s.band.len * S.top *
    (Fintype.card (Letter s.m) * S.h + Module.finrank ℚ K)

/-- Effective coefficient per depth, after old-slot corrections. -/
def b : ℝ :=
  2 * Module.finrank ℚ K * S.width - 2 * s.band.len * S.h

/-- Scale conditions also useful in calibration itself. -/
structure Regular (g : Rate) (ε : ℝ) : Prop where
  d_bounds (x : A) : S.d x ∈ Set.Icc 0 (g.r 12000)
  top : S.top = g.r 200000
  q_lo : g.n 10000000 ≤ q
  q_hi : q ≤ g.n 100000000
  eta : S.P.angle.η = g.r (-1000000000)
  width_le (i) : (S.P.leaf i).width ≤ g.r 510000
  width_flat (x : A) (i j : Coord s.m) :
    (S.P.leaf (x, .inl i)).width = (S.P.leaf (x, .inl j)).width
  shaped (i) : (S.P.leaf i).Shaped ε
  count (x : A) : Multiset.card (S.old x) ≤ g.n 12000
  len (x : A) (z : Slot K) : z ∈ S.old x → z.band.len = s.band.len
  freq (x : A) (z : Slot K) : z ∈ S.old x →
    z.band.lo / S.κ ∈ Set.Icc (exp (g.r 49000)) (exp (g.r 70000))

end State

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_TestPrice
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup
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

/-- An oracle telling the total price for any test. -/
structure TestPrice (K : Type) [Field K] where
  cost {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) : ℝ

namespace TestPrice
variable {K : Type} [Field K] {b b' : TestPrice K}

variable {f g : TestPrice K → ℝ}

variable {ι : Sort*} {c : ι → TestPrice K}

@[ext] theorem ext (e : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t : Test K A), b.cost t = b'.cost t) : b = b' := by
  cases b; cases b'
  congr
  funext X _ _ A t
  exact e t

end TestPrice
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Calibrated
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral
open NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K}

namespace State

variable {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

/-- System-normalized cost. -/
def cost (C : TestPrice K) (T : Test K S.P.env) : ℝ :=
  C.cost T / S.denom

/-- Pure move on X only, with both sets of markers. -/
def pureTest (U t : ℝ) : Test K S.P.env :=
  S.marks + S.taps (.pure s U t)

/-- Mixed move with both sets of markers. -/
def mixTest (U t : ℝ) (v : FinPlace K) : Test K S.P.env :=
  S.marks + S.taps (.mix s U t v)

/--
Good snapshot for common cipher depth increment U and flag depth increment
t, with accuracy ε. Two comparisons use the pure move as an anchor,
the other two crudely show the markers are contributing close to their
nominal price (used for recession). Finally the basal state is supplied a
sharp reserve.
-/
structure Good (C : TestPrice K) (U t : ℝ) (small : Finset (FinPlace K))
    (g : Rate) (ε : ℝ) (m : ℕ) : Prop extends S.Regular g ε where
  pure :
    S.cost C (S.pureTest U (t - s.band.width)) ≤
      S.cost C (S.pureTest U t) -
        s.band.width * (2 * S.b - Module.finrank ℚ K * (s.j + 2 * s.band.len)) + ε
  mixed (v) : v ∈ small →
    S.cost C (S.mixTest U t v) ≤
      S.cost C (S.pureTest U t) +
        Module.finrank ℚ K * (2 * s.band.len * t + (s.flag v).w * s.S v) + ε
  pureBare :
    S.cost C (S.taps (.pure s U t)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000
  mixedBare (v) : v ∈ small →
    S.cost C (S.taps (.mix s U t v)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000
  sharp :
    S.cost C (S.oldMarks + S.taps .idle) +
        S.resCost .idle m (g.r 500000) ≤
      S.cost C (S.oldMarks + S.taps .idle + S.reserve .idle m (g.r 500000)) + ε

end State

/--
Entropy calibration at input s. This is all we'll need about the
packet construction in the last step of spectral synthesis.
-/
def Calibrated (s : Input K) (C : TestPrice K) : Prop :=
  ∀ (U t : ℝ), s.band.width < t → t < U →
  (∀ v, (s.flag v).w / 2 < t) →
  (∀ v, t + (s.flag v).w / 2 < U) →
  ∀ (small : Finset (FinPlace K)) (M : ℕ), 0 < M →
  ∀ᶠ r : Rate in atTop, ∀ᶠ g : Rate in atTop,
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (m : ℕ),
      0 < m ∧ M ∣ m ∧ S.Good C U t small g (r.r (-500)) m

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_MoveBounds
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

/-- The last two rows transmit a multiple of y plus a linear combination of the ciphers.
The other rows allow completion to a unimodular matrix. -/
structure Trans (s : Input K) where
  N : ℕ
  pos : 0 < N
  A : Matrix (Fin 2) (XCoord s.m) (𝓞 K)
  mat : Matrix (Coord s.m) (Coord s.m) (𝓞 K)
  unit : IsUnit mat
  row : ∀ (i : Fin 2),
    mat (.inr i) = (N : 𝓞 K) • (cipher s) (.inr i)
      + ∑ j : XCoord s.m, A i j • (cipher s) (.inl j)

def Act.neg (s : Input K) (U t : ℝ) (T : Trans s) : Act K s.m :=
  .xOnly T.mat (pureH s (-U) (-t))

open Filter Module

/-- Archimedean costs of the non-idle moves. -/
structure MovesAPI (s : Input K) : Prop where
  pure : ∀ U t, 0 ≤ t → t ≤ U →
    ∀ w, ∃ V : (Act.pure s U t).Vol w, V.pred = (U-t) * finrank ℚ K * s.j
  mix : ∀ U t v ε,
    0 ≤ t - (s.flag v).w/2 → t + (s.flag v).w/2 ≤ U → 0 < ε →
    ∀ᶠ D : ℕ in atTop, ∃ V : (Act.mix s U t v).Vol (-2 * log D),
      V.pred ≤ (U-t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v + ε
  neg : ∀ U t ε,
    0 ≤ t → t ≤ U → 0 < ε →
    ∃ T : Trans s, ∀ w, ∃ V : (Act.neg s U t T).Vol w,
      V.pred ≤ (U-t) * finrank ℚ K * (2 * log T.N - s.j) + ε

variable (s : Input K) (U t : ℝ) (v : FinPlace K) (T : Trans s)

lemma cipher_det : (cipher s).det = 1 := by
  rw [cipher, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

lemma cipherFlag_det : (cipherFlag s v).det = 1 := by
  rw [cipherFlag, det_fromBlocks_zero₂₁, det_one, one_mul]
  change ((Int.castRingHom (𝓞 K)).mapMatrix (s.flag v).mat).det = 1
  rw [← RingHom.map_det, (s.flag v).det, _root_.map_one]

lemma cipher_unit : IsUnit (cipher s) := by rw [isUnit_iff_isUnit_det, cipher_det]; exact isUnit_one

namespace Act

lemma pure_unit : IsUnit (Act.pure s U t).mat := xOnly_unit (cipher_unit s) _

lemma neg_unit : IsUnit (Act.neg s U t T).mat := xOnly_unit T.unit _

lemma mix_unit : IsUnit (Act.mix s U t v).mat := by
  rw [isUnit_iff_isUnit_det, mix]
  dsimp
  rw [det_fromBlocks_zero₂₁, det_one, cipherFlag_det,mul_one]
  exact isUnit_one

lemma mix_h_mem {t U : ℝ} (ht : 0 ≤ t - (s.flag v).w/2) (htu : t + (s.flag v).w/2 ≤ U)
    (i : Letter s.m) :
    (Act.mix s U t v).h i ∈ Set.Icc 0 U := by
  have hh : t - (s.flag v).w/2 ≤ t + (s.flag v).w/2 := by
    linarith only [(s.flag v).w_nonneg]
  have hu := ht.trans (hh.trans htu)
  rcases i with ((i|i)|i)
  · exact ⟨hu, le_rfl⟩
  · fin_cases i
    · exact ⟨ht.trans hh, htu⟩
    · exact ⟨ht, hh.trans htu⟩
  · exact ⟨le_rfl, hu⟩

end Act

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_MoveCosts
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

/-!
## Lift lengths on the X alphabet to the full alphabet

The matrix has blocks `[A cA; 0 I]` where `c=0` in pure and negative moves
and `c=1` in the mixed move. We can process the X rows first even if
depths are negative (in that case `c=0`); the Z rows simply need projection
off the X row space. So given an orthogonalization for A, we build a
certificate (`exists_lift`) by block formulas. There is a toll, negligible
as the Z column log-scale w goes to −∞ and zero if `c=0`.
-/

/-!
## Volumes via graph metric

Cipher rows `C = [I, -L]` and `Y = [0, I]`. The residual `proj` of Y after
eliminating C has Gram matrix inverse to the graph metric Xi. This gives
volume formulas for appending a flag row to C.
-/
section MoveGraph

variable (s : Input K) (σ : K →+* ℂ)

def linear : Matrix (XCoord s.m) (Fin 2) ℂ := s.L.map (emb σ)

def localJ : ℝ := log ‖(s.Xi σ).det‖ / 2

def C : Matrix (XCoord s.m) (Coord s.m) ℂ := fromCols 1 (-(linear s σ))

def Y : Matrix (Fin 2) (Coord s.m) ℂ := fromCols 0 1

def H : Matrix (Fin 2) (XCoord s.m) ℂ := (s.Xi σ)⁻¹ * (linear s σ)ᴴ

/-- Orthogonal residual of Y after eliminating C. -/
def proj : Matrix (Fin 2) (Coord s.m) ℂ := Y s + H s σ * C s σ

end MoveGraph

/-!
## Costs for pure and mixed moves

Use `Orth.initial` on the relevant prefixes of A: cipher rows
(`head_len`) and cipher-plus-flag rows (`seg_len`).
-/
section MoveForward

variable (s : Input K)

variable (v : FinPlace K) (σ : K →+* ℂ)

def basisA : Matrix (Coord s.m) (Coord s.m) ℂ := (cipherFlag s v).map (emb σ)

def α : Fin 2 → ℂ := fun i => (s.flag v).α i

def flg : Matrix Unit (Fin 2) ℂ := .of (fun _ => α s v)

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
section MoveBackward

variable (s : Input K)

def shearCol (n : ℕ) : Matrix (XCoord s.m) (Fin 2) (𝓞 K) :=
  fromRows 0 ((n - 1 : 𝓞 K) • 1)

variable (n : ℕ) (B : Matrix (Fin 2) (Fin s.m) (𝓞 K))

def backward : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  fromBlocks 1 (shearCol s n) (fromCols B 1) ((n : 𝓞 K) • 1) * cipher s

lemma backward_det : (backward s n B).det = 1 := by
  let R := Matrix (Coord s.m) (Coord s.m) (𝓞 K)
  have h : (fromBlocks 1 (shearCol s n) (fromCols B 1) ((n : 𝓞 K) • 1) : R) =
      (fromBlocks 1 0 (fromCols B 1) 1 : R) * fromBlocks 1 (shearCol s n) 0 1 := by
    simp [fromBlocks_multiply, shearCol, fromCols_mul_fromRows, sub_smul]
  simp [backward, h, cipher_det]

def negativeMove (hn : 0 < n) : Trans s where
  N := n
  pos := hn
  A := fromCols B 1
  mat := backward s n B
  unit := by rw [isUnit_iff_isUnit_det, backward_det]; exact isUnit_one
  row i := by
    funext j
    rw [backward, Matrix.mul_apply, Fintype.sum_sum_type, add_comm]
    simp [one_apply, -Fintype.sum_sum_type, -Fin.sum_univ_two]

variable (σ : K →+* ℂ)

/-- Last two rows. -/
def sent : Matrix (Fin 2) (Coord s.m) ℂ :=
  ((backward s n B).map (emb σ)).submatrix Sum.inr id

end MoveBackward

end GS

end OAI.NumberTheory.Beal.Calibration
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Polar
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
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

variable {K : Type} [Field K] [NumberField K]
open WindowPrice

/-- Price of an unmarked move (retaining older marks) including a reserve,
minus capacity budget for that reserve. -/
def State.resNet {s : Input K} {q : ℕ} {A : Type} [Fintype A]
    (S : State s q A) (C : TestPrice K) (a : Act K s.m) (m : ℕ) (H : ℝ) : ℝ :=
  S.cost C (S.oldMarks + S.taps a + S.reserve a m H) - S.resCost a m H

def Polar (s : Input K) (C : TestPrice K) : Prop :=
  ∀ {q : ℕ} [NeZero q] {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A) (U t : ℝ) (T : Trans s) (m M : ℕ) (H : ℝ),
    0 ≤ t → t ≤ U → (∀ x, S.d x + U ≤ H) → M ≠ 0 → m * T.N ∣ M →
    2 * S.resNet C .idle M H + (U-t) * 2 * Module.finrank ℚ K * log T.N ≤
      S.resNet C (.pure s U t) m H + S.cost C (S.oldMarks + S.taps (.neg s U t T))

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.CountableIncompleteness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Countable incompleteness of ultrafilters
-/

section

namespace OAI.SetTheory

open Filter Set

/-- An ultrafilter fails to be closed under countable intersections precisely when
some natural-valued function tends to infinity along it. -/
theorem not_countableInterFilter_iff_exists_tendsto_atTop {ι : Type*} (u : Ultrafilter ι) :
    ¬ CountableInterFilter u.toFilter ↔ ∃ f : ι → ℕ, Tendsto f u atTop := by
  classical
  constructor
  · intro hu
    by_contra hn
    apply hu
    constructor
    intro S hS hmem
    by_contra h
    let := hS.toEncodable
    -- Off the intersection, record the index of any set missing the point.
    have hmiss (x : ι) (hx : x ∉ ⋂₀ S) : ∃ s : S, x ∉ s.val := by
      by_contra! hall
      exact hx (mem_sInter.mpr fun s hs => hall ⟨s, hs⟩)
    let f (x : ι) := if hx : x ∉ ⋂₀ S then Encodable.encode (hmiss x hx).choose else 0
    apply hn
    refine ⟨f, tendsto_atTop.mpr fun n => ?_⟩
    have hfin : {s : S | Encodable.encode s < n}.Finite :=
      (finite_lt_nat n).preimage Encodable.encode_injective.injOn
    have he : ∀ᶠ x in u, ∀ s : S, Encodable.encode s < n → x ∈ s.val :=
      (eventually_all_finite hfin).mpr fun s _ => hmem s.val s.property
    have hout : ∀ᶠ x in u, x ∉ ⋂₀ S := Ultrafilter.eventually_not.mpr h
    filter_upwards [he, hout] with x he hx
    simp only [f, dite_eq_left hx]
    exact le_of_not_gt fun hlt => (hmiss x hx).choose_spec (he _ hlt)
  · rintro ⟨f, hf⟩ h
    let := h
    have he : ∀ᶠ x in u, ∀ n : ℕ, n ≤ f x :=
      eventually_countable_forall.mpr (tendsto_atTop.mp hf)
    obtain ⟨x, hx⟩ := he.exists
    exact Nat.not_succ_le_self _ (hx (f x + 1))

end OAI.SetTheory
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Definitions
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter NumberField
open OAI.SetTheory (not_countableInterFilter_iff_exists_tendsto_atTop)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {K : Type} [Field K]

/-- Supply predicate for a residue or exact sector tap: all finite additive
images killing the modulus have the corresponding mask. Includes typing
and tap at zero. Modulus zero denotes an exact tap. -/
structure World.HasTapMod (W : World L) (c : Cut) (d : ℝ) (m : ℕ)
    (x : W.Val (fun _ => 𝓞 K)) : Prop where
  typed : W.Typed c.I x
  floor : W.At 0 x
  send {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i) (h : ∀ i z, φ i (m • z) = 0) :
    W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (x i w))

namespace SectorTap

/-- Positive moduli to realize exact taps. -/
def seq (u : Ultrafilter ι) (i : ι) : ℕ := by
  classical
  exact if h : ¬ CountableInterFilter u.toFilter then
    ((not_countableInterFilter_iff_exists_tendsto_atTop u).mp h).choose i + 1
  else 1

instance instNeZeroNatSeq (i : ι) : NeZero (seq u i) := by
  constructor
  unfold seq
  split <;> simp

theorem seq_tendsto [Fact (¬ CountableInterFilter u.toFilter)] : Tendsto (seq u) u atTop := by
  have h : ¬ CountableInterFilter u.toFilter := Fact.out
  have hf := (not_countableInterFilter_iff_exists_tendsto_atTop u).mp h
  refine tendsto_atTop_mono ?_ hf.choose_spec
  intro i
  simp [seq, h]

end SectorTap

namespace Read

variable [NumberField K]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- Tap `x` across `c.J` at depth `d`, modulo `m`; `m = 0` denotes an exact tap.
The specification assumes `A.Typed c.I x` (and countable incompleteness of `u` for exact taps). -/
def tapMod (c : Cut) (d : ℝ) (m : ℕ) (x : X → 𝓞 K) : Read L (fun _ => A) :=
  if h : m = 0 then
    (Probe.mask (I := c.I) c.J 0 (up d)).read (fun i y => modO (SectorTap.seq u i) (x y))
  else
    letI : NeZero m := ⟨h⟩
    (Probe.mask (I := c.I) c.J 0 (up d)).read (fun _ y => modO m (x y))

theorem tapMod_ne_zero (c : Cut) (d : ℝ) (m : ℕ) [NeZero m] (x : X → 𝓞 K) :
    (tapMod c d m x : Read L (fun _ => A)) =
      (Probe.mask (I := c.I) c.J 0 (up d)).read (fun _ y => modO m (x y)) := by
  rw [tapMod, dite_eq_right (NeZero.ne m)]

theorem tapMod_exact (c : Cut) (d : ℝ) (x : X → 𝓞 K) :
    (tapMod c d 0 x : Read L (fun _ => A)) =
      (Probe.mask (I := c.I) c.J 0 (up d)).read (fun i y => modO (SectorTap.seq u i) (x y)) := by
  rw [tapMod, dite_eq_left rfl]

end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Basic
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.World

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K]
variable {c : Cut} {d e : ℝ} {m n : ℕ}
variable {x y : W.Val (fun _ => 𝓞 K)}

theorem HasTapMod.congr (hx : W.HasTapMod c d m x) (h : ∀ᶠ i in u, x i = y i) :
    W.HasTapMod c d m y where
  typed := hx.typed.congr h
  floor := hx.floor.congr h
  send φ hφ := (hx.send φ hφ).congr <| h.mono fun _ hi => by simp [hi]

theorem HasTapMod.mono (hx : W.HasTapMod c d m x) (h : e ≤ d) :
    W.HasTapMod c e m x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := (hx.send φ hφ).mono <| Probe.mask_mono c.le (by simp [h])

theorem HasTapMod.send_exact {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (hx : W.HasTapMod c d 0 x) (φ : ∀ i, 𝓞 K →+ G i) :
    W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (x i w)) :=
  hx.send φ (by simp)

theorem HasTapMod.add (hx : W.HasTapMod c d m x) (hy : W.HasTapMod c d m y) :
    W.HasTapMod c d m (x + y) where
  typed := hx.typed.add hy.typed
  floor := hx.floor.add hy.floor
  send φ hφ := by
    simp only [Pi.add_apply, map_add]
    exact (hx.send φ hφ).add (hy.send φ hφ)

/-- Masked homomorphism readings are ordered by kernels. -/
theorem has_mask_of_ker_le
    {X G H : ι → Type} [∀ i, AddGroup (X i)]
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
    {I J : Sector} (hle : J ≤ I) {a b : Plane} {x : W.Val X}
    (p : ∀ i, X i →+ G i) (q : ∀ i, X i →+ H i)
    (h : ∀ i z, p i z = 0 → q i z = 0)
    (hp : W.Has (Probe.mask (I := I) J a b) (fun i w => p i (x i w))) :
    W.Has (Probe.mask (I := I) J a b) (fun i w => q i (x i w)) := by
  have hr : W.Has (Probe.mask (I := I) J a b) (fun i w => (p i).rangeRestrict (x i w)) :=
    has_mask_of_injective hle (fun i => (p i).range.subtype)
      (.of_forall fun _ => Subtype.val_injective) hp
  let f (i : ι) : (p i).range →+ H i :=
    (p i).rangeRestrict.liftOfSurjective (p i).rangeRestrict_surjective
      ⟨q i, fun z hz => h i z <| congrArg Subtype.val hz⟩
  refine (hr.mask_map hle f).congr <| .of_forall fun i => funext fun _ => ?_
  exact AddMonoidHom.liftOfRightInverse_comp_apply ..

section

variable [NumberField K] [NeZero m]

theorem HasTapMod.send_mod (hx : W.HasTapMod c d m x) :
    W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => modO m (x i w)) :=
  hx.send (fun _ => (modO m).toAddMonoidHom) (by simp)

theorem hasTapMod_iff_mod (ht : W.Typed c.I x) (hf : W.At 0 x) :
    W.HasTapMod c d m x ↔
      W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => modO m (x i w)) := by
  refine ⟨HasTapMod.send_mod, fun h => ⟨ht, hf, fun φ hφ =>
    has_mask_of_ker_le c.le (fun _ => (modO m).toAddMonoidHom) φ ?_ h⟩⟩
  intro i z hz
  obtain ⟨t, rfl⟩ := modO_eq_zero.mp hz
  rw [← nsmul_eq_mul, hφ]

end

theorem hasTapMod_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {a : Plane} (ha : W.At a x) (hd : ∀ r ∈ c.J, d ≤ temp r a) :
    W.HasTapMod c d m x where
  typed := ht
  floor := hf
  send φ _ := by
    have htx := ht.map fun i => φ i
    refine (has_sup.mpr ⟨has_tap.mpr ⟨htx, hf.map _⟩,
      has_tap.mpr ⟨htx, ha.map _⟩⟩).mono ?_
    rw [Probe.mask, Probe.focus_le_iff c.le le_sup_left, Probe.res_sup _ _ c.le,
      Probe.res_tap a c.le]
    exact le_sup_of_le_right (Probe.tap_mono (by simpa))

theorem hasTapMod_of_nonpos (ht : W.Typed c.I x) (hf : W.At 0 x) (hd : d ≤ 0) :
    W.HasTapMod c d m x :=
  hasTapMod_of_at ht hf hf (by simp [hd])

theorem at_of_mask
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : W.Val G} {I J : Sector} {a b : Plane}
    (h : J ≤ I) (ht : W.Typed J x)
    (hx : W.Has (Probe.mask (I := I) J a b) x) :
    W.At b x := by
  have hr := (has_res h).mpr ⟨ht, hx⟩
  rw [Probe.res_mask _ _ h] at hr
  exact (has_tap.mp hr).2

section

variable [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {z : W.Val (fun _ => X)} {f : X → 𝓞 K}

theorem sees_tapMod_ne_zero [NeZero m] (hf : A.Typed c.I f) :
    W.Sees (Read.tapMod (A := A) c d m f) z ↔
      W.Assigns (fun _ => A) z ∧ W.HasTapMod c d m (fun i w => f (z i w)) := by
  rw [Read.tapMod_ne_zero, sees_read (by exact .of_forall fun _ => hf.post _)]
  refine and_congr_right fun hz => ?_
  rw [hasTapMod_iff_mod (hz.typed (.of_forall fun _ => hf)) (hz.zero.map _)]

theorem sees_tapMod_of (hf : A.Typed c.I f)
    (hz : W.Assigns (fun _ => A) z) (h : W.HasTapMod c d m (fun i w => f (z i w))) :
    W.Sees (Read.tapMod (A := A) c d m f) z := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Read.tapMod_exact, sees_read (by exact .of_forall fun _ => hf.post _)]
    exact ⟨hz, h.send_exact fun i => (modO (SectorTap.seq u i)).toAddMonoidHom⟩
  · have : NeZero m := ⟨hm⟩
    exact (sees_tapMod_ne_zero hf).mpr ⟨hz, h⟩

end

end OAI.NumberTheory.Beal.ProbeCalculus.World
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Extension
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y}

/-- Extend an environment, with auxiliary readings `e` in the extension.
A comparison of original readings may be carried out upstairs given `e`,
paying error `δ`. -/
structure Extension (A : Env X) (f : Y → X)
    (e : Read L (fun _ => B)) (δ : ℝ) : Prop where
  loc : B.Local A f
  ub {r s : Read L (fun _ => A)} {d : Asymptotic u} :
    (r.comap (fun _ => f)).UB (s.comap (fun _ => f) ⊔ e) d →
    r.UB s (d + Asymptotic.const u δ)
  bound {r s : Read L (fun _ => A)} {d : Asymptotic u} :
    (r.comap (fun _ => f)).Bound (s.comap (fun _ => f) ⊔ e) d →
    r.Bound s (d + Asymptotic.const u δ)

namespace Extension

variable {f : Y → X} {e : Read L (fun _ => B)} {δ : ℝ}
variable {W : World L} {y : W.Val (fun _ => Y)}

theorem loc_ev (h : Extension A f e δ) : ∀ᶠ _ in (u : Filter ι), B.Local A f :=
  .of_forall fun _ => h.loc

theorem sees (h : Extension A f e δ)
    {r : Read L (fun _ => A)} :
    W.Sees (r.comap (B := fun _ => B) (fun _ => f)) y ↔
      W.Assigns (fun _ => B) y ∧ W.Sees r (fun i w => f (y i w)) :=
  World.sees_comap (.of_forall fun _ => h.loc)

theorem sees_sup (h : Extension A f e δ)
    {r : Read L (fun _ => A)} :
    W.Sees (r.comap (fun _ => f) ⊔ e) y ↔
      W.Sees r (fun i w => f (y i w)) ∧ W.Sees e y := by
  rw [World.sees_sup, h.sees]
  exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨⟨b.assigns,a⟩,b⟩⟩

theorem ub_of_le (h : Extension A f e δ)
    {r s : Read L (fun _ => A)}
    (hle : ∀ (W : World L) (y : W.Val (fun _ => Y)), W.Sees e y →
      W.Sees s (fun i w => f (y i w)) → W.Sees r (fun i w => f (y i w))) :
    r.UB s (Asymptotic.const u δ) := by
  rw [← zero_add (Asymptotic.const _ _)]
  refine h.ub <| Read.ub_zero <| Read.le_iff.mpr fun W y => ?_
  rw [h.sees_sup, h.sees]
  exact fun ⟨hs,he⟩ => ⟨he.assigns, hle W y he hs⟩

theorem comp [Finite Z] [Nonempty Z] {C : Env Z} {g : Z → Y}
    {e' : Read L (fun _ => C)} {δ' : ℝ}
    (h : Extension A f e δ) (k : Extension B g e' δ') :
    Extension A (fun z => f (g z)) (e.comap (fun _ => g) ⊔ e') (δ' + δ) where
  loc := h.loc.comp k.loc
  ub {r s d} hyp := by
    rw [map_add, ← add_assoc]
    refine h.ub <| k.ub ?_
    rwa [Read.comap_sup k.loc_ev, Read.comap_comap h.loc_ev k.loc_ev,
      Read.comap_comap h.loc_ev k.loc_ev, sup_assoc]
  bound {r s d} hyp := by
    rw [map_add, ← add_assoc]
    refine h.bound <| k.bound ?_
    rwa [Read.comap_sup k.loc_ev, Read.comap_comap h.loc_ev k.loc_ev,
      Read.comap_comap h.loc_ev k.loc_ev, sup_assoc]

/-- Fresh-variable trick for the shadow lemma. Attach a tap of a difference
(or any function allowing recovery of the fresh variable given old ones). -/
theorem fresh_tap (L : Series u) (J : Sector) (p : Plane) {I : Sector}
    (g : X × Y → Z) (hg : (A.prod (Env.atom J Y)).Typed I g)
    (hr : ∀ x, Function.Injective (fun y => g (x,y)))
    (hδ : I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard
          - J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y) ≤ δ) :
    Extension A Prod.fst (Read.tap p (fun _ => g) :
      Read L (fun _ => A.prod (Env.atom J Y))) δ := by
  let E := Read.tap p (fun _ => g) (L := L) (A := fun _ => A.prod (Env.atom J Y))
  let D := Read.tap p (fun _ => id) (L := L) (A := fun _ => A)
  let T := Read.tap p (fun _ => id) (L := L) (A := fun _ => Env.atom J Y)
  let price := I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard
  have he : E.UB ⊥ (Asymptotic.const u price) := by
    simpa [Asymptotic.mk_const] using Read.tap_ub (L := L) p 0 (.of_forall fun _ => hg)
  have hc : Asymptotic.const u price - T.cost ≤ Asymptotic.const u δ := by
    unfold T
    rw [Read.cost_tap_atom, Asymptotic.mk_const, ← map_sub]
    exact Asymptotic.const_le.mpr hδ
  have ht : T.right (fun _ => A) ≤ E ⊔ D.left _ := by
    unfold Read.right Read.left T D
    unfold E
    rw [Read.comap_tap (.of_forall fun _ => Env.local_snd),
      Read.comap_tap (.of_forall fun _ => Env.local_fst)]
    refine Read.le_iff.mpr fun W z => ?_
    simp only [World.sees_sup, World.sees_tap, id_eq]
    rintro ⟨⟨ha, he⟩, -, hd⟩
    refine ⟨ha, (he.pair hd).of_factors <| .of_forall fun i w v h => hr (z i w).1 ?_⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact h₁.trans (by rw [h₂])
  exact ⟨Env.local_fst,
    fun h => (Read.ub_fresh he ht h).weaken (add_le_add le_rfl hc),
    fun h => (Read.bound_fresh he.bound ht h).weaken (add_le_add le_rfl hc)⟩

end Extension
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Site
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Env.atom_rel _root_.OAI.NumberTheory.Beal.Cone.Env.local_atom _root_.OAI.NumberTheory.Beal.Cone.Env.pi_rel _root_.OAI.NumberTheory.Beal.Cone.Env.prod_rel _root_.OAI.NumberTheory.Beal.Cone.Env.rel_refl _root_.OAI.NumberTheory.Beal.Cone.Env.typed_atom _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Rows.env_atom _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone MeasureTheory

variable {I J : Sector} {H s D : ℝ}

theorem width_le_add
    {p : Plane} (hH : 0 ≤ H) (Q : Sector)
    (h : ∀ r ∈ I, r ∉ J → 0 < temp r p → r ∈ Q ∧ temp r p ≤ H) :
    I.width (fun r => max (temp r p) 0)
      ≤ J.width (fun r => max (temp r p) 0) + Q.mass * H := by
  let f (r : ℝ) := max (temp r p) 0
  have hf (r) : 0 ≤ f r := le_max_right ..
  have hi : Integrable f slopeVol := (integrable_temp p).sup (integrable_const _)
  change I.width f ≤ J.width f + _
  rw [← Q.width_const]
  unfold Sector.width
  rw [← integral_indicator I.measurableSet, ← integral_indicator J.measurableSet,
    ← integral_indicator Q.measurableSet]
  rw [← integral_add (hi.indicator J.measurableSet)
    ((integrable_const _).indicator Q.measurableSet)]
  refine integral_mono (hi.indicator I.measurableSet)
    ((hi.indicator J.measurableSet).add ((integrable_const _).indicator Q.measurableSet)) ?_
  intro r
  have hj : 0 ≤ (J : Set ℝ).indicator f r := Set.indicator_nonneg (fun _ _ => hf _) _
  have hq : 0 ≤ (Q : Set ℝ).indicator (fun _ => H) r := Set.indicator_nonneg (fun _ _ => hH) _
  dsimp only
  by_cases hr : r ∈ (I : Set ℝ)
  · rw [Set.indicator_of_mem hr]
    by_cases hrj : r ∈ (J : Set ℝ)
    · rw [Set.indicator_of_mem hrj]
      exact le_add_of_nonneg_right hq
    · rcases le_or_gt (temp r p) 0 with hn | hp
      · exact (max_le hn le_rfl).trans (add_nonneg hj hq)
      · obtain ⟨hrq, ht⟩ := h r hr hrj hp
        rw [Set.indicator_of_mem (SetLike.mem_coe.mpr hrq)]
        exact (max_le ht hH).trans (le_add_of_nonneg_left hj)
  · rw [Set.indicator_of_notMem hr]
    exact add_nonneg hj hq

theorem base_line (hle : J ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) {w : ℝ} (hw : 0 < w) :
    ∃ (a : Plane) (Q : Sector), Q.hi - Q.lo = w ∧
      (∀ r ∈ J, 0 ≤ temp r a) ∧ (∀ r ∈ I, temp r a ≤ D) ∧
      (∀ r ∈ I, r ∉ J → -w < temp r a → r ∈ Q ∧ temp r a ≤ 0) := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp hle
  rcases hside with h | h
  · refine ⟨!₂[-1, J.hi], ⟨J.hi, J.hi + w, by linarith⟩, by dsimp <;> ring, ?_, ?_, ?_⟩
    all_goals simp [Sector.mem_iff, temp]
    all_goals grind
  · refine ⟨!₂[1, -J.lo], ⟨J.lo - w, J.lo, by linarith⟩, by dsimp <;> ring, ?_, ?_, ?_⟩
    all_goals simp [Sector.mem_iff, temp]
    all_goals grind

theorem exists_site (hle : J ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) (hH : 0 ≤ H) (hs : 0 < s) :
    ∃ p : Plane, (∀ r ∈ J, H ≤ temp r p) ∧
      I.width (fun r => max (temp r p) 0) ≤ H * (1 + s*D) ∧
      I.width (fun r => max (temp r p) 0) ≤
        J.width (fun r => max (temp r p) 0) + H * s⁻¹ := by
  obtain ⟨a, Q, hw, hj, hi, hq⟩ := base_line hle hside hD (inv_pos.mpr hs)
  have : 0 < D := lt_of_lt_of_le (sub_pos.mpr I.lt) hD
  let p := H • (up 1 + s • a)
  have hp (r) : temp r p = H * (1 + s * temp r a) := by simp only [p, temp_smul, temp_add, temp_up]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro r hr
    rw [hp]
    exact le_mul_of_one_le_right hH
      (le_add_of_nonneg_right (mul_nonneg hs.le (hj r hr)))
  · calc
      _ ≤ I.width (fun _ => H * (1 + s*D)) := by
        refine I.width_mono (fun r hr => max_le ?_ (by positivity))
        rw [hp]
        gcongr
        exact hi r hr
      _ ≤ _ := by
        rw [I.width_const]
        exact mul_le_of_le_one_left (by positivity) I.mass_le_one
  · refine (width_le_add hH Q ?_).trans (add_le_add le_rfl ?_)
    · intro r hr hn
      rw [hp]
      intro h
      have ht := pos_of_mul_pos_right h hH
      have : -s⁻¹ < temp r a := by
        apply lt_of_mul_lt_mul_left _ hs.le
        rw [mul_neg, mul_inv_cancel₀ hs.ne']
        linarith
      obtain ⟨hrq, hre⟩ := hq r hr hn this
      exact ⟨hrq, mul_le_of_le_one_right hH (by simpa using
        (mul_nonpos_of_nonneg_of_nonpos hs.le hre))⟩
    · rw [mul_comm Q.mass]
      exact mul_le_mul_of_nonneg_left (Q.mass_le_sub.trans hw.le) hH

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Casting
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone Filter NumberField Real

variable {ι : Type} {u : Ultrafilter ι}
variable {K X J S : Type} [Field K] [Finite X] [Nonempty X] [Finite J] [Finite S]
variable {A : Env X} {c : Cut} {H D R ℓ : ℝ} {r : J → ℝ}
variable {f : X → J → 𝓞 K}

theorem exists_one (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    {I T : Sector} (houter : I ≤ c.I) (hle : T ≤ I) (hinner : c.J ≤ T)
    (hside : T.lo = I.lo ∨ T.hi = I.hi) (hD : I.hi - I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j + ℓ ≤ R + 2*ℓ)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ∃ e : Read L (fun _ => A.prod (Env.atom T (Box S (fun j => r j + ℓ)))),
      Extension A Prod.fst e (fee (Nat.card (J × S)) H D R ℓ) ∧
      ∀ (W : World L) z, W.Sees e z → ∀ j, W.HasTapMod c H 0
        (fun i w => f (z i w).1 j - (z i w).2.val b j) := by
  obtain ⟨p, hp, hu, hv⟩ := exists_site hle hside hD hH (exp_pos (ℓ/2))
  let g (z : X × Box S (fun j => r j + ℓ)) := f z.1 - z.2.val b
  have hg : (A.prod (Env.atom T _)).Typed I g := by
    intro z z' h
    unfold g
    rw [hf h.1, h.2 hle]
  have hD0 := (sub_nonneg.mpr I.lt.le).trans hD
  refine ⟨Read.tap p (fun _ => g), Extension.fresh_tap L T p g hg ?_ ?_, ?_⟩
  · intro x y y' h
    exact Box.val_injective b (sub_right_injective h)
  · exact fee_bound (by positivity) hH hD0 hR hℓ
      (I.width_nonneg (fun _ _ => le_max_right ..))
      (Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Nat.card_pos))
      hu hv (log_card_Box_le (by positivity) hub) (log_range_sub b f hr hx hℓ)
  · intro W z hz j
    obtain ⟨ha, hat⟩ := World.sees_tap.mp hz
    have ht := ha.typed (.of_forall fun _ => hg.mono houter)
    exact World.hasTapMod_of_at (ht.map (fun _ y => y j))
      (ha.zero.map (fun _ z => g z j)) (hat.map fun _ y => y j)
      (fun r hr => hp r (hinner hr))

/-- Shadow lemma. There is an extension with fresh box variables of type
`c.J`, whose difference from the original vector is supplied exactly on that
sector to depth `H`. The ambient environment for the extension is a product
of an unspecified environment and fresh box variables (so means of box-only
functions use just box-uniform means). -/
theorem exists_cast (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    (hD : c.I.hi - c.I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (B : Env Y)
      (e : Read L (fun _ => B.prod (Env.atom c.J (Box S (fun j => r j + ℓ + ℓ)))))
      (proj : Y × Box S (fun j => r j + ℓ + ℓ) → X),
      Extension A proj e (2 * fee (Nat.card (J × S)) H D R ℓ) ∧
      ∀ (W : World L) z, W.Sees e z → ∀ j, W.HasTapMod c H 0
        (fun i w => f (proj (z i w)) j - (z i w).2.val b j) := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp c.le
  let T : Sector := ⟨c.J.lo, c.I.hi, c.J.lt.trans_le hh⟩
  have ho : T ≤ c.I := Sector.le_iff.mpr ⟨hl, le_rfl⟩
  have hi : c.J ≤ T := Sector.le_iff.mpr ⟨le_rfl, hh⟩
  obtain ⟨e₁, k₁, s₁⟩ := exists_one (c := c) L b le_rfl ho hi (.inr rfl)
    hD hH hR hℓ hf hr (fun j => by linarith [hub j]) hx
  let g (z : X × Box S (fun j => r j + ℓ)) := z.2.val b
  have hg : (A.prod (Env.atom T _)).Typed T g := by
    intro z z' h
    unfold g
    rw [h.2 le_rfl]
  have hD' : T.hi - T.lo ≤ D := (sub_le_sub_left hl _).trans hD
  obtain ⟨e₂, k₂, s₂⟩ := exists_one (r := fun j => r j + ℓ)
    L b ho hi le_rfl (.inl rfl) hD' hH hR hℓ hg
    (fun j => add_nonneg (hr j) hℓ) (fun j => by linarith [hub j])
    (fun z j i => z.2.val_bound b j i)
  rw [two_mul]
  refine ⟨_, inferInstance, inferInstance, _, _, _, k₁.comp k₂, fun W z hz j => ?_⟩
  obtain ⟨hz₁,hz₂⟩ := k₂.sees_sup.mp hz
  refine ((s₁ W _ hz₁ j).add (s₂ W z hz₂ j)).congr <| .of_forall fun _ => funext fun _ => ?_
  exact sub_add_sub_cancel _ _ _

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Exact
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K]
variable {c : Cut} {d : ℝ}

namespace World

-- Decode in a shadowed setting: x is the signal, y the box variable.
theorem decode
    {x y : W.Val (fun _ => 𝓞 K)}
    (hdiff : W.HasTapMod c d 0 (x - y))
    (ht : W.Typed c.J y) (hf : W.At 0 y)
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i) (hi : ∀ᶠ i in u, Set.InjOn (φ i) (Set.range (y i)))
    (hx : W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (x i w))) :
    W.HasTapMod c d 0 x := by
  have h : W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (y i w)) :=
    (hx.sub (hdiff.send_exact φ)).congr (.of_forall fun _ => by ext; simp)
  have ha : W.At (up d) y :=
    (at_of_mask c.le (ht.map _) h).of_factors (hi.mono fun _ hi w v =>
      hi (Set.mem_range_self w) (Set.mem_range_self v))
  simpa using hdiff.add (hasTapMod_of_at (ht.mono c.le) hf ha (by simp))

end World

variable [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}

namespace Read

open SectorTap

theorem mask_ub_any (hf : A.Typed c.I f) (d ε : ℝ) (hε : 0 < ε) :
    ∃ s : Set (𝓞 K), s.Finite ∧
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u}
        {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
        (φ : ∀ i, 𝓞 K →+ G i), (∀ᶠ i in u, Set.InjOn (φ i) s) →
        ∀ {H : ι → Type} [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
          (ψ : ∀ i, 𝓞 K →+ H i),
          ((Probe.mask (I := c.I) c.J 0 (up d)).read (fun i x => ψ i (f x)) :
            Read L (fun _ => A)).UB
            ((Probe.mask (I := c.I) c.J 0 (up d)).read (fun i x => φ i (f x)))
            (Asymptotic.const u ε) := by
  let b := RingOfIntegers.basis K
  let S := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  obtain ⟨R,hR,hx⟩ := exists_bound b f
  obtain ⟨ℓ,hℓ,hsmall⟩ := ((eventually_ge_atTop 0).and
    ((fee_tendsto (Nat.card (Unit × S)) (max d 0) (c.I.hi - c.I.lo) R).eventually
      (ge_mem_nhds (half_pos hε)))).exists
  let g (y : Box S (fun _ : Unit => R+ℓ+ℓ)) := y.val b ()
  refine ⟨Set.range g, Set.finite_range _, ?_⟩
  intro ι u L G _ _ φ hi H _ _ ψ
  obtain ⟨Y,_,_,B,e,p,k,hs⟩ := exists_cast (c := c) (r := fun _ : Unit => R)
    L b le_rfl (le_max_right d 0) hR hℓ
    (hf.post (fun x (_ : Unit) => x)) (fun _ => hR) (fun _ => le_rfl) (fun x _ => hx x)
  refine (k.ub_of_le fun W z hz => ?_).weaken (Asymptotic.const_le.mpr
    (by rw [mul_comm]; exact (le_div_iff₀ (by norm_num)).mp hsmall))
  rw [World.sees_read (by exact .of_forall fun _ => hf.post _),
    World.sees_read (by exact .of_forall fun _ => hf.post _)]
  rintro ⟨ha, hm⟩
  have htd := (hs W z hz ()).mono (le_max_left ..)
  obtain ⟨ht,hf⟩ := World.assigns_atom.mp (World.assigns_prod.mp hz.assigns).2
  refine ⟨ha, (World.decode htd (ht.map fun _ => g)
    (hf.map fun _ => g) φ ?_ hm).send_exact ψ⟩
  refine hi.mono fun _ hi => hi.mono ?_
  rintro _ ⟨w,rfl⟩
  exact Set.mem_range_self _

/-- Exact sector taps supply masked taps on every finite additive image. -/
theorem mask_le_tapMod_exact [Fact (¬ CountableInterFilter u.toFilter)] (hf : A.Typed c.I f)
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i) :
    ((Probe.mask (I := c.I) c.J 0 (up d)).read (fun i x => φ i (f x)) :
      Read L (fun _ => A)) ≤ tapMod c d 0 f := by
  rw [tapMod_exact, le_iff_ub_zero]
  refine ub_of_approx fun ε hε => ?_
  obtain ⟨s, hs, h⟩ := mask_ub_any hf d ε hε
  rw [zero_add]
  exact h (fun i => (modO (SectorTap.seq u i)).toAddMonoidHom)
    (seq_tendsto.eventually (eventually_injOn_modO hs)) φ

end Read

variable [Fact (¬ CountableInterFilter u.toFilter)] {m : ℕ}

namespace World

/-- Sector taps realize their semantics, including exact taps. -/
theorem sees_tapMod (hf : A.Typed c.I f) {x : W.Val (fun _ => X)} :
    W.Sees (Read.tapMod (A := A) c d m f) x ↔
      W.Assigns (fun _ => A) x ∧ W.HasTapMod c d m (fun i w => f (x i w)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨fun hx => ⟨hx.assigns, hx.assigns.typed (.of_forall fun _ => hf),
      hx.assigns.zero.map _, fun φ _ => ?_⟩, fun ⟨ha,h⟩ => sees_tapMod_of hf ha h⟩
    exact ((sees_read (by exact .of_forall fun _ => hf.post _)).mp
      (hx.mono (Read.mask_le_tapMod_exact hf φ))).2
  · have : NeZero m := ⟨hm⟩
    exact sees_tapMod_ne_zero hf

end World

namespace Read

omit [Fact (¬ CountableInterFilter u.toFilter)] in
theorem tapMod_le_tap (hf : A.Typed c.I f) :
    (tapMod c d m f : Read L (fun _ => A)) ≤ tap (up d) (fun _ => f) := by
  refine le_iff.mpr fun W x hx => ?_
  obtain ⟨ha,h⟩ := World.sees_tap.mp hx
  exact World.sees_tapMod_of hf ha (World.hasTapMod_of_at
    (ha.typed (.of_forall fun _ => hf)) (ha.zero.map _) h (by simp))

end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_PolarRow
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.PolarAux
open ProbeCalculus Cone Spectral
open Matrix NumberField Real Module

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : Type} {A : Env X}

structure Row (s : Input K) (A : Env X) where
  c : Cut
  sig : X → Letter s.m → 𝓞 K
  typed : A.Typed c.I sig
  d : ℝ
  U : ℝ
  t : ℝ
  H : ℝ
  T : Trans s
  m : ℕ
  M : ℕ
  ht : 0 ≤ t
  hU : t ≤ U
  hH : d + U ≤ H
  hM : M ≠ 0
  hm : m * T.N ∣ M

namespace Row

variable (r : Row s A)

section

def ans (a : Act K s.m) (x : X) : Letter s.m → 𝓞 K :=
  a.mat *ᵥ r.sig x

def fwd := Act.pure s r.U r.t
def bwd := Act.neg s r.U r.t r.T

section
variable [Finite X] [Nonempty X]

def taps (a : Act K s.m) (h : Letter s.m → ℝ) (m : ℕ) : Read L (fun _ => A) :=
  Finset.univ.sup fun i => Read.tapMod r.c (h i) m (fun x => r.ans a x i)

def path (a : Act K s.m) : Read L (fun _ => A) :=
  r.taps a (fun i => r.d + a.h i) 0

def endpt (a : Act K s.m) (m : ℕ) : Read L (fun _ => A) :=
  r.path a ⊔ r.taps a (fun _ => r.H) m

end

def price (a : Act K s.m) (m : ℕ) : ℝ :=
  ∑ i, r.c.J.mass * ((r.H - (r.d + a.h i)) * (finrank ℚ K * log m))

end

/-- Cipher rows forward, transverse rows backward. -/
def hybrid (x : X) (i : Letter s.m) : 𝓞 K :=
  match i with
  | .inl (.inr _) => r.ans r.bwd x i
  | _ => r.ans r.fwd x i

def mult : Letter s.m → ℕ
  | .inl (.inr _) => r.T.N
  | _ => 1

variable [Finite X] [Nonempty X]
open World

/-- The three interpolated supplies for one letter. -/
def bundle (i : Letter s.m) (d y z : ℝ) : Read L (fun _ => A) :=
  Read.tapMod r.c d 0 (fun x => r.hybrid x i) ⊔
    Read.tapMod r.c y r.m (fun x => r.ans r.bwd x i) ⊔
    Read.tapMod r.c z (r.m * r.mult i) (fun x => r.ans r.bwd x i)

variable [Fact (¬ CountableInterFilter u.toFilter)] {W : World L} {x : W.Val (fun _ => X)}

/-- Midpoint heights for m. -/
def hi (i : Letter s.m) : ℝ :=
  r.d + (r.H - (r.d + r.fwd.h i)) / 2

/-- Midpoint heights for m * mult. -/
def lo (i : Letter s.m) : ℝ :=
  r.d + (r.U - r.fwd.h i) / 2

def mid : Read L (fun _ => A) :=
  Finset.univ.sup fun i => r.bundle i r.d (r.hi i) (r.lo i)

def testPrice (i : Letter s.m) : ℝ :=
  r.c.J.mass * ((r.H - r.d) * (finrank ℚ K * log r.M)) -
  (r.c.J.mass * ((r.H - (r.d + r.fwd.h i)) * (finrank ℚ K * log r.m)) +
    r.c.J.mass * ((r.U - r.fwd.h i) * (finrank ℚ K * log (r.mult i)))) / 2

end Row
end OAI.NumberTheory.Beal.Calibration.PolarAux
end
end

section
-- module Solutions.OAIQ852BL.Beal_Packet_Laws
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
open NumberField
open scoped BigOperators

namespace OAI.NumberTheory.Beal
open Cone WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type}

namespace Packet
variable (P : Packet K q A) [Fintype A]

@[simp] lemma markers_zero (h : ℝ) : P.markers 0 h = 0 := by simp [markers]

omit [NumberField K] in
@[simp] lemma scale_tap (u : A → 𝓞 K) (h : ℝ) (m : ℕ) (g : ℝ) :
    (P.tap u h m).scale g = P.tap u (g*h) m := by simp [tap, Test.tap]

omit [NumberField K] in
@[simp] lemma scale_taps (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ) (g : ℝ) :
    (P.taps B h m).scale g = P.taps B (fun a => g*h a) m := by simp [taps]

@[simp] lemma scale_marker (a : A) (s : Slot K) (h : ℝ) (g : ℝ) :
    (P.marker a s h).scale g = P.marker a s (g*h) := by simp [marker, Test.win]

@[simp] lemma scale_markers (s : A → Multiset (Slot K)) (h : ℝ) (g : ℝ) :
    (P.markers s h).scale g = P.markers s (g*h) := by
  simp [markers, map_multiset_sum]

end Packet
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Primed
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration

open WindowPrice Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

section Forms

variable (s : Input K) {M : Type*} [AddCommGroup M]

def cipherVal [Module (𝓞 K) M] (x : Coord s.m → M) (i : XCoord s.m) : M :=
  x (.inl i) - ∑ j, s.L i j • x (.inr j)

def flagVal (v : FinPlace K) (x : Coord s.m → M) (i : Fin 2) : M :=
  ∑ j, (s.flag v).mat i j • x (.inr j)

end Forms

namespace State

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

/-- Vector of primed outputs. -/
def primed (j : A × Fin q) (x : S.P.Assign) (i : Letter s.m) : 𝓞 K :=
  ∑ x', S.B j.1 x' * S.P.out (x', i) j.2 x

def X (j : A × Fin q) (x : S.P.Assign) (i : Coord s.m) : 𝓞 K :=
  S.primed j x (.inl i)

def Z (j : A × Fin q) (x : S.P.Assign) (i : Coord s.m) : 𝓞 K :=
  S.primed j x (.inr i)

/-- Primed outputs in move basis. -/
def resp (a : Act K s.m) (j : A × Fin q) (x : S.P.Assign) : Letter s.m → 𝓞 K :=
  a.mat *ᵥ S.primed j x

/-- Ask for one tap on a signal in the angle, focused on the middle. -/
def ask (f : S.P.Assign → 𝓞 K) (h : ℝ) (m : ℕ := 0) : Test K S.P.env :=
  Test.tap ⟨S.P.angle.cut, f, S.P.typed _, m⟩ h

@[simp] theorem scale_ask (f : S.P.Assign → 𝓞 K) (h : ℝ) (m : ℕ) (b : ℝ) :
    (S.ask f h m).scale b = S.ask f (b*h) m := Test.scale_run ..

end State
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepDefinitions
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField Real Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

/-- Data witnessing that row taps should receive rebates associated to a slot.

The slot is active on some subset of packets, and `C` describes a change
of basis on that subset. The markers supply the slot jet on all those packets.
Meanwhile, thanks to the decomposition `C = F * B` and depth condition below,
the tested rows also supply the slot jet on the `C`-transformed outputs at
depths `f`. This overlap is what we price as a rebate. -/
structure Rebate (K : Type) [Field K] [CharZero K] (A : Type) where
  slot : Slot K
  active : Finset A
  f : A → ℝ
  F : Matrix A A (𝓞 K)
  C : Matrix A A (𝓞 K)
  D : Matrix A A (𝓞 K)

variable {K : Type} [Field K] [NumberField K]
variable {q : ℕ} {A : Type} {J : Type}
variable [Fintype A] [DecidableEq A] [Fintype J]

/-- Certificate requirements for a rebate. -/
structure Rebate.Valid (r : Rebate K A) (B : Matrix A A (𝓞 K)) (h : A → ℝ) : Prop where
  factor : r.F * B = r.C
  inv : r.D * r.C = 1
  active_C : ∀ a ∈ r.active, ∀ b, r.C a b ≠ 0 → b ∈ r.active
  active_D : ∀ a ∈ r.active, ∀ b, r.D a b ≠ 0 → b ∈ r.active
  tri : ∀ a ∈ r.active, ∀ b, r.F a b ≠ 0 → r.f a ≤ h b

/-- Packets and row data, including a residual length certificate (`len`, `lo`, `rank`). -/
structure SweepData (K : Type) [Field K] [NumberField K] (q : ℕ) (A J : Type) where
  P : Packet K q A
  B : Matrix A A (𝓞 K)
  h : A → ℝ
  top : ℝ
  slots : A → Multiset (Slot K)
  reb : J → Rebate K A
  len : (K →+* ℂ) → A → ℝ
  lo : (K →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  /-- Lower clipping point for the depths, just below average. -/
  base : ℝ

namespace SweepData

variable (s : SweepData K q A J)

/-- Costed test. -/
def test : Test K s.P.env :=
  s.P.markers s.slots s.top + s.P.taps s.B s.h

/-- Predicted cost, normalized per packet. -/
def pred : ℝ :=
  𝔼 a, (s.h a * (∑ σ, s.len σ a) +
    ∑ j, if a ∈ (s.reb j).active then
      2 * (s.reb j).slot.band.len * (s.top - (s.reb j).f a)
    else 0)

/-- Requirements to apply the sweep bound. The exponent conventions keep slack
for coarse estimates. -/
structure Valid (g : Rate) : Prop where
  q_pos : 0 < q
  angle : s.P.angle.η = g.r (-1_000_000_000)
  tame : ∀ a, s.P.stage.Tame (s.P.leaf a) (g.r 10)
  width : ∀ a, (s.P.leaf a).width ∈ Set.Icc (g.r 490000) (g.r 510000)
  base : s.base ∈ Set.Icc 0 (g.r 12000)
  depth : ∀ a, s.h a ≤ g.r 12000
  top : s.top = g.r 200000
  slots : ∀ a, s.slots a =
    ∑ j, if a ∈ (s.reb j).active then {(s.reb j).slot} else 0
  rebate : ∀ j, (s.reb j).Valid s.B s.h
  freq_lo : ∀ j, exp (-(g.r 70000)) ≤ (s.reb j).slot.band.lo
  freq_hi : ∀ j, (s.reb j).slot.band.hi ≤ exp (g.r 70000)
  apart : ∀ j k, j ≠ k →
    ((s.reb j).slot.band = (s.reb k).slot.band ∧ (s.reb j).slot.σ ≠ (s.reb k).slot.σ) ∨
    (s.reb j).slot.band.hi ≤ (s.reb k).slot.band.lo ∨
    (s.reb k).slot.band.hi ≤ (s.reb j).slot.band.lo
  count : Fintype.card J ≤ g.n 12000
  diag : ∀ σ a, s.lo σ a a = 1
  tri : ∀ σ a b, s.lo σ a b ≠ 0 → a = b ∨ s.rank b < s.rank a ∧ s.h a ≤ s.h b
  norm_sq : ∀ σ a,
    ∑ b, ‖(s.lo σ * s.B.map (fun x => σ x)) a b‖ ^ 2 *
      exp (2 * (2 * (s.P.leaf b).width)) ≤ exp (2 * s.len σ a)
  total : ∀ σ, ∑ a, s.len σ a = ∑ a, 2 * (s.P.leaf a).width
  len : ∀ σ a, s.len σ a ∈ Set.Icc 0 (g.r 600000)
  mean : (𝔼 a, s.h a) ≤ s.base + g.r 6000
  tail : (𝔼 a, max (s.base - s.h a) 0) ≤ g.r (-9_000_000)

end SweepData

/-- Interface for the sweep upper bound at a fixed rate. -/
def SweepUpper (K : Type) [Field K] [NumberField K] (g : Rate)
    (cost : ∀ {X : Type} [Finite X] [Nonempty X] {e : Cone.Env X}, Test K e → ℝ) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J]
    (s : SweepData K q A J), s.Valid g →
      cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepSetup
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData
variable (s : SweepData K q A J)

def labels [DecidableEq A] [Fintype J] (a : A) : Finset J :=
  Finset.univ.filter (fun j => a ∈ (s.reb j).active)

/-- Clipped depths for tested rows. -/
def depth (a : A) : ℝ := max s.base (s.h a)

/-- Clipped depths for each rebate, i.e., through which the slot should count as overlap. -/
def level (a : A) (j : J) : ℝ := max s.base ((s.reb j).f a)

def vol (a : A) : ℝ := ∑ σ, s.len σ a

def band (j : J) : Band := (s.reb j).slot.band

variable [Fintype A]

def leafCost : ℝ :=
  2 * s.base * s.P.angle.ω * ∑ a, log (Fintype.card (s.P.leaf a).α)

/-- Upper price entropy bill with `c` the per-depth error, `e` a further per-coordinate error. -/
def entropy (c e : ℝ) : ℝ :=
  q * (s.P.angle.ω * ∑ a, (s.depth a - s.base) * (s.vol a + c)) +
  q * Fintype.card A * e

variable [DecidableEq A] [Fintype J]

def markerCost : ℝ :=
  2 * q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a,
    (s.P.angle.leaf (s.band j)).len * (s.top - s.base)

/-- Reward by supplying fresh jets jointly through `H`. -/
def reward (H : ℝ) : ℝ :=
  q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base)

/-- Cost to raise all fresh jets from rebated to full depth. -/
def padding (H : ℝ) : ℝ :=
  q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.level a j)

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Residue
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open NumberField Cone Filter Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {I J : Sector}
variable {K : Type} [Field K] [NumberField K] {N : ℕ} [NeZero N]

local notation "Res" I:arg => Probe L I (fun _ => ModO K N)
local notation "OVal" W:arg => World.Val W (fun _ => 𝓞 K)

@[expose] def World.HasResidue (W : World L) (P : Res I) (x : OVal W) : Prop :=
  W.Has P (fun i w => modO N (x i w))

@[expose] def Probe.ScalarStable (P : Res I) : Prop :=
  ∀ c : ModO K N, P.pull 0 (fun _ => .mulLeft c) ≤ P

namespace World
variable {P Q : Probe L I (fun _ => ModO K N)} {x y : W.Val (fun _ => 𝓞 K)}

@[simp] theorem hasResidue_zero : W.HasResidue P 0 := by
  change W.Has P (fun _ _ => modO N 0)
  exact has_const ..

end World

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepProtocol
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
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
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

variable [Fintype A] (s : SweepData K q A J) (n : Noise K)

/-- Independent noise on every coordinate. -/
abbrev noise : Env (Fin q × A → n.α) :=
  .pi fun _ => .atom s.P.angle.mid n.α

abbrev Assign := s.P.Assign × (Fin q × A → n.α)

abbrev context : Env (s.Assign n) :=
  s.P.env.prod (s.noise n)

/-- Vector of pure outputs. -/
def output (i : Fin q) (x : s.P.Assign) (a : A) : 𝓞 K :=
  s.P.out a i x

/-- Vector of noisy outputs. -/
def mix (i : Fin q) (y : s.Assign n) : A → 𝓞 K :=
  s.output i y.1 + n.vec i y.2

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)

abbrev OnPacket := Read L (fun _ => s.P.env)

abbrev OnNoise := Read L (fun _ => s.noise n)

abbrev OnBoth := Read L (fun _ => s.context n)

/-- Taps on combinations of pure outputs, at the originally requested depths. -/
def raw : s.OnPacket L :=
  Finset.univ.sup fun a => Finset.univ.sup fun i =>
    Read.tapMod s.P.angle.cut (s.h a) 0 (fun x => (s.B *ᵥ s.output i x) a)

/-- Full tap on packet letters, at base depth. -/
def basal : s.OnPacket L :=
  Read.tap (up s.base) (fun _ => id)

/-- Full tap on noise letters. -/
def noiseTap (d : ℝ) : s.OnNoise n L :=
  Read.tap (up d) (fun _ => id)

/-- Full tap on all letters, at base depth. -/
def jointBasal : s.OnBoth n L :=
  Read.tap (up s.base) (fun _ => id)

/-- Taps on combinations of noisy outputs, at clipped depths. -/
def noisy : s.OnBoth n L :=
  Finset.univ.sup fun i => Finset.univ.sup fun a =>
    Read.tapMod s.P.angle.cut (s.depth a) 0 (fun y => (s.B *ᵥ s.mix n i y) a)

/-- Specification and cost of `noisy`. -/
structure NoiseBound (c e : ℝ) : Prop where
  taps {W : World L} {y : W.Val (fun _ => s.Assign n)} (h : W.Sees (s.noisy n L) y)
      (i : Fin q) (a : A) :
    W.HasTapMod s.P.angle.cut (s.depth a) 0
      (fun k w => (s.B *ᵥ s.mix n i (y k w)) a)
  bound : (s.noisy n L).Bound (s.jointBasal n L) (Asymptotic.const u (s.entropy c e))

/-- Tagging scheme. -/
structure Tags where
  markers : s.OnPacket L
  N : ℕ
  [ne : NeZero N]
  probe : J → ℝ → Probe L s.P.angle.mid (fun _ => ModO K N)

attribute [instance] Tags.ne

variable {s L} (t : s.Tags L)
variable [DecidableEq A] [Fintype J]

abbrev OnAtom (s : SweepData K q A J) (n : Noise K) (L : Series u) :=
  Read L (fun _ => Env.atom s.P.angle.mid n.α)

/-- Single letter of noise observed at base depth. -/
def atomTap (s : SweepData K q A J) (n : Noise K) (L : Series u) : s.OnAtom n L :=
  Read.tap (up s.base) (fun _ => id)

/-- All tags through depth `H` on a single letter. -/
def Tags.single (H : ℝ) (a : A) : s.OnAtom n L :=
  (s.labels a).sup fun j =>
    (t.probe j H).read fun _ z => modO t.N (n.play z)

/-- Requirements on tags.

* Markers cost little over basal.
* Markers supply tags on outputs, for labels active there.
* Tags at full depth are jointly saturated on a fresh noise letter,
  known already at base depth.
* Raising a tag's depth to full costs at most the nominal capacity increment.
* Scalar stability allows working with linear combinations.
-/
structure Tags.Valid (H : ℝ) : Prop where
  markers : t.markers.Bound (s.basal L) (Asymptotic.const u s.markerCost)
  supply {W : World L} {x : W.Val (fun _ => s.P.Assign)} (hx : W.Sees t.markers x)
      {a : A} {j : J} (ha : j ∈ s.labels a)
      {d : ℝ} (hd : d ∈ Set.Icc s.base H) (i : Fin q) :
    W.HasResidue ((t.probe j d).focus s.P.angle.all 0)
      (fun k w => s.output i (x k w) a)
  joint (a : A) :
    (s.atomTap n L ⊔ t.single n H a).cost =
      (s.atomTap n L).cost + Asymptotic.const u
        (s.P.angle.ω * ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base))
  defect (j : J) {d : ℝ} (hd : d ∈ Set.Icc s.base H) :
    (t.probe j H).defect (t.probe j d) ≤
      Asymptotic.const u (s.P.angle.ω * (2 * (s.band j).len * (H - d)))
  ceil (j : J) {d : ℝ} (hd : d ∈ Set.Icc s.base H) :
    t.probe j d ≤ Probe.tap (up d)
  stable (j : J) {d : ℝ} (hd : d ∈ Set.Icc s.base H) :
    (t.probe j d).ScalarStable

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepInstantiate
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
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
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open Sweep OAI.NumberTheory.Transcendence.Arith Filter

variable {g : Rate} {v : FinPlace K}

/-- Tile noise: one residue class mod the square. -/
abbrev tile (v : FinPlace K) : Noise K where
  α := ModO K (v.resPrime.val ^ 2)
  fin := by
    have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
    infer_instance
  play := ModO.rep (RingOfIntegers.basis K)

/-- Containing band. -/
def span (g : Rate) : Band where
  lo := exp (-(g.r 70000))
  hi := exp (g.r 70000)
  pos := exp_pos _
  lt := exp_lt_exp.mpr (neg_lt_self_iff.mpr (g.r_pos _))

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J}

theorem Valid.slot_disjoint (hs : s.Valid g) {j k : J} (hne : j ≠ k)
    (hσ : (s.reb j).slot.σ = (s.reb k).slot.σ) :
    Disjoint ((s.reb j).slot.band : Set ℝ) ((s.reb k).slot.band : Set ℝ) := by
  rw [Set.disjoint_left]
  intro x hj hk
  rcases hs.apart j k hne with h | h | h
  · exact h.2 hσ
  · exact hj.2.not_ge (h.trans hk.1)
  · exact hk.2.not_ge (h.trans hj.1)

theorem Valid.slot_injective (hs : s.Valid g) :
    Function.Injective (fun j => (s.reb j).slot) := by
  intro j k h
  change (s.reb j).slot = (s.reb k).slot at h
  by_contra hne
  have hd := hs.slot_disjoint hne (congrArg Slot.σ h)
  rw [h, Set.disjoint_left] at hd
  exact hd (Band.lo_mem _) (Band.lo_mem _)

def error (s : SweepData K q A J) (g : Rate) (c e : ℝ) : ℝ :=
  g.r (-9_000_000) * (finrank ℚ K * g.r 600000) +
    (g.r 6000 + g.r (-9_000_000)) * c +
    Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) +
    e / s.P.angle.ω

/-- The entropy part of the estimate: noisy taps with acceptable errors. -/
def NoiseEstimate (K : Type) [Field K] [NumberField K] (g : Rate) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (s : SweepData K q A J) (_ : s.Valid g) {v : FinPlace K} (_ : PrimeOK g v)
    {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] (L : Series u),
    ∃ c e : ℝ, 0 ≤ c ∧ s.error g c e ≤ g.r 7500 ∧ s.NoiseBound (tile v) L c e

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Radial
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

lemma Radial.const (a : ℝ) : Radial a (fun _ => a) :=
  ⟨measurable_const, fun _ _ => le_rfl, ⟨a, fun _ _ => le_rfl⟩, Eventually.of_forall (fun _ => rfl)⟩

lemma Window.const (a : ℝ) : Window a (fun _ => a) :=
  ⟨.const _, Eventually.of_forall (fun _ => rfl)⟩

lemma Radial.lower (hf : Radial a f) :
    ∃ l : ℝ, 0 < l ∧ ∀ r, 0 < r → r < l → f r = a := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf.near
  exact ⟨l, hl, fun _ hp hq => h ⟨hp, hq⟩⟩

/-- Stability under any monotone operation. -/
lemma Radial.map₂ (hf : Radial a f) (hg : Radial b g) {φ : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry φ))
    (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Radial (φ a b) (fun r => φ (f r) (g r)) := by
  refine ⟨hm.comp (hf.measurable.prodMk hg.measurable), fun _ hr => h (hf.le hr) (hg.le hr), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.bdd
    obtain ⟨N, hN⟩ := hg.bdd
    exact ⟨_, fun r hr => h (hM r hr) (hN r hr)⟩
  · filter_upwards [hf.near, hg.near] with r he he'
    exact congrArg₂ φ he he'

lemma Window.map₂ (hf : Window a f) (hg : Window b g) {φ : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry φ))
    (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Window (φ a b) (fun r => φ (f r) (g r)) := by
  refine ⟨hf.toRadial.map₂ hg.toRadial hm h, ?_⟩
  filter_upwards [hf.far, hg.far] with r he he'
  exact congrArg₂ φ he he'

lemma Radial.sup₂ (hf : Radial a f) (hg : Radial b g) :
    Radial (max a b) (fun r => max (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.max measurable_snd) max_le_max

lemma Window.sup₂ (hf : Window a f) (hg : Window b g) :
    Window (max a b) (fun r => max (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.max measurable_snd) max_le_max

lemma Window.sup (hf : Window a f) (hg : Window a g) :
    Window a (fun r => max (f r) (g r)) :=
  max_self a ▸ hf.sup₂ hg

lemma Window.inf₂ (hf : Window a f) (hg : Window b g) :
    Window (min a b) (fun r => min (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.min measurable_snd) min_le_min

lemma Window.inf (hf : Window a f) (hg : Window a g) :
    Window a (fun r => min (f r) (g r)) :=
  min_self a ▸ hf.inf₂ hg

lemma Radial.raise (hf : Radial a f) (h : a ≤ b) :
    Radial b (fun r => max b (f r)) := by
  simpa only [max_eq_left h] using (Radial.const b).sup₂ hf

lemma Radial.add (hf : Radial a f) (hg : Radial b g) :
    Radial (a + b) (fun r => f r + g r) :=
  hf.map₂ (φ := (· + ·)) hg (measurable_fst.add measurable_snd) add_le_add

lemma Radial.shift (hf : Radial a f) (t : ℝ) :
    Radial (a + t) (fun r => f r + t) :=
  hf.add (.const _)

lemma Radial.tilt (hf : Radial a f) (ht : 0 ≤ t) :
    Radial a (fun r => max a (f r - t / r)) :=
  hf.of_le (measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id')))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (hf.le hr) (sub_le_self _ (div_nonneg ht hr.le)))

lemma Radial.dilate (hf : Radial a f) (ht : 0 < t) :
    Radial a (fun r => f (t * r)) := by
  refine ⟨hf.measurable.comp (by fun_prop), fun _ hr => hf.le (mul_pos ht hr), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.bdd
    exact ⟨_, fun _ hr => hM _ (mul_pos ht hr)⟩
  · have h : Tendsto (fun r => t * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · apply tendsto_nhdsWithin_of_tendsto_nhds
        simpa only [id_eq, mul_zero] using (@tendsto_id ℝ (𝓝 0)).const_mul t
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos ht hr
    exact h.eventually hf.near

lemma Window.dilate (hf : Window a f) (ht : 0 < t) :
    Window a (fun r => f (t * r)) :=
  ⟨hf.toRadial.dilate ht,
    (tendsto_id.const_mul_atTop ht).eventually hf.far⟩

lemma IsBand.dilate (h : IsBand s) (ht : 0 < t) :
    IsBand ((fun r => t * r) ⁻¹' s) := by
  obtain ⟨l, hl, hls⟩ := h.lower
  obtain ⟨u, hus⟩ := h.upper
  exact ⟨h.measurable.preimage (by fun_prop), ⟨l / t, div_pos hl ht,
    fun _ h => (div_le_iff₀' ht).mpr (hls h)⟩, ⟨u / t, fun _ h => (le_div_iff₀' ht).mpr (hus h)⟩⟩

lemma Window.band (hf : Window a f) : IsBand {r | 0 < r ∧ f r ≠ a} := by
  obtain ⟨l, hl, h⟩ := hf.toRadial.lower
  obtain ⟨u, h'⟩ := eventually_atTop.mp hf.far

  refine ⟨measurableSet_Ioi.inter (measurableSet_eq_fun hf.measurable measurable_const).compl,
    ⟨l, hl, fun r hr => ?_⟩, ⟨u, fun r hr => ?_⟩⟩
  · exact mem_Ici.mpr <| le_of_not_gt fun hr' => hr.2 (h r hr.1 hr')
  · exact mem_Iic.mpr <| le_of_not_gt fun hr' => hr.2 (h' r hr'.le)

lemma Radial.integrable_of_support (hf : Radial a f) {μ : Measure ℝ}
    (hp : ∀ᵐ r ∂μ, 0 < r) (hs : MeasurableSet s) (hμ : μ s < ∞)
    (hout : ∀ r, 0 < r → r ∉ s → f r = a) :
    Integrable (fun r => f r - a) μ := by
  obtain ⟨M, hM⟩ := hf.bdd
  have hint : Integrable (s.indicator (fun _ => M - a)) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hμ.ne)
  apply hint.mono' (hf.measurable.sub measurable_const).aestronglyMeasurable
  filter_upwards [hp] with r hr
  rw [Pi.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hf.le hr))]
  by_cases h : r ∈ s
  · rw [indicator_of_mem h]
    exact sub_le_sub_right (hM r hr) a
  · rw [indicator_of_notMem h, hout r hr h, sub_self]

lemma Window.logIntegrable (hf : Window a f) :
    Integrable (fun r => f r - a) logHaar :=
  hf.toRadial.integrable_of_support logHaar_ae_pos hf.band.measurable hf.band.mass_lt_top
    fun _ hr hlo => by_contra fun hh => hlo ⟨hr, hh⟩

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Pack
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

namespace Probe

variable [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
variable (P Q : ∀ i, Probe (L i) I (X i))

def pack (P : ∀ i, Probe (L i) I (X i)) :
    Probe (Series.pack u L) I (fun z => X z.1 z.2) :=
  Internal.Probe.pack u P

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Covers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open Set

variable {q a : ℝ} {s s' : Set ℝ}

lemma Covers.dilate (h : Covers q s) (ha : 0 < a) :
    Covers q ((fun r => a * r) ⁻¹' s) := fun r hr =>
  (h (a * r) (mul_pos ha hr)).imp fun _ h => mem_preimage.mpr (mul_left_comm a _ r ▸ h)

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Energy
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open Cone

/-- If two momenta in sectors `I` and `J` sum to one in `K`, the output
energy is at most the sum of input energies.

We include zero radii (zero energy); slope sectors are closed. -/
def EnergyLe (I J K : Sector) (f g h : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ K, ∀ r₁ r₂ r : ℝ,
    0 ≤ r₁ → 0 ≤ r₂ → 0 < r → r₁ + r₂ = r → r₁ * x + r₂ * y = r * z →
      r * h r ≤ r₁ * f r₁ + r₂ * g r₂

variable {I J K : Sector} {f g h f' g' h' : ℝ → ℝ}

lemma EnergyLe.dilate (e : EnergyLe I J K f g h) {t : ℝ} (ht : 0 < t) :
    EnergyLe I J K (fun r => f (t * r)) (fun r => g (t * r)) (fun r => h (t * r)) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  apply e x hx y hy z hz _ _ _ (mul_nonneg ht.le h₁) (mul_nonneg ht.le h₂) (mul_pos ht hr)
  · rw [← mul_add, hadd]
  · rw [mul_assoc, mul_assoc, mul_assoc, ← mul_add, hs]

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Raster
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Profile Cone ProbeCalculus MeasureTheory Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

/-- Weighted Bose measure, the sum over coordinates with individual frequency
scalings. -/
@[expose] def μShape (I : Sector) (S : Shape) (b : ℝ) : Measure ℝ :=
  Measure.sum (fun d => L.μ I (b / S.w d))

@[simp] lemma μShape_id (I : Sector) (b : ℝ) :
    L.μShape I .id b = L.μ I b := by
  simp [μShape, Shape.id]

abbrev Screen (I : Sector) (S : Shape) : Type 1 :=
  Probe L.series I (fun i => S.X (L.R i))

abbrev Raster : Type 1 :=
  ∀ (I : Sector) (S : Shape), ℝ → (ℝ → ℝ) → L.Screen I S

/-- Defining relations for interpreting profiles, before zoom.
Here frequency is physical (vertical); no rescaling yet. -/
structure RasterLaws (W : L.Raster) : Prop where
  const {I S a} : W I S a (fun _ => a) = Probe.tap (up a)
  hinge {I S a b} {s : ℝ} (hs : 0 < s) :
    W I S a (fun r => max a (b - s / r)) = L.query I S (up a) (up b) s
  defect {I S a f g} (hf : Radial a f) (hg : Radial a g) :
    (W I S a f).defect (W I S a g) =
      Asymptotic.const (U B) (∫ r, max (f r - g r) 0 ∂L.μShape I S 1)
  tilt {I S a b f} (hf : Radial a f) (hab : a ≤ b)
    {c : B} {k : ℝ} (hc : c ∈ L.O) (hk : L.av c = Real.exp (-k)) :
      (W I S a f).pull (up b) (fun i => S.scale (L.red i c)) =
        W I S b (fun r => max b (f r - k / r))
  res {I J : Sector} {S a f} (hf : Radial a f) (h : J ≤ I) :
    (W I S a f).res J = W J S a f
  shift {I S a f} (hf : Radial a f) (t : ℝ) :
    (W I S a f).shift (up t) = W I S (a + t) (fun r => f r + t)

theorem raster_nonempty : Nonempty L.Raster :=
  ⟨fun _ _ a _ => Probe.tap (up a)⟩

/-- Radial profile probes, chosen to satisfy the laws if possible. -/
def raster : L.Raster :=
  haveI := L.raster_nonempty
  Classical.epsilon L.RasterLaws

end OAI.NumberTheory.Beal.LocalModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology

namespace OAI.NumberTheory.Beal

variable {K : Type} [Field K] [NumberField K]

/-- A zoom lab with limiting temperature `κ`. -/
structure ScaledModel (v : FinPlace K) (κ : ℝ) where
  /-- Arena field at each zoom index -/
  B : Type
  [field : Field B]
  [charZero : CharZero B]
  emb : K →+* B
  I : Type
  /-- Outer (zoom) ultrafilter -/
  u : Ultrafilter I
  lab : I → LocalModel B v.resPrime
  b : I → ℝ
  b_pos : ∀ i, 0 < b i
  t : I → ℝ
  t_pos : ∀ i, 0 < t i
  tendsto_b : Tendsto b u atTop
  tendsto_bt : Tendsto (fun i => b i * t i) u (𝓝 κ)
  bt_eq (hκ : 0 < κ) (i : I) : b i * t i = κ
  av_emb (i : I) (x : K) : (lab i).av (emb x) = v.abv x ^ t i
  emb_mem (x : 𝓞 K) (i : I) (j : LocalModel.ι B) : emb x ∈ (lab i).S j

attribute [instance] ScaledModel.field ScaledModel.charZero

namespace ScaledModel

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

/-- Total index type -/
abbrev ι := L.I × LocalModel.ι L.B

/-- Both ultrafilters in succession -/
abbrev U : Ultrafilter L.ι := tensor L.u (LocalModel.U L.B)

theorem eventually_iff {P : L.ι → Prop} :
    (∀ᶠ j in L.U, P j) ↔ ∀ᶠ i in L.u, ∀ᶠ k in LocalModel.U L.B, P (i,k) := Iff.rfl

theorem eventually_fst {P : L.I → Prop} :
    (∀ᶠ j in L.U.toFilter, P j.1) ↔ (∀ᶠ i in L.u, P i) := by
  rw [L.eventually_iff]
  simp

theorem tendsto_fst : Tendsto Prod.fst L.U.toFilter L.u.toFilter :=
  fun _ => L.eventually_fst.mpr

/-- The integer part of the scale tends to infinity along the total ultrafilter. -/
instance countablyIncomplete : Fact (¬ CountableInterFilter L.U.toFilter) :=
  ⟨(OAI.SetTheory.not_countableInterFilter_iff_exists_tendsto_atTop L.U).mpr
    ⟨_, tendsto_nat_floor_atTop.comp (L.tendsto_b.comp L.tendsto_fst)⟩⟩

variable (j : L.ι)

/-- Stage finite ring -/
abbrev R := (L.lab j.1).R j.2

abbrev red : L.B → L.R j := (L.lab j.1).red j.2

/-- Global integers embedded at each stage -/
def glob : 𝓞 K →+* L.R j :=
  ((L.lab j.1).π j.2).comp <|
    (L.emb.comp (algebraMap _ _)).codRestrict _ fun x => L.emb_mem x _ _

@[simp] theorem red_emb (x : 𝓞 K) : L.red j (L.emb x) = L.glob j x :=
  (L.lab _).red_of_mem (L.emb_mem x _ _)

end ScaledModel
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_Series
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel

variable {K : Type} [Field K] [NumberField K] {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ : ℝ}

/-- Total series for the probe calculus in a zoom lab. -/
abbrev series (Z : ScaledModel v κ) : ProbeCalculus.Series Z.U :=
  ⟨fun j => (Z.lab j.1).toPriceAt.lab⟩

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Definitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)

/-- Radial profile probe (for `Radial a f`). Includes windows and profiles with tails. -/
def win (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Probe Z.series I (fun j => S.X (Z.R j)) :=
  Probe.pack Z.u (fun i => (Z.lab i).raster I S a (fun r => f (Z.b i * r)))

/-- Radial profile on a subsector, just floor elsewhere. -/
@[expose] def view (c : Cut) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Probe Z.series c.I (fun j => S.X (Z.R j)) :=
  (Z.win c.J S a f).focus _ (up a)

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_ProfileRealization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

/-- The value `x` realizes profile `f` in world `W` across cut `c` at floor zero.
It is typed on the input sector and admits a tap at zero. -/
structure RealizesProfile (W : World L.series) (c : Cut) (f : ℝ → ℝ)
    (x : W.Val (fun _ => 𝓞 K)) : Prop where
  typed : W.Typed c.I x
  floor : W.At 0 x
  has : W.Has (L.view c Shape.id 0 f) (fun j ω => L.glob j (x j ω))

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Read
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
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

/-- Top correction before division by frequency. -/
def Win.slope (w : Win K A) (v : FinPlace K) (κ : ℝ) : ℝ :=
  κ * (- Real.log (v.abv w.d))

@[simp] theorem Win.slope_zero (w : Win K A) : w.slope v 0 = 0 := by simp [slope]

@[simp] theorem Win.slope_one {w : Win K A} (h : w.d = 1) : w.slope v κ = 0 := by
  simp [slope, h]

variable [Finite X] [Nonempty X]

def Tap.read (t : Tap K A) (h : ℝ) : Read L.series (fun _ => A) :=
  .tapMod t.cut h t.m t.x

/-- Ask with slope `s`, i.e. top `h+s/r` at frequency `r`, clipped at zero.
No other correction; does *not* use the denominator. -/
def Win.read (w : Win K A) (D : Band) (h s : ℝ) : Read L.series (fun _ => A) :=
  (L.view w.cut Shape.id 0 (D.lid 0 h s)).read (fun j x => L.glob j (w.x x))

@[simp] def Cmd.read : Cmd K A → ℝ → Read L.series (fun _ => A)
  | .tap t, h => t.read L h
  | .win w D, h => w.read L D h (w.slope v κ)

def Test.read (t : Test K A) : Read L.series (fun _ => A) :=
  (t.map (fun ch => ch.1.read L ch.2)).sup

namespace Test

@[simp] theorem read_zero : read L (0 : Test K A) = ⊥ := by simp [read]

@[simp] theorem read_add (t t' : Test K A) : read L (t+t') = t.read L ⊔ t'.read L := by
  simp [read, Multiset.sup_add]

@[simp] theorem read_run (c : Cmd K A) (h : ℝ) : (run c h).read L = c.read L h := by
  simp [read, run]

@[simp] theorem read_sum {ι : Type*} (s : Finset ι) (t : ι → Test K A) :
    read L (∑ i ∈ s, t i) = s.sup (fun i => (t i).read L) := by
  classical
  induction s using Finset.induction_on <;> simp_all

end Test
end WindowPrice

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepReduction
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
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
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open WindowPrice Sweep OAI.NumberTheory.Transcendence.Arith Filter
open scoped Topology

variable {g : Rate} {v : FinPlace K}

/-- The rebate part of the estimate: saturated tags and affordable
markers supplying them. -/
@[expose] def TagEstimate (K : Type) [Field K] [NumberField K] (g : Rate) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (s : SweepData K q A J) (_ : s.Valid g) {v : FinPlace K}
    (_ : PrimeOK g v) (_ : v.abv (discr K) = 1)
    {κ : ℝ} (_ : 0 < κ) (L : ScaledModel v κ),
    ∃ t : s.Tags L.series,
      t.Valid (tile v) (g.r 12000) ∧
      t.markers = (s.P.markers s.slots s.top).read L

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TaperAuxPlace
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete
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

structure Aux (s : Input K) (v : FinPlace K) (y : Fin 2) : Prop where
  unram : v.abv (discr K) = 1
  simple : s.band.hi ≤ v.resPrime.val * s.band.lo
  large : s.band.hi ≤ Real.log v.resPrime.val
  unit : v.abv (s.x y) = 1

end OAI.NumberTheory.Beal.Calibration.Taper
end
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

/-- Depth received in output first jet. -/
def top₁ (a : Angle) (H : ℝ) (i : Fin q) : ℝ :=
  (1-a.η) / 2 * (H + ramp H i)

/-- Depth received in output second jet. -/
def top₂ (a : Angle) (H : ℝ) (i : Fin q) : ℝ :=
  (1-a.η) / 2 * ramp H i

/-- Two-leaf charge at batch index i. -/
def charge (a : Angle) (D : Band) (e H M : ℝ) (i : Fin q) : ℝ :=
  e * 2 * (a.leaf D).len * max (ramp H i - M) 0

/-- Two-jet rebate at index i (conservatively: subtract both layer capacities
through depth d, even if reporting a negative rebate). -/
def rebate (a : Angle) (D : Band) (e H d : ℝ) (i : Fin q) : ℝ :=
  e * D.len * (top₁ a H i + top₂ a H i - 2 * d)

/-- Error bound for taper account. -/
def waste (a : Angle) (D : Band) (e H M : ℝ) (q : ℕ) : ℝ :=
  e * (D.len * (H / q / 2 + M^2 / H + 2 * a.η * H) + 6 * a.η * H)

end OAI.NumberTheory.Beal.Calibration.Taper
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Frobenius
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

open NumberField OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Beal

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/-- Choice of arithmetic Frobenius (arbitrary if there is none). -/
def frob : Gal(K/ℚ) := Classical.epsilon fun σ =>
  ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_JetLaws
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Filter Profile
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}

/-! ### Marker propagation -/

/-- Syntactic supply of two jet layers on the slot's band, through
height `t` from floor zero, across sector `cut.J`. Slot action:
reads `s.σ⁻¹ • x`. -/
inductive ScaledModel.Feeds (L : ScaledModel v κ) (W : World L.series)
    : Cut → Slot K → ℝ → W.Val (fun _ => 𝓞 K) → Prop where
  | exact {c s t x} : W.HasTapMod c t 0 x → L.Feeds W c s t x
  | add {c s t x y} : L.Feeds W c s t x → L.Feeds W c s t y → L.Feeds W c s t (x + y)
  | smul {c s t x} : L.Feeds W c s t x → ∀ a : 𝓞 K, L.Feeds W c s t (a • x)
  | mul {a : Angle} {s : Slot K} {t h} {x y : W.Val (fun _ => 𝓞 K)}
      (le : 4*t ≤ h)
      (hx : L.RealizesProfile W (.full a.left) ((a.leaf s.band).up 0 h) (s.σ⁻¹ • x))
      (hy : L.RealizesProfile W (.full a.right) ((a.leaf s.band).up 0 h) (s.σ⁻¹ • y)) :
      L.Feeds W a.cut s t (x * y)

/-! ### Unramified taper -/

namespace ScaledModel

/-- One low-energy band, a one-layer and two-layer jet at given
heights jointly. On bringing the floor up to d, we can still count
all the capacities above d in every slot simultaneously. -/
structure TaperPack (L : ScaledModel v κ) (a : Angle) (D : Band)
    (H : ℝ) (N : ℕ) [NeZero N] where
  /-- First height: one layer. Second height: both layers. -/
  jet : Gal(K/ℚ) → ℝ → ℝ → Probe L.series a.mid (fun _ => ModO K N)
  floor τ {t u} : 0 ≤ u → u ≤ t → t ≤ H → Probe.tap 0 ≤ jet τ t u
  ceil τ {t u} : 0 ≤ u → u ≤ t → t ≤ H → jet τ t u ≤ Probe.tap (up t)
  stable τ {t u} (c : ModO K N) : 0 ≤ u → u ≤ t → t ≤ H →
    (jet τ t u).pull 0 (fun _ => .mulLeft c) ≤ jet τ t u
  unit τ {t u} (c : 𝓞 K) : v.abv (τ⁻¹ (c:K)) = 1 → 0 ≤ u → u ≤ t → t ≤ H →
    (jet τ t u).pull 0 (fun _ => .mulLeft (modO N c)) = jet τ t u
  supply {W : World L.series} τ {t u l r} (c : 𝓞 K)
      {x y : W.Val (fun _ => 𝓞 K)} :
    L.RealizesProfile W (.full a.left) ((a.leaf D).up 0 l) (τ⁻¹ • x) →
    L.RealizesProfile W (.full a.right) ((a.leaf D).up 0 r) (τ⁻¹ • y) →
    0 ≤ u → u ≤ t → t ≤ H →
    0 ≤ l → 0 ≤ r →
    ((t ≤ (1-a.η)/2 * (l+r) ∧ u ≤ (1-a.η)/2 * min l r) ∨
      ((v.resPrime.val : 𝓞 K) ∣ c ∧ u ≤ (1-a.η)/2 * (l+r))) →
    W.Has ((jet τ t u).focus a.all 0) (fun i w => modO N (c * (x i w * y i w)))
  joint {s : Finset Gal(K/ℚ)} (hne : s.Nonempty)
      (t u : Gal(K/ℚ) → ℝ) {d : ℝ} :
    (∀ τ ∈ s, 0 ≤ u τ ∧ u τ ≤ t τ ∧ t τ ≤ H) →
    0 ≤ d →
    (s.sup' hne (fun τ => jet τ (t τ) (u τ))).defect (Probe.tap (up d)) =
      Asymptotic.const L.U (a.ω * D.len *
        ∑ τ ∈ s, (max (t τ - d) 0 + max (u τ - d) 0))

/-! ### Unramified dither during sweeps -/

abbrev sweepTile (v : FinPlace K) := ModO K (v.resPrime.val ^ 2)

/-- Several possibly high-energy slots. The precision is no longer
fixed in advance; we get saturation on *any* lift of a fresh tile. -/
structure SweepPack (L : ScaledModel v κ) (c : Cut) (P : Band) (H : ℝ) where
  N : ℕ
  [ne : NeZero N]
  jet : Slot K → ℝ → Probe L.series c.J (fun _ => ModO K N)
  floor s {t} : s.band ≤ P → 0 ≤ t → t ≤ H → Probe.tap 0 ≤ jet s t
  ceil s {t} : s.band ≤ P → 0 ≤ t → t ≤ H → jet s t ≤ Probe.tap (up t)
  stable s {t} (a : ModO K N) : s.band ≤ P → 0 ≤ t → t ≤ H →
    (jet s t).pull 0 (fun _ => .mulLeft a) ≤ jet s t
  supply {W : World L.series} s {t} {x : W.Val (fun _ => 𝓞 K)} :
    L.Feeds W c s t x →
    s.band ≤ P → 0 ≤ t → t ≤ H →
    W.Has ((jet s t).focus c.I 0) (fun i w => modO N (x i w))
  defect s {t u} : s.band ≤ P → 0 ≤ u → u ≤ t → t ≤ H →
    (jet s t).defect (jet s u) = Asymptotic.const L.U (c.J.mass * 2 * s.band.len * (t-u))
  joint {s : Finset (Slot K)} {h} (y : sweepTile v → 𝓞 K)
      (lift : ∀ x, modO _ (y x) = x) :
    (∀ i ∈ s, i.band ≤ P) →
    (s : Set (Slot K)).Pairwise (fun i j => i.σ = j.σ →
      Disjoint (i.band : Set ℝ) (j.band : Set ℝ)) →
    0 ≤ h → h ≤ H →
    let tap : Read L.series (fun _ => Env.atom c.J (sweepTile v)) := Read.tap (up h) (fun _ => id)
    (tap ⊔ s.sup (fun i => (jet i H).read (fun _ x => modO N (y x)))).cost =
      tap.cost + Asymptotic.const L.U (c.J.mass * 2 * (∑ i ∈ s, i.band.len) * (H-h))

attribute [instance] SweepPack.ne

/-! ### Portal -/

abbrev overlapCoords (s : Spectral.Input K) := s.Rows ⊕ Fin 2

/-- Ordinary markers (one leaf family) and capacity accounting
for self-overlap among all slots simultaneously. -/
structure LeafPack (L : ScaledModel v κ) (hk : 0 < κ) (s : Spectral.Input K)
    (I : Sector) (t loss : ℝ) where
  N : ℕ
  [ne : NeZero N]
  probe : Probe L.series I (fun _ => s.Rows → ModO K N)
  floor : Probe.tap 0 ≤ probe
  cap : probe.cap 0 = Asymptotic.const L.U (I.mass *
    (Module.finrank ℚ K * s.band.len * t - 2 * loss))
  supply {W : World L.series} (x : s.Rows → W.Val (fun _ => 𝓞 K))
      (htyped : ∀ i, W.Typed I (x i)) (hfloor : ∀ i, W.At 0 (x i))
      (hp : W.Has probe (fun i w j => modO N (x j i w))) (τ : Gal(K/ℚ)) :
    L.RealizesProfile W (.full I) ((s.band.scale (κ/2) (by positivity)).up 0 t) (τ⁻¹ • x (s.slot τ))

attribute [instance] LeafPack.ne

/-- Overlap between the jet supplied by leaf markers, and flag basis taps. -/
structure FlagOverlap (L : ScaledModel v κ) (hk : 0 < κ) (s : Spectral.Input K)
    (c : Cut) (d U₀ U loss : ℝ) (N : ℕ) [NeZero N] where
  probe : Probe L.series c.J (fun _ => overlapCoords s → ModO K N)
  floor : Probe.tap (up d) ≤ probe
  ceil : probe ≤ Probe.tap (up (d + U))
  le_cap : Asymptotic.const L.U (c.J.mass *
    (Module.finrank ℚ K * (2 * s.band.len * U₀ + (s.flag v).psi s.band +
        2 * s.band.width * s.δ v) -
      2 * s.band.width * Real.log (v.abv (discr K)) -
      4 * loss)) ≤ probe.cap (up d)
  by_marker {W : World L.series} (x : overlapCoords s → W.Val (fun _ => 𝓞 K))
      (basal : ∀ i, W.HasTapMod c d 0 (x i))
      (feed : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (d+U) (x (.inl (s.slot τ)))) :
    W.Has (probe.focus c.I 0) (fun i w j => modO N (x j i w))
  by_taps {W : World L.series} (x : overlapCoords s → W.Val (fun _ => 𝓞 K))
      (basal : ∀ i, W.HasTapMod c d 0 (x i))
      (cipher : ∀ i, W.HasTapMod c (d+U) 0 (x (.inl i) - ∑ j, s.L i j • x (.inr j)))
      (alpha : W.HasTapMod c (d+(U₀ + (s.flag v).w/2)) 0
        (∑ j, (s.flag v).α j • x (.inr j)))
      (beta : W.HasTapMod c (d+(U₀ - (s.flag v).w/2)) 0
        (∑ j, (s.flag v).β j • x (.inr j))) :
    W.Has (probe.focus c.I 0) (fun i w j => modO N (x j i w))

end ScaledModel

variable [IsGalois ℚ K]

/-! ### Interface -/

class JetAPI (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Prop where
  taper {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      (a : Angle) (D : Band) (simple : D.hi ≤ v.resPrime.val * D.lo)
      (H : ℝ) (pos : 0 < H) (low : H * D.hi ≤ κ * Real.log v.resPrime.val)
      (N : ℕ) [NeZero N] (dvd : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack a D H N)
  sweep {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      (c : Cut) (P : Band) (simple : P.hi ≤ v.resPrime.val * P.lo)
      (H : ℝ) (pos : 0 < H) :
    Nonempty (L.SweepPack c P H)
  flagOverlap (s : Spectral.Input K) (v : FinPlace K)
      (U₀ : ℝ) (h : (s.flag v).w/2 ≤ U₀) :
    ∃ loss : ℝ, 0 ≤ loss ∧
    (∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.LeafPack hk s I t loss)) ∧
    (∀ᶠ U in atTop, ∃ q : ℕ, 0 < q ∧
      ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
        (N : ℕ) [NeZero N] (_ : q ∣ N) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
        Nonempty (L.FlagOverlap hk s c d U₀ U loss N))
  /-- Frobenius shift of ordinary windows at low energy. -/
  realizesProfile_frob {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      {g : ℝ → ℝ} (hg : Window 0 g)
      (low : ∀ r, 0 < r → r * g r ≤ κ * Real.log v.resPrime.val)
      {W : World L.series} {c : Cut} {x : W.Val (fun _ => 𝓞 K)} :
    L.RealizesProfile W c (fun r => g (v.resPrime.val * r)) x →
    L.RealizesProfile W c g (frob v • x)
  /-- Frobenius shift of marker supplies: twice the energy budget. -/
  feeds_frob {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      {g : ℝ → ℝ} (hg : Window 0 g)
      {s : Slot K} {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
      (low : ∀ r, 0 < r → r * (g r - a) ≤ κ * (2 * Real.log v.resPrime.val))
      (le : ∀ r, 0 < r → g (v.resPrime.val * r) ≤ s.band.up a t r)
      {W : World L.series} {c : Cut} {x : W.Val (fun _ => 𝓞 K)} :
    L.Feeds W c s t x → W.HasTapMod c a 0 x →
    L.RealizesProfile W c g (frob v • s.σ⁻¹ • x)
  /-- Saturation of ordinary windows on conjugates. -/
  covers {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      {ι : Type} [Finite ι] {D : ι → Band} {t : ℝ} (ht : 0 ≤ t)
      (cover : ∀ r : ℝ, 0 < r → ∃ (i : ι) (n : ℤ), (v.resPrime.val : ℝ)^n * r ∈ D i)
      (low : ∀ i, t * (D i).hi ≤ κ * Real.log v.resPrime.val)
      {W : World L.series} {I : Sector} {x : W.Val (fun _ => 𝓞 K)} :
    (∀ (σ : Gal(K/ℚ)) i, L.RealizesProfile W (.full I) ((D i).up 0 t) (σ • x)) →
    W.At (up t) (fun i w => modO v.resPrime.val (x i w))

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TaperCrop
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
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

open ProbeCalculus Cone

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {q : ℕ} {a : Angle} {D : Band} {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack a D H N)

/-- The taper jet in slot τ at batch coordinate i. -/
def piece (i : Fin q) (τ : Gal(K/ℚ)) := J.jet τ (top₁ a H i) (top₂ a H i)

/-- Combine all slots and add floor d. -/
def crop (i : Fin q) (d : ℝ) :=
  (Finset.univ.sup' Finset.univ_nonempty (piece J i)) ⊔ Probe.tap (up d)

end OAI.NumberTheory.Beal.Calibration.Taper
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TaperDefinitions
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal.Calibration
open Spectral WindowPrice NumberField Filter
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K]

/-- Marker-attachment inequality. Here the unmarked+reserve test and the marked test
both keep any *old* markers; only today's markers are toggled. -/
def Taper (s : Input K)
    (cost : ∀ {X : Type} [Finite X] [Nonempty X] {e : Cone.Env X}, Test K e → ℝ) : Prop :=
  ∃ m : ℕ, m ≠ 0 ∧
  ∀ᶠ g : Rate in atTop, ∀ D : ℕ, D ≠ 0 → m ∣ D →
    ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A] (S : State s q A)
      {ε U t : ℝ}, ε ≤ 1 → S.Regular g ε →
      (∃ n : ℕ, (D : 𝓞 K) ∣ S.P.stage.δ ^ n) →
      0 ≤ t → t ≤ U → U ≤ g.r 12000 →
      let a := Act.pure s U t
      let H := g.r 500000
      cost (S.oldMarks + S.taps a + S.reserve a (D^2) H) / S.denom
        - S.resCost a (D^2) H
        + (2:ℝ) * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t)
        - g.r (-10000)
      ≤ cost (S.marks + S.taps a) / S.denom

-- q852 port: named copy of Lean's auxiliary `Taper._proof_3` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.Taper.q852aux_3 :
    ∀ {K : Type} [inst : Field.{0} K] [inst_1 : @NumberField.{0} K inst]
      (s : @OAI.NumberTheory.Beal.Spectral.Input K inst inst_1) {A : Type} [Fintype.{0} A],
      Finite.{1}
        (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `Taper._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.Taper.q852aux_2 :
    ∀ {K : Type} [inst : Field.{0} K] [inst_1 : @NumberField.{0} K inst]
      (s : @OAI.NumberTheory.Beal.Spectral.Input K inst inst_1) {q : Nat} {A : Type}
      (S : @OAI.NumberTheory.Beal.Calibration.State K inst inst_1 s q A),
      Nonempty.{1}
        ((a :
            Prod.{0, 0} A
              (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s))) →
          Bool →
            @OAI.NumberTheory.Beal.Leaf.α K inst q
              (@OAI.NumberTheory.Beal.Packet.leaf K inst q
                (Prod.{0, 0} A
                  (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s)))
                (@OAI.NumberTheory.Beal.Calibration.State.P K inst inst_1 s q A S) a)) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `Taper._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.Taper.q852aux_1 :
    ∀ {K : Type} [inst : Field.{0} K] [inst_1 : @NumberField.{0} K inst]
      (s : @OAI.NumberTheory.Beal.Spectral.Input K inst inst_1) {q : Nat} {A : Type} [Fintype.{0} A]
      (S : @OAI.NumberTheory.Beal.Calibration.State K inst inst_1 s q A),
      Finite.{1}
        ((a :
            Prod.{0, 0} A
              (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s))) →
          Bool →
            @OAI.NumberTheory.Beal.Leaf.α K inst q
              (@OAI.NumberTheory.Beal.Packet.leaf K inst q
                (Prod.{0, 0} A
                  (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s)))
                (@OAI.NumberTheory.Beal.Calibration.State.P K inst inst_1 s q A S) a)) := by
  intros; first | exact inferInstance | exact le_rfl

end OAI.NumberTheory.Beal.Calibration
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_Val
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith NumberField Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)

/-- Zoomed valuation of a sequence lifted from the labs (depending on outer index). -/
def Val (x : ∀ j, Z.R j) (d : ℝ) : Prop :=
  ∃ c : Z.I → Z.B,
    (∀ᶠ i in Z.u, c i ∈ (Z.lab i).O ∧ c i ≠ 0) ∧
    (∀ᶠ j in Z.U, Z.red j (c j.1) = x j) ∧
    Tendsto (fun i => Z.b i * (- Real.log ((Z.lab i).av (c i)))) Z.u (𝓝 d)

lemma val_glob {a : 𝓞 K} (ha : a ≠ 0) :
    Z.Val (fun j => Z.glob j a) (κ * (- Real.log (v.abv a))) := by
  have ha' : (a : K) ≠ 0 := by simpa
  refine ⟨fun _ => Z.emb a, Eventually.of_forall fun i => ?_,
    Eventually.of_forall fun j => Z.red_emb j a, ?_⟩
  · obtain ⟨k, _⟩ := (LocalModel.U Z.B).toFilter.nonempty_of_mem univ_mem
    exact ⟨(Z.lab i).S_le_O k (Z.emb_mem a i k), (map_ne_zero _).mpr ha'⟩
  · apply (Z.tendsto_bt.mul_const _).congr
    intro i
    rw [Z.av_emb, Real.log_rpow (v.abv.pos ha'), mul_assoc, mul_neg]

lemma val_p : Z.Val (fun _ => v.resPrime.val) (κ * Real.log v.resPrime.val) := by
  simpa [v.abv_resPrime] using Z.val_glob
    (Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero)

lemma val_one : Z.Val (fun _ => 1) 0 := by simpa using Z.val_glob one_ne_zero

variable {Z} {x y : ∀ j, Z.R j} {d e : ℝ}

lemma Val.nonneg (hx : Z.Val x d) : 0 ≤ d := by
  obtain ⟨c, hc, _, ht⟩ := hx
  exact ge_of_tendsto ht (hc.mono fun i hi => mul_nonneg (Z.b_pos i).le <|
    neg_nonneg.mpr <| Real.log_nonpos ((Z.lab i).av.nonneg _) ((Z.lab i).av_le_one hi.1))

lemma Val.mul (hx : Z.Val x d) (hy : Z.Val y e) :
    Z.Val (fun j => x j * y j) (d + e) := by
  obtain ⟨a, ha, hx, ht⟩ := hx
  obtain ⟨b, hb, hy, ht'⟩ := hy
  refine ⟨fun i => a i * b i, ?_, ?_, ?_⟩
  · filter_upwards [ha, hb] with i ha hb
    exact ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
  · rw [Z.eventually_iff] at hx hy ⊢
    filter_upwards [ha, hb, hx, hy] with i ha hb hx hy
    filter_upwards [hx, hy, (Z.lab i).eventually_mem_S ha.1, (Z.lab i).eventually_mem_S hb.1]
      with j hx hy ha hb
    rw [← hx, ← hy]
    exact (Z.lab i).red_mul ha hb
  · apply (ht.add ht').congr'
    filter_upwards [ha, hb] with i ha hb
    rw [map_mul, Real.log_mul ((Z.lab i).av.pos ha.2).ne' ((Z.lab i).av.pos hb.2).ne',
      neg_add, mul_add]

lemma Val.pow (hx : Z.Val x d) (n : ℕ) :
    Z.Val (fun j => x j ^ n) (n * d) := by
  induction n with
  | zero => simpa using Z.val_one
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul hx

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Rules
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)

class WindowLaws : Prop where
  win_const {I S a} : Z.win I S a (fun _ => a) = Probe.tap (up a)

  win_mono_ae {I S a b f g} (hf : Radial a f) (hg : Radial b g)
    (hab : a ≤ b) (h : ∀ᵐ r ∂logHaar, f r ≤ g r) :
      Z.win I S a f ≤ Z.win I S b g

  win_sup {I S a f g} (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊔ Z.win I S a g = Z.win I S a (fun r => max (f r) (g r))

  win_inf {I S a f g} (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊓ Z.win I S a g = Z.win I S a (fun r => min (f r) (g r))

  win_raise {I S a b f} (hf : Radial a f) (hab : a ≤ b) :
    Z.win I S a f ⊔ Probe.tap (up b) = Z.win I S b (fun r => max b (f r))

  win_res {I J : Sector} {S a f} (hf : Radial a f) (h : J ≤ I) :
    (Z.win I S a f).res J = Z.win J S a f

  win_shift {I S a f} (hf : Radial a f) (t : ℝ) :
    (Z.win I S a f).shift (up t) = Z.win I S (a + t) (fun r => f r + t)

  win_len_sub {I : Sector} {S : Shape} {a f g} (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => f r - g r) logHaar) :
      (Z.win I S a f).len - (Z.win I S a g).len =
        Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - g r ∂logHaar)

  win_cap_μ {I S a f} (hf : Radial a f) :
    (Z.win I S a f).cap (up a) =
      Asymptotic.mk Z.U (fun j => ∫ r, f r - a ∂(Z.lab j.1).μShape I S (Z.b j.1))

  win_hinge {I S a b} {s : ℝ} (hs : 0 < s) :
    Z.win I S a (fun r => max a (b - s / r)) =
      Probe.pack Z.u (fun i => (Z.lab i).query I S (up a) (up b) (s / Z.b i))

  win_pull_scale {I S a f} (hf : Radial a f) {c d} (hc : Z.Val c d) :
    (Z.win I S a f).pull (up a) (fun j => S.scale (c j)) =
      Z.win I S a (fun r => max a (f r - d / r))

  win_pull_unary_le {I S T m n a f} (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) :
      (Z.win I T a f).pull (up a) (fun _ => g.f) ≤
        Z.win I S a (fun r => f ((n : ℝ) / m * r))

  win_pull_unary {I S T m n a f} (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) (hg : g.Reflects) :
      (Z.win I T a f).pull (up a) (fun _ => g.f) =
        Z.win I S a (fun r => f ((n : ℝ) / m * r))

  /-- Plugging a constant coefficient (may vary with the index) into a bilinear operation. -/
  win_pull_bilin_le {I S T V a f} (hf : Radial a f) (g : Shape.Bilin S T V)
    (c : ∀ j, S.X (Z.R j)) :
      (Z.win I V a f).pull (up a) (fun j => g.f (c j)) ≤ Z.win I T a f

  /-- Profile product rule. -/
  has_view_bilin_mixed {I J : Sector} {c : Cut} {S T V : Shape} {u v' a f g h}
    (hf : Radial u f) (hg : Radial v' g) (hh : Radial a h) (hu : a ≤ u) (hv : a ≤ v')
    (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    (β : Shape.Bilin S T V) {W : World Z.series}
    {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S u f) x) (hy : W.Has (Z.win J T v' g) y) :
      W.Has (Z.view c V a h) (fun j ω => β.f (x j ω) (y j ω))

  has_win_frob {I a f} (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * Real.log v.resPrime.val)
    (q : ℕ) (hq : ∃ n : ℕ, q = v.resPrime.val ^ n)
    {W : World Z.series} {x : W.Val Z.R}
    (hx : W.Has (Z.win I .id a (fun r => f (q * r))) x) :
      W.Has (Z.win I .id a f) (fun j ω => x j ω ^ q)

  /-- Reading one logarithmic period taps residue labels. -/
  at_of_win {F : Type} [Finite F] [Nonempty F]
    {I : Sector} {s : Set ℝ} {q : ℕ}
    (hs : IsBand s) (hq : ∃ n : ℕ, 0 < n ∧ q = v.resPrime.val ^ n)
    (hc : Covers q s)
    (l : Z.I → F → Z.B)
    (hl : ∀ᶠ i in Z.u,
      (∀ x, l i x ∈ (Z.lab i).O) ∧
      (∀ x, (Z.lab i).av (l i x ^ q - l i x) < 1) ∧
      (∀ x y, x ≠ y → (Z.lab i).av (l i x - l i y) = 1))
    {W : World Z.series} {x : W.Val (fun _ => F)} {t : ℝ}
    (hx : W.Has (Z.win I .id 0 (rise 0 t s))
      (fun j ω => Z.red j (l j.1 (x j ω)))) :
      W.At (up t) x

  /-- Joint price convexity through pointwise profile interpolation. -/
  interp_view {c : Cut} {S : Shape} {a b m f g h} {t : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (ht : t ∈ Set.Icc 0 1)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {x : ∀ j, X j → S.X (Z.R j)}
    (hx : ∀ᶠ j in Z.U, (A j).Typed c.I (x j)) :
      Read.Interp t ((Z.view c S a f).read x : Read Z.series A)
        ((Z.view c S b g).read x) ((Z.view c S m h).read x)

export WindowLaws (win_const win_mono_ae win_sup win_inf win_raise win_res win_shift win_len_sub
  win_cap_μ win_hinge
  win_pull_scale win_pull_unary_le win_pull_unary win_pull_bilin_le
  has_view_bilin_mixed has_win_frob at_of_win interp_view)

end OAI.NumberTheory.Beal.ScaledModel

namespace OAI.NumberTheory.Beal

/-- Profile laws. -/
class Profiles : Prop where
  laws {K : Type} [Field K] [NumberField K] {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) : Z.WindowLaws

attribute [instance] Profiles.laws

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Laws
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape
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

omit [WindowLaws Z] in
lemma view_full : Z.view (.full I) S a f = Z.win I S a f :=
  Probe.focus_self ..

lemma win_mono₂ (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b)
    (h : ∀ r, 0 < r → f r ≤ g r) :
    Z.win I S a f ≤ Z.win I S b g :=
  win_mono_ae hf hg hab (logHaar_ae_pos.mono h)

lemma win_mono (hf : Radial a f) (hg : Radial a g)
    (h : ∀ r, 0 < r → f r ≤ g r) :
    Z.win I S a f ≤ Z.win I S a g :=
  win_mono₂ hf hg le_rfl h

lemma win_congr_ae (hf : Radial a f) (hg : Radial a g)
    (h : f =ᵐ[logHaar] g) :
    Z.win I S a f = Z.win I S a g :=
  le_antisymm (win_mono_ae hf hg le_rfl h.le) (win_mono_ae hg hf le_rfl h.ge)

lemma win_congr (hf : Radial a f) (hg : Radial a g)
    (h : ∀ r, 0 < r → f r = g r) :
    Z.win I S a f = Z.win I S a g :=
  win_congr_ae hf hg (logHaar_ae_pos.mono h)

lemma tap_le_win (hf : Radial a f) :
    Probe.tap (up a) ≤ Z.win I S a f :=
  win_const.ge.trans (win_mono (.const _) hf (fun _ hr => hf.le hr))

lemma tap_le_win_zero (hf : Radial 0 f) :
    Probe.tap 0 ≤ Z.win I S 0 f :=
  up_zero ▸ tap_le_win hf

lemma win_le_tap (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ t) :
    Z.win I S a f ≤ Probe.tap (up t) :=
  (win_mono₂ hf (.const _) ((hf.le one_pos).trans (h _ one_pos)) h).trans win_const.le

lemma view_const : Z.view c S a (fun _ => a) = Probe.tap (up a) := by
  rw [view, win_const, Probe.focus_tap _ c.le]

omit [WindowLaws Z] in
lemma view_res : (Z.view c S a f).res c.J = Z.win c.J S a f :=
  Probe.res_focus _ _ c.le

lemma tap_le_view (hf : Radial a f) :
    Probe.tap (up a) ≤ Z.view c S a f := by
  rw [view, ← Probe.focus_tap (up a) c.le]
  exact Probe.focus_mono c.le (tap_le_win hf)

lemma view_le_mask (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ t) :
    Z.view c S a f ≤ Probe.mask c.J (up a) (up t) :=
  Probe.focus_mono c.le (win_le_tap hf h)

lemma view_mono_ae (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b)
    (h : ∀ᵐ r ∂logHaar, f r ≤ g r) :
    Z.view c S a f ≤ Z.view c S b g := by
  apply (Probe.focus_le_iff c.le ((Probe.tap_mono ?_).trans (tap_le_view hg))).mpr
  · rw [view_res]
    exact win_mono_ae hf hg hab h
  · simpa only [temp_up] using fun _ _ => hab

lemma view_congr_ae (hf : Radial a f) (hg : Radial a g)
    (h : f =ᵐ[logHaar] g) :
    Z.view c S a f = Z.view c S a g :=
  le_antisymm (view_mono_ae hf hg le_rfl h.le) (view_mono_ae hg hf le_rfl h.ge)

lemma view_congr (hf : Radial a f) (hg : Radial a g)
    (h : ∀ r, 0 < r → f r = g r) :
    Z.view c S a f = Z.view c S a g :=
  view_congr_ae hf hg (logHaar_ae_pos.mono h)

lemma view_pull_scale (hf : Radial a f) {x d} (hx : Z.Val x d) :
    (Z.view c S a f).pull (up a) (fun j => S.scale (x j)) =
      Z.view c S a (fun r => max a (f r - d / r)) := by
  unfold view
  rw [Probe.pull_focus _ _ _ c.le, win_pull_scale hf hx]

lemma view_pull_unary_le (hf : Radial a f) {m n} (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) :
    (Z.view c T a f).pull (up a) (fun _ => g.f) ≤
      Z.view c S a (fun r => f ((n : ℝ) / m * r)) := by
  unfold view
  rw [Probe.pull_focus _ _ _ c.le]
  exact Probe.focus_mono c.le (win_pull_unary_le hf g hm hn)

lemma view_pull_unary (hf : Radial a f) {m n} (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) (hg : g.Reflects) :
    (Z.view c T a f).pull (up a) (fun _ => g.f) =
      Z.view c S a (fun r => f ((n : ℝ) / m * r)) := by
  unfold view
  rw [Probe.pull_focus _ _ _ c.le, win_pull_unary hf g hm hn hg]

lemma view_pull_bilin_le (hf : Radial a f) (g : Shape.Bilin S T V)
    (x : ∀ j, S.X (Z.R j)) :
    (Z.view c V a f).pull (up a) (fun j => g.f (x j)) ≤ Z.view c T a f := by
  unfold view
  rw [Probe.pull_focus _ _ _ c.le]
  exact Probe.focus_mono c.le (win_pull_bilin_le hf g x)

lemma has_view_bilin_const (hf : Radial a f) (g : Shape.Bilin S T V)
    (x : ∀ j, S.X (Z.R j)) {y}
    (hy : W.Has (Z.view c T a f) y) :
    W.Has (Z.view c V a f) (fun j ω => g.f (x j) (y j ω)) :=
  (World.has_pull.mp (hy.mono (view_pull_bilin_le hf g x))).2

lemma has_view_bilin (hf : Radial a f) (hg : Radial a g) (hh : Radial a h)
    (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    (β : Shape.Bilin S T V)
    {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S a f) x) (hy : W.Has (Z.win J T a g) y) :
    W.Has (Z.view c V a h) (fun j ω => β.f (x j ω) (y j ω)) :=
  has_view_bilin_mixed hf hg hh le_rfl le_rfl hI hJ he β hx hy

lemma view_pull_scale_tap (hf : Radial a f) {x d} (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d) :
    (Z.view c S a f).pull (up a) (fun j => S.scale (x j)) = Probe.tap (up a) := by
  rw [view_pull_scale hf hx, ← view_const]
  apply view_congr (hf.tilt hx.nonneg) (.const _)
  exact fun r hr => max_eq_left <| sub_le_comm.mpr <| (le_div_iff₀' hr).mpr (he r hr)

lemma has_view_of_range (hf : Radial a f) {x d} (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d)
    {y : W.Val (fun j => S.X (Z.R j))}
    (hy : W.Typed c.I y) (hy' : W.At (up a) y)
    (hr : ∀ᶠ j in Z.U, ∀ ω, y j ω ∈ Set.range (S.scale (x j))) :
    W.Has (Z.view c S a f) y := by
  let t := fun j => Function.invFun (S.scale (x j))
  have hh := (World.has_pull.mp (show W.Has ((Z.view c S a f).pull (up a) (fun j => S.scale (x j)))
      (fun j ω => t j (y j ω)) from by
        rw [view_pull_scale_tap hf hx he]
        exact World.has_tap.mpr ⟨hy.map t, hy'.map t⟩)).2
  apply hh.congr
  exact hr.mono fun _ hj => funext fun _ => Function.invFun_eq (hj _)

lemma has_view_of_dvd (hf : Radial a f) {x d} (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d)
    {y : W.Val Z.R} (hy : W.Typed c.I y) (hy' : W.At (up a) y)
    (hr : ∀ᶠ j in Z.U, ∀ ω, x j ∣ y j ω) :
    W.Has (Z.view c .id a f) y :=
  has_view_of_range hf hx he hy hy'
    (hr.mono fun _ hj ω => (hj ω).imp fun _ h => h.symm)

/-! ## Capacity and defect -/

lemma view_len_sub (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => f r - g r) logHaar) :
    (Z.view c S a f).len - (Z.view c S a g).len =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - g r ∂logHaar) := by
  rw [← sub_sub_sub_cancel_right _ _ (Probe.tap (up a) : Probe Z.series c.I
    (fun j => S.X (Z.R j))).len, ← Probe.cap, ← Probe.cap,
    view, view, Probe.cap_focus _ _ c.le, Probe.cap_focus _ _ c.le,
    Probe.cap, Probe.cap, sub_sub_sub_cancel_right, win_len_sub hf hg hi]

lemma win_cap (hf : Window a f) :
    (Z.win I S a f).cap (up a) =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - a ∂logHaar) := by
  rw [Probe.cap, ← win_const]
  exact win_len_sub hf.toRadial (.const _) hf.logIntegrable

lemma win_cap_zero (hf : Window 0 f) :
    (Z.win I S 0 f).cap 0 =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r ∂logHaar) := by
  simpa only [up_zero, sub_zero] using Z.win_cap (I := I) (S := S) hf

@[simp] lemma _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id : Nat.card Shape.id.D = 1 := by
  change Nat.card Unit = 1
  simp

lemma interp_win {m : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (ht : t ∈ Set.Icc 0 1)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {x : ∀ j, X j → S.X (Z.R j)}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j)) :
    Read.Interp t ((Z.win I S a f).read x : Read Z.series A)
      ((Z.win I S b g).read x) ((Z.win I S m h).read x) := by
  simpa only [view_full] using! (interp_view (c := Cut.full I) hf hg hh ht hle hx)

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_ProfileClosure
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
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

/-- An exact sector tap gives a window through that height. -/
theorem of_exact {d : ℝ} (hx : W.HasTapMod c d 0 x) (hf : Radial 0 f)
    (h : ∀ r, 0 < r → f r ≤ max 0 d) : L.RealizesProfile W c f x := by
  have he : W.HasTapMod c (max 0 d) 0 x := by
    rcases le_total 0 d with h|h
    · rwa [max_eq_right h]
    · exact World.hasTapMod_of_nonpos hx.typed hx.floor (max_le le_rfl h)
  refine ⟨hx.typed, hx.floor, World.Has.mono ?_ (view_le_mask hf h)⟩
  rw [up_zero]
  exact he.send (fun j => (L.glob j).toAddMonoidHom) (by simp)

end ScaledModel.RealizesProfile
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Sees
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
variable {L} {W : World L.series} {x : W.Val (fun _ => X)}

omit [Finite X] [Nonempty X] in
theorem Win.glob_typed (w : Win K A) :
    ∀ᶠ j in L.U, A.Typed w.cut.I (fun y => L.glob j (w.x y)) :=
  Eventually.of_forall fun _ => w.typed.post _

theorem Win.sees_read {w : Win K A} {D : Band} {h s : ℝ} :
    W.Sees (w.read L D h s) x ↔ W.Assigns (fun _ => A) x ∧
      L.RealizesProfile W w.cut (D.lid 0 h s) (fun j ω => w.x (x j ω)) := by
  rw [read, World.sees_read w.glob_typed]
  exact and_congr_right fun hx =>
    ⟨fun hh => ⟨hx.typed (Eventually.of_forall fun _ => w.typed), hx.zero.map _, hh⟩, (·.has)⟩

end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Local
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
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

theorem read_le_exact {d} (ht : ∀ r ∈ D, h + s/r ≤ d) :
    w.read L D h s ≤ Read.tapMod w.cut d 0 w.x := by
  refine Read.le_iff.mpr fun W x h => ?_
  obtain ⟨ha, he⟩ := (World.sees_tapMod w.typed).mp h
  refine sees_read.mpr ⟨ha, .of_exact he (D.window_lid ..).toRadial fun r _ => ?_⟩
  by_cases hd : r ∈ D
  · rw [D.lid_of_mem _ _ _ hd]
    exact max_le_max_left _ (ht _ hd)
  · rw [D.lid_of_notMem _ _ _ hd]
    exact le_max_left ..

theorem read_le_tap_top {d} (ht : ∀ r ∈ D, h + s/r ≤ d) :
    w.read L D h s ≤ Read.tap (up d) (fun _ => w.x) :=
  (w.read_le_exact L ht).trans (Read.tapMod_le_tap w.typed)

theorem read_bot (ht : ∀ r ∈ D, h + s/r ≤ 0) : w.read L D h s = ⊥ :=
  le_bot_iff.mp <| by simpa using w.read_le_tap_top L ht

theorem read_bot_of_nonpos (hh : h ≤ 0) (hs : s ≤ 0) : w.read L D h s = ⊥ :=
  w.read_bot L fun _ hr =>
    add_nonpos hh (div_nonpos_of_nonpos_of_nonneg hs (D.mem_pos hr).le)

@[simp] theorem read_zero : w.read L D 0 0 = ⊥ := w.read_bot_of_nonpos L le_rfl le_rfl

open MeasureTheory

end WindowPrice.Win

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TaperReadings
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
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

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

open scoped Matrix

/-- Packet carrying slot τ at index x. -/
def packet (s : Input K) (x : A) (τ : Gal(K/ℚ)) : A × Letter s.m :=
  (x, .inl (.inl (s.slot τ)))

/-- Signal after transformation at the gate input. -/
def signal (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) (z : S.P.Assign) : 𝓞 K :=
  let i := packet s j.1 τ
  (S.P.stage.M *ᵥ ((S.P.leaf i).sig (z i b))) j.2

def tintWin (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) : Win K S.P.env :=
  Win.marker (S.P.angle.side b) (fun z => τ⁻¹ • signal S j τ b z)
    ((S.P.typed_proj (packet s j.1 τ) b).post
      (fun x => τ⁻¹ • (S.P.stage.M *ᵥ ((S.P.leaf _).sig x)) j.2))

/-- Read all transformed leaves through the ramp. -/
def tint (H : ℝ) : Read L.series (fun _ => S.P.env) :=
  Finset.univ.sup fun j => Finset.univ.sup fun τ => Finset.univ.sup fun b =>
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) (ramp H j.2) 0

end OAI.NumberTheory.Beal.Calibration.Taper
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TaperHarvest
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

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack S.P.angle S.band H N)

variable {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}
variable (h : 0 < H) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
  (ht : W.Sees (tint S L H) z)
include h hδ ht

/-- The reserve row to fill in last. -/
def endpoint (s : Input K) (y : Fin 2) : Letter s.m := .inl (.inr y)

end OAI.NumberTheory.Beal.Calibration.Taper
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

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K}
  {H : ℝ}

/-- Total normalized rebate minus charge, conservatively. -/
def gain (H t : ℝ) : ℝ :=
  2 * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t) -
    waste S.P.angle s.band (Module.finrank ℚ K) H S.top q

end OAI.NumberTheory.Beal.Calibration.Taper
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TreeFrame
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers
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

variable {A A' J J' : Type}

/-- A matrix, increments in depth and log-scale, residual length
certificates, and marker rebates. -/
structure Frame (K : Type) [Field K] [NumberField K] (A J : Type) where
  mat : Matrix A A (𝓞 K)
  h : A → ℝ
  /-- Column log-scales. In the full frame, twice packet widths. -/
  scale : A → ℝ
  len : (K →+* ℂ) → A → ℝ
  lo : (K →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  reb : J → Rebate K A

namespace Frame

variable [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A']
variable (x : Frame K A J) (y : Frame K A' J')

/-- Purely algebraic/archimedean certificate. -/
structure Sound : Prop where
  unit : IsUnit x.mat
  diag : ∀ σ a, x.lo σ a a = 1
  tri : ∀ σ a b, x.lo σ a b ≠ 0 → a = b ∨ x.rank b < x.rank a ∧ x.h a ≤ x.h b
  norm_sq : ∀ σ a,
    ∑ b, ‖(x.lo σ * x.mat.map (fun w => σ w)) a b‖ ^ 2 * exp (2 * x.scale b) ≤
      exp (2 * x.len σ a)
  total : ∀ σ, ∑ a, x.len σ a = ∑ a, x.scale a
  rebate : ∀ j, (x.reb j).Valid x.mat x.h

/-- A slot propagated through the other factor on a tensor step is
witnessed by tensoring with this "passive" rebate, active everywhere. -/
def passive (z : Slot K) : Rebate K A where
  slot := z
  active := .univ
  f := x.h
  F := 1
  C := x.mat
  D := x.mat⁻¹

def tensorReb (l : Rebate K A) (r : Rebate K A') : Rebate K (A × A') where
  slot := l.slot -- always the common slot
  active := l.active ×ˢ r.active
  f a := l.f a.1 + r.f a.2
  F := l.F ⊗ₖ r.F
  C := l.C ⊗ₖ r.C
  D := l.D ⊗ₖ r.D

/-- Tensor step, retaining the slot labels from both factors. -/
def tensor : Frame K (A × A') (J ⊕ J') where
  mat := x.mat ⊗ₖ y.mat
  h a := x.h a.1 + y.h a.2
  scale a := x.scale a.1 + y.scale a.2
  len σ a := x.len σ a.1 + y.len σ a.2
  lo σ := x.lo σ ⊗ₖ y.lo σ
  rank a := x.rank a.1 + y.rank a.2
  reb := Sum.elim
    (fun j => tensorReb (x.reb j) (y.passive (x.reb j).slot))
    (fun j => tensorReb (x.passive (y.reb j).slot) (y.reb j))

variable {x y}

variable (x y)
variable [Fintype J] [Fintype J']

/-- Marker slots on a packet. -/
def slots (a : A) : Multiset (Slot K) :=
  ∑ j, if a ∈ (x.reb j).active then {(x.reb j).slot} else 0

def row (top : ℝ) (a : A) : ℝ :=
  x.h a * (∑ σ, x.len σ a) +
  ∑ j, if a ∈ (x.reb j).active then
    2 * (x.reb j).slot.band.len * (top - (x.reb j).f a) else 0

/-- Per-row effective length after active slot correction. -/
def slope (a : A) : ℝ :=
  (∑ σ, x.len σ a) -
  ∑ j, if a ∈ (x.reb j).active then 2 * (x.reb j).slot.band.len else 0

def pred (top : ℝ) : ℝ := 𝔼 a, x.row top a

/-- Delete all marker slots. -/
def erase : Frame K A Empty :=
  { x with reb := Empty.elim }

omit [Fintype A] [Fintype J] in
@[simp] theorem slots_erase (a : A) : x.erase.slots a = 0 := by simp [slots]

/-- Scalar frame, to start the process. -/
def root (H w : ℝ) : Frame K Unit Empty where
  mat := 1
  h _ := H
  scale _ := w
  len _ _ := w
  lo _ := 1
  rank _ := 0
  reb := Empty.elim

end Frame

end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TreeMove
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask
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

/-- A move producing a sound frame. One may ask for marker
credit at increment `t` if the X rows of the inverse matrix
only involve rows tapped to at least that increment.
-/
structure Move (s : Input K) (D : ℕ) where
  act : Act K s.m
  vol : act.Vol (-2 * log D)
  mark : Bool
  t : ℝ
  unit : IsUnit act.mat
  cover : mark = true → ∀ i j, act.mat⁻¹ (.inl i) j ≠ 0 → t ≤ act.h j

namespace Move

variable {s : Input K} {D : ℕ}
variable (a : Move s D) (b : Band)

def active (τ : Gal(K/ℚ)) : Finset (Letter s.m) :=
  if a.mark then {.inl (.inl (s.slot τ))} else ∅

/-- One-letter frame. Each rebate uses just one active position
(and none, if markers are off). -/
def frame : Frame K (Letter s.m) Gal(K/ℚ) where
  mat := a.act.mat
  h := a.act.h
  scale := shift D
  len σ i := 4 * log D + a.vol.len σ i
  lo := a.vol.lo
  rank := a.vol.rank
  reb τ :=
    { slot := ⟨τ,b⟩
      active := a.active τ
      f := fun _ => a.t
      F := a.act.mat⁻¹
      C := 1
      D := 1 }

/-- Size invariant for appending a move. -/
structure Small (g : Rate) : Prop where
  h (i) : |a.act.h i| ≤ g.r 1
  len (σ i) : |4 * log D + a.vol.len σ i| ≤ g.r 1
  rebate : |a.t| ≤ g.r 1

/-- Idle move. -/
def idle (s : Input K) (D : ℕ) : Move s D where
  act := .idle
  vol := Act.idleVol _
  mark := false
  t := 0
  unit := Act.idle_unit
  cover := by simp

/-- Negative (opposite) move. -/
def neg {U t : ℝ} {T : Trans s} (v : (Act.neg s U t T).Vol (-2 * log D)) :
    Move s D where
  act := .neg s U t T
  vol := v
  mark := false
  t := 0
  unit := Act.neg_unit ..
  cover := by simp

/-- Pure move, including markers. -/
def pure {U t : ℝ} (htu : t ≤ U) (v : (Act.pure s U t).Vol (-2 * log D)) :
    Move s D where
  act := .pure s U t
  vol := v
  mark := true
  t := t
  unit := Act.pure_unit ..
  cover := by
    rintro _ i ((j|j)|j) h
    · exact htu
    · exact le_rfl
    · exfalso; apply h
      have hh := congrArg (fun M => M (Sum.inl i) (Sum.inr j))
        (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Act.pure_unit s U t)))
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Act.pure, Act.xOnly, Matrix.one_apply] using hh

/-- Mixed move. Uses the coarse rebate floor 0. -/
def mix {U t : ℝ} {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K}
    (ht : 0 ≤ t - (s.flag v).w / 2) (htu : t + (s.flag v).w / 2 ≤ U)
    (V : (Act.mix s U t v).Vol (-2 * log D)) : Move s D where
  act := .mix s U t v
  vol := V
  mark := true
  t := 0
  unit := Act.mix_unit ..
  cover := fun _ _ j _ => (Act.mix_h_mem s v ht htu j).1

end Move

end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Laws
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
open NumberField Filter
open scoped Kronecker

namespace OAI.NumberTheory.Beal
open Cone WindowPrice

def Packet.slice {K : Type} [Field K] {q : ℕ} {A L : Type} (P : Packet K q (A × L))
    (l : L) : Packet K q A :=
  ⟨P.angle, P.stage, fun a => P.leaf (a,l)⟩

namespace Width

/-- Prices on tests over `K`. -/
abbrev Cost (K : Type) [Field K] : Type 1 :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}, Test K A → ℝ

/-- Data, growing the leaf alphabet step by step. -/
structure Family (K : Type) [Field K] where
  q : ℕ
  angle : Angle
  stage : Stage K q
  leaf : ℕ → Leaf K q

variable {K : Type} [Field K]

namespace Family
variable (F : Family K) {A : Type}

def packet (n : A → ℕ) : Packet K F.q A :=
  ⟨F.angle, F.stage, fun a => F.leaf (n a)⟩

@[simp] theorem packet_angle (n : A → ℕ) : (F.packet n).angle = F.angle := rfl
@[simp] theorem packet_stage (n : A → ℕ) : (F.packet n).stage = F.stage := rfl
@[simp] theorem packet_leaf (n : A → ℕ) (a : A) : (F.packet n).leaf a = F.leaf (n a) := rfl

variable [NumberField K]

/-- Properties required at parameter `g` of the construction, for cold price `c`,
width step `log D`, and shaping slack `ε`. -/
structure Good (c : Cost K) (g : Rate) (D : ℕ) (ε : ℝ) : Prop where
  q_lo : g.n 10000000 ≤ F.q
  q_hi : F.q ≤ g.n 100000000
  eta_eq : F.angle.η = g.r (-1000000000)
  dvd_pow : ∃ k : ℕ, (D : 𝓞 K) ∣ F.stage.δ ^ k
  width_zero : (F.leaf 0).width ≤ g.r 10
  width_eq (n : ℕ) : (F.leaf n).width = (F.leaf 0).width + n * Real.log D
  shaped (n : ℕ) : (F.leaf n).Shaped ε
  tame (n : ℕ) : F.stage.Tame (F.leaf n) (g.r 10)

  /-- Near-saturation for launch. -/
  launch (n : ℕ) (hn : n ≤ g.n 510000) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ g.r 12000) :
    let P := F.packet (fun _ : Unit => n)
    F.angle.ω * F.q *
        (t * 2 * Module.finrank ℚ K * (F.leaf n).width - g.r (-10000)) ≤
      c (P.taps 1 (fun _ => t))

  /-- Width step: charge reserve at expanded width. `h` are depths of exact taps
  after taking linear combinations; `top` is the marker top. Reserve taps through
  `D²` are in the same output basis. -/
  step {A : Type} [Fintype A] [DecidableEq A] (n : A → ℕ) (B : Matrix A A (𝓞 K)) (hB : IsUnit B)
      (s : A → Multiset (Slot K)) (top : ℝ) (htop : top ≤ g.r 500000)
      (h : A → ℝ) (hh : ∀ a, h a ≤ g.r 500000) :
    let P := F.packet n
    let P' := F.packet (fun a => n a + 1)
    let H := g.r 500000
    c (P.markers s top + P.taps B h) +
        F.angle.ω * F.q * Fintype.card A *
          (H * 2 * Module.finrank ℚ K * Real.log D - g.r (-10000)) ≤
      c (P'.markers s top + P'.taps B h + P'.taps B (fun _ => H) (D^2))

end Family

/-- API required of cold prices on tests. -/
structure API [NumberField K] (c : Cost K) : Prop where
  slice {q : ℕ} {A L : Type} [Fintype A] [Fintype L] [DecidableEq L]
      (P : Packet K q (A × L)) (s : A → Multiset (Slot K)) (top : ℝ)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) :
    c (P.markers (fun a => s a.1) top + P.taps (B ⊗ₖ 1) (fun a => h a.1)) =
      ∑ l, c ((P.slice l).markers s top + (P.slice l).taps B h)

  slice_reserve {q : ℕ} {A L : Type} [Fintype A] [Fintype L] [DecidableEq L]
      (P : Packet K q (A × L)) (s : A → Multiset (Slot K)) (top : ℝ)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (m : ℕ) :
    c (P.markers (fun a => s a.1) top + P.taps (B ⊗ₖ 1) (fun a => h a.1) +
        P.taps (B ⊗ₖ 1) (fun _ => H) m) =
      ∑ l, c ((P.slice l).markers s top + (P.slice l).taps B h +
        (P.slice l).taps B (fun _ => H) m)

  reserve {q : ℕ} {A : Type} [Fintype A] (P : Packet K q A) (base : Test K P.env)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H)
      (m : ℕ) (hm : m ≠ 0) :
    c (base + P.taps B h + P.taps B (fun _ => H) m) ≤ c (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))

  eventual (D : ℕ) (hD : 1 < D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∃ F : Family K, F.Good c g D ε

end Width
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TreeDefinitions
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

open Spectral WindowPrice

/-- Bounds for data fixed while choosing `g`. -/
structure Bounds (s : Input K) (D : ℕ) (g : Rate) : Prop where
  letters : (Fintype.card (Letter s.m) : ℝ) ≤ g.r 1
  degree : (Module.finrank ℚ K : ℝ) ≤ g.r 1
  band_lo : |log s.band.lo| ≤ g.r 1
  band_hi : |log s.band.hi| ≤ g.r 1
  band_len : s.band.len ≤ g.r 1
  step : log D ≤ g.r 1

/-- Inputs to the selection procedure. -/
structure Run (s : Input K) (C : TestPrice K) (D : ℕ) (g : Rate) (ε : ℝ) where
  fam : Width.Family K
  good : fam.Good C.cost g D ε
  one : 1 < D
  log_one : 1 ≤ log D
  bounds : Bounds s D g
  width : Width.API C.cost
  sweep : SweepUpper K g C.cost

/-- One node. -/
structure Node (K : Type) [Field K] [NumberField K] (A J : Type) where
  f : Frame K A J
  ix : A → ℕ

variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}

variable {A J : Type}

def Node.erase (x : Node K A J) : Node K A Empty := ⟨x.f.erase, x.ix⟩

def band (s : Input K) (g : Rate) (l : ℕ) : Band :=
  s.band.scale (freq g l) (exp_pos _)

namespace Run

variable (r : Run s C D g ε)

def root : Node K Unit Empty where
  ix _ := g.n 500000
  f := .root (g.r 11000) (2 * (r.fam.leaf (g.n 500000)).width)

variable (l : ℕ)
variable [Fintype A] [DecidableEq A] [Fintype J]
variable (x : Node K A J)

/-- Test priced at a node. Levels don't enter directly here.
Slots and widths have already been chosen. -/
def data : SweepData K r.fam.q A J where
  P := r.fam.packet x.ix
  B := x.f.mat
  h := x.f.h
  top := g.r 200000
  slots := x.f.slots
  reb := x.f.reb
  len := x.f.len
  lo := x.f.lo
  rank := x.f.rank
  base := (𝔼 a, x.f.h a) - g.r 6000

def denom (A : Type) [Fintype A] : ℝ :=
  r.fam.angle.ω * r.fam.q * Fintype.card A

def price : ℝ := C.cost (r.data x).test / r.denom A

def gap : ℝ := r.price x - x.f.pred (g.r 200000)

/-- Invariant. `tags` witnesses each label is for a particular band
and conjugation, with no such pair used twice. -/
structure Valid : Prop where
  level : l ≤ g.n 10000
  sound : x.f.Sound
  ix (a) : x.ix a ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l)
  scale (a) : x.f.scale a = 2 * (r.fam.leaf (x.ix a)).width
  tags : ∃ tag : J → ℕ, (∀ j, tag j < l ∧ (x.f.reb j).slot.band = band s g (tag j)) ∧
    Function.Injective (fun j => (tag j, (x.f.reb j).slot.σ))
  len (σ a) : |x.f.len σ a - 2 * (r.fam.leaf (g.n 500000)).width| ≤ l * g.r 1
  h (a) : |x.f.h a - g.r 11000| ≤ l * g.r 1
  rebate (j a) : |(x.f.reb j).f a - g.r 11000| ≤ l * g.r 1
  moment : mgf g x.f.h ≤ exp (l * g.r (-10100))

/-- Snapshot for pricing moves. Packet width indices increment by
1 or 2. -/
def snap : State s r.fam.q A where
  P := r.fam.packet (fun i => x.ix i.1 + inc i.2)
  B := x.f.mat
  d := x.f.h
  old := x.f.slots
  κ := freq g l
  κ_pos := exp_pos _
  top := g.r 200000

/-- Child for one move (accepts non-bounded moves too, which needn't
give valid children). -/
def child (a : Move s D) : Node K (A × Letter s.m) (J ⊕ Gal(K/ℚ)) where
  ix i := x.ix i.1 + inc i.2
  f := x.f.tensor (a.frame (r.snap l x).band)

/-- Baseline price to use on snapshot: parent price with a simple
width adjustment, using the deepened packet family. -/
def refPrice : ℝ :=
  Fintype.card (Letter s.m) * r.price x +
  (𝔼 j, x.f.h j) * Module.finrank ℚ K * (∑ i : Letter s.m, shift D i)

def heights : Set ℝ :=
  {y | ∃ (A J : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A) (_ : Fintype J)
      (x : Node K A J), r.Valid l x ∧ y = r.gap x}

structure Chosen : Prop extends r.Valid l x where
  room : l < g.n 10000
  next (y : ℝ) : y ∈ r.heights (l+1) → y ≤ r.gap x + g.r (-2000)

end Run

/-! Selection target, without parent-node data. -/

variable [Fintype A] {q : ℕ} (S : State s q A)

def Move.test (a : Move s D) : Test K S.P.env :=
  (if a.mark then S.marks else S.oldMarks) + S.taps a.act

/-- Additional predicted price for one move. -/
def Move.charge (a : Move s D) : ℝ :=
  S.b * (∑ i, a.act.h i) + a.vol.pred +
  if a.mark then 2 * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - a.t)
  else 0

/-- Snapshot and price certificate. -/
structure Sharp (C : TestPrice K) (D : ℕ) (g : Rate) (ε base : ℝ) : Prop extends S.Regular g ε where
  dvd_pow : ∃ n : ℕ, (D : 𝓞 K) ∣ S.P.stage.δ ^ n
  lower : base - g.r (-1500) ≤ S.resNet C .idle (D^2) (g.r 500000)
  upper (a : Move s D) (ha : a.Small g) :
    S.cost C (a.test S) ≤ base + a.charge S + g.r (-1500)
  bare (a : Move s D) (ha : a.Small g) (hm : a.mark = true) :
    S.cost C (S.taps a.act) ≤ base + a.charge S - S.budget + g.r 30000

end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TreeClose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A : Type}

open Filter OAI.NumberTheory.Transcendence.Arith

/-- Sharp selection target. -/
@[expose] def Selection (s : Input K) (C : TestPrice K) : Prop :=
  ∀ (D : ℕ), 1 < D → 1 ≤ log D → ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ g : Rate in atTop, ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base

end OAI.NumberTheory.Beal.Calibration.Tree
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

def freq (q : ℝ) (hq : 1 < q) : Band where
  lo := q⁻¹
  hi := 1
  pos := by exact inv_pos.mpr (zero_lt_one.trans hq)
  lt := inv_lt_one_of_one_lt₀ hq

/-- A guaranteed contribution at a flag. The other inequalities on
`F.w` and `g` are to handle instability. -/
structure Credible (F : Flag) (σ q : ℝ) (hq : 1 < q) (g : ℝ) : Prop where
  gain : (q - 1) * g ≤ F.psi (freq q hq) - F.w * σ
  nonneg (h : 0 < F.w) : 0 ≤ σ
  bound_w : F.w ≤ sqrt q * exp (-σ / 2) * F.c
  bound_g : (q - 1) * g ≤ 2 * (1 - 1 / sqrt q) * F.w

def LocalBridge : Prop :=
  ∀ (s : Shape) (p : Nat.Primes) (q : ℝ) (hq : 1 < q) (w z t : PadicAlgCl p.val)
    (d : ℝ),
    s.Root w →
    z ^ s.n = t → t ≠ 0 → t ≠ 1 → t ≠ -1 →
    s.Local p q t d →
    s.corr w z ≤ s.vd p.val * log p.val ∧
    ∃ F : Flag,
      F.FitsLocal (s.row w z) ∧
      Credible F (s.penalty F) q hq (d * log p.val - 2 * s.corr w z) ∧
      (0 < F.w → F.cross (s.row w z) ≠ 0) ∧
      (p.val ≠ s.n → ‖t - 1‖ = 1 → ‖t + 1‖ = 1 →
        d ≤ 0 ∧ (d = 0 → F.Null))

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_BridgeStability
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete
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

variable {y : Fin 2 → K}

structure Admissible (s : Shape) (q : ℝ) (hq : 1 < q)
    (y : Fin 2 → K) (F : FinPlace K → Flag) (g : FinPlace K → ℝ) : Prop where
  fits : ∀ v, (F v).Fits v y
  cross : ∀ v, 0 < (F v).w → (F v).cross y ≠ 0
  credible : ∀ v, Credible (F v) (s.penalty (F v)) q hq (g v)
  finite : ∀ᶠ v in cofinite, (F v).Null

end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Gain
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Spectral MeasureTheory Set

variable {q : ℝ}

/-- Use logarithmic frequency `t = log u`. -/
theorem psi_freq (F : Flag) (hq : 1 < q) :
    F.psi (freq q hq) = ∫ t in -log q..0,
      min F.w (min (2 * F.c * exp (-t) - F.w) (F.d * exp (-t))) := by
  have hpre : exp ⁻¹' (freq q hq) = Set.Ico (-log q) 0 := by
    ext t
    change (q⁻¹ ≤ exp t ∧ exp t < 1) ↔ -log q ≤ t ∧ t < 0
    rw [← exp_le_exp (x := -log q), ← exp_lt_exp (x := t),
      exp_neg, exp_log (zero_lt_one.trans hq), exp_zero]
  rw [Flag.psi, setIntegral_map (by rw [Band.coe_eq]; exact measurableSet_Ico)
    (by fun_prop) (by fun_prop), hpre, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [log_pos hq])]
  simp only [div_eq_mul_inv, exp_neg]

theorem psi_split (F : Flag) (hq : 1 < q) :
    F.psi (freq q hq) = ((∫ t in -log q..0, min F.w (F.d * exp (-t))) +
      ∫ t in -log q..0, min F.w ((2 * F.c - F.d) * exp (-t))) - log q * F.w := by
  have hi (x : ℝ) : IntervalIntegrable (fun t ↦ min F.w (x * exp (-t))) volume (-log q) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [psi_freq, ← intervalIntegral.integral_add (hi _) (hi _),
    show log q * F.w = ∫ _t in -log q..0, F.w by simp,
    ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [sub_mul]
  have h := mul_le_mul_of_nonneg_right F.d_le (exp_pos (-t)).le
  grind

def chosenW (q σ c d : ℝ) : ℝ :=
  exp (-σ / 2) * sqrt q * sqrt (d * (2*c-d))

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Algebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b c d e f : ℝ}

/-! ## Fixed jet, linear proxy for the derivative -/

namespace Jet

/-- Value and linear proxy for its jet at a given precision. -/
structure Proxy (j : Jet p) (x : PadicAlgCl p) (dx : ℂ_[p]) (a : ℝ) : Prop where
  val : VBound p x a
  err : VBound p (j.D x - dx) a

end Jet

/-! ## Rules for uniform bounds -/

end OAI.NumberTheory.Beal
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

def Witness (s : Shape) {q : ℝ} (hq : 1 < q) (w z : PadicAlgCl p) (g : ℝ) : Prop :=
  s.corr w z ≤ s.vd p * log p ∧
    ∃ F : Flag,
      F.FitsLocal (s.row w z) ∧
      Credible F (s.penalty F) q hq (g * log p - 2 * s.corr w z) ∧
      (0 < F.w → F.cross (s.row w z) ≠ 0) ∧
      (p ≠ s.n → ‖z ^ s.n - 1‖ = 1 → ‖z ^ s.n + 1‖ = 1 →
        g ≤ 0 ∧ (g = 0 → F.Null))

end OAI.NumberTheory.Beal.Cyclic.Shape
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

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

section Weight

lemma mem_support_monoEval_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i, ∀ n ∈ (f i).support, r (Finsupp.single i 1) n)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m f).support) :
    r m n := by
  rw [← bind₁_monomial_one] at h
  obtain ⟨k, hk, hk'⟩ := mem_support_bind₁_rel r h0 hadd hf h
  rwa [← eq_of_mem_support_monomial hk]

variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}

lemma mem_support_monoEval_affine_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    (hM : ∀ i j, M i j ≠ 0 → r (Finsupp.single i 1) (Finsupp.single j 1))
    (hb : ∀ i, b i ≠ 0 → r (Finsupp.single i 1) 0)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m (affine M b)).support) :
    r m n := by
  refine mem_support_monoEval_rel r h0 hadd (fun i k hk => ?_) h
  rcases (mem_support_affine ..).mp hk with ⟨j, rfl, hj⟩|⟨rfl, h⟩
  · exact hM i j hj
  · exact hb i h

variable {W : Type*} [AddCommMonoid W] (w : τ → W) (v : σ → W)

lemma weight_eq_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n = Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n = Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact congrArg₂ (· + ·) h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h

end Weight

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
-- module Solutions.OAIQ852BL.Beal_Degree_Action
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics

open OAI.NumberTheory.Transcendence.PolyAction Matrix

variable {n : ℕ}
variable {R S : Type} [CommSemiring R] [CommSemiring S]

namespace Homog

variable {d : ℕ}

def idx (m : WeakComposition n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm m.val

@[simp] theorem idx_apply (m : WeakComposition n d) (j : Fin n) : idx m j = m.val j := rfl

theorem idx_inj : Function.Injective (idx (n := n) (d := d)) :=
  Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective

variable (d) (A B : Matrix (Fin n) (Fin n) R)

def mat : Matrix (WeakComposition n d) (WeakComposition n d) R :=
  subMat idx idx (affine A 0)

theorem closed : ClosedOn (idx (d := d)) (idx (d := d)) (affine A 0) := by
  intro m k hk
  have e : k.degree = (idx m).degree := by
    rw [Finsupp.degree_eq_weight_one]
    exact weight_eq_of_mem_support_monoEval_affine _ _ (by simp) (by simp) hk
  simp only [Finsupp.degree_eq_sum, idx_apply, m.property] at e
  exact ⟨⟨k,e⟩, by ext; rfl⟩

@[simp] theorem mat_one : mat d (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [mat, affine_one, subMat_X _ idx_inj]

theorem mat_mul : mat d (A*B) = mat d A * mat d B := by
  unfold mat
  rw [subMat_mul_of_closed idx_inj (closed d A)]
  simp_rw [bind₁_affine_affine, mulVec_zero, add_zero]

def mon (x : Fin n → R) (m : WeakComposition n d) : R :=
  ∏ j, x j ^ m.val j

variable [NeZero n]

def hub : WeakComposition n d :=
  ⟨Pi.single 0 d, by simp [Pi.single_apply]⟩

end Homog

open OAI.NumberTheory.Transcendence.MatrixApprox

/-- Matrix indices in a block. -/
abbrev Keys {I : Type} (n : ℕ) (d : I → ℕ) := ∀ i, WeakComposition n (d i)

variable {I : Type} [Fintype I] (d : I → ℕ)
variable (G : I → GL (Fin n) R)

def blockMon (x : I → Fin n → R) (m : Keys n d) : R :=
  ∏ i, ∏ j, x i j ^ (m i).val j

variable [DecidableEq I]

def rep : (I → GL (Fin n) R) →* GL (Keys n d) R :=
  MonoidHom.toHomUnits {
    toFun := fun G => piKronecker (fun i => Homog.mat (d i) (G i).val)
    map_one' := by simp
    map_mul' := by
      intro G H
      simp only [Pi.mul_apply, Units.val_mul, Homog.mat_mul]
      exact piKronecker_mul .. }

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Tensor
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Cone Real Matrix OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

structure Stage (L : PriceModel) (X J : Type) where
  c : Fam L.K X
  h : J → Plane

variable {L : PriceModel} {X J : Type} {D E : J → Type}

abbrev Lines (L : PriceModel) (X : Type) {J : Type} (D : J → Type) :=
  ∀ j, X → D j → L.K

def Lines.act [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (f : Lines L X D) (A : ∀ j, GL (D j) L.K) :
    Lines L X D := fun j x => (A j).val *ᵥ f j x

section
variable [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (f : Lines L X D)

@[simp] theorem Lines.act_one : f.act 1 = f := by funext j x; simp [act]

end

namespace Stage

variable [Fintype J] (S : Stage L X J)

section basic
variable [∀ j, Finite (D j)]

abbrev fam (f : Lines L X D) : Fam L.K X :=
  S.c.tmul (Fam.tpi (fun j => Fam.atom (S.h j) (fun k x => f j x k)))

def val (f : Lines L X D) : WithBot ℝ :=
  L.price.val (S.fam f).lay (S.fam f).total

end basic

end Stage
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Block
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Cone Body Real

/-- Fixed one-copy scene. The context normally includes the rear. -/
structure Scene (L : PriceModel) (X I J : Type) where
  c : Body L X
  h : J → Plane
  z : I → X → L.K
  d : Plane
  int : ∀ i x, L.av (z i x) ≤ 1

variable {L : PriceModel} {X I J : Type} {n : ℕ}

def copies (b : Body L X) (n : ℕ) : Body L (Fin n → X) :=
  ∑ r, b.comap (fun x => x r)

def copiesLeg (M : Leg L X) (n : ℕ) : Leg L (Fin n → X) :=
  ∑ r, M.comap (fun x => x r)

abbrev Data (L : PriceModel) (X I : Type) (n : ℕ) :=
  (Fin n → X) → I → Fin n → L.K

namespace Scene
variable [Finite X] (C : Scene L X I J)

def base : Body L X := C.c + tap L C.d id

def stage (n : ℕ) : Stage L (Fin n → X) J :=
  ⟨Fam.tpi (fun r => C.base.out.comap (fun x => x r)), C.h⟩

def data (n : ℕ) : Data L X I n := fun x i r => C.z i (x r)

def input (s : I → J → ℝ) (j : J) (i : I) : X → L.K :=
  L.scl (s i j) • C.z i

section
variable [Fintype J]

def body (M : J → Leg L X) : Body L X :=
  C.base + ∑ j, (M j).atSite (C.h j)

end

variable [Fintype I]

def raw (s : I → J → ℝ) (j : J) : Leg L X :=
  ∑ i, Leg.power L (C.input s j i)

end Scene

section
variable [Fintype I]

def entry (s : I → J → ℝ) (j : J) (w : Data L X I n) (k : Fin n → I → ℕ)
    (x : Fin n → X) : L.K :=
  ∏ r, ∏ i, (L.scl (s i j) * w x i r) ^ k r i

def parts {d : I → ℕ} (m : Keys n d) (r : Fin n) (i : I) : ℕ :=
  (m i).val r

def block (s : I → J → ℝ) (d : J → I → ℕ) (w : Data L X I n) :
    Lines L (Fin n → X) (fun j => Keys n (d j)) :=
  fun j x m => entry s j w (parts m) x

end

namespace Scene

variable [Finite X] [Fintype I] (C : Scene L X I J)
variable {s : I → J → ℝ}

variable [Fintype J] [Nonempty X]

/-- A high-priced block in an `n`-copy scene. -/
def Good (s : I → J → ℝ) (ε : ℝ) (n : ℕ) (d : J → I → ℕ) : Prop :=
  ↑(n * ((C.body (C.raw s)).ord - ε)) ≤ (C.stage n).val (block s d (C.data n))

open Filter OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

end Scene
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_DegreeBound
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics
open Real Filter Cone
open scoped Topology BigOperators

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

/-- Bounds needed on zoom and metric exponent. -/
def Rate {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ) : Prop :=
  Tendsto b u atTop ∧
    ∃ C : ℝ, ∀ᶠ ω in u, b ω * (-log ((L ω).av p.val)) ≤ C

/-- The flattened index ultrafilter. -/
abbrev flat (B : Type) {Ω : Type} (u : Ultrafilter Ω) : Ultrafilter (Ω × LocalModel.ι B) :=
  u.bind fun ω => (LocalModel.U B).map (Prod.mk ω)

section determinant
variable {J I : Type} [Fintype J]
variable {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)

/-- Price of fresh single input with powers at the lines j, scores s j before
division by zoom. Includes the floor tap. -/
def oneCost (S : Sector) (d : Plane) (h : J → Plane) (s : J → ℝ) : Asymptotic (flat B u) :=
  Asymptotic.mk _ fun z =>
    let l := L z.1
    let line j := Leg.power l.lab ((l.lab.scl (s j / b z.1)) • l.lift z.2)
    (Body.tap l.lab d id + ∑ j, (line j).atSite (h j)).cost (Env.atom S _)

def Exposed [DecidableEq J] (S : Sector) (d : Plane) (h : J → Plane)
    (s a : J → ℝ) : Prop :=
  ∀ j : J, ∃ f, HasDerivAt f (-a j) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
    oneCost u L b S d h (s + Pi.single j t) - oneCost u L b S d h s =
      Asymptotic.const _ (f t)

/-- Legs on all inputs jointly. -/
abbrev Legs (J I : Type) (L : Ω → LocalModel B p) :=
  ∀ z : Ω × LocalModel.ι B, J → Leg (L z.1).lab (I → (L z.1).R z.2)

variable [Fintype I]

def multiCost (S : I → Sector) (d : Plane) (h : J → Plane) (M : Legs J I L) :
    Asymptotic (flat B u) := Asymptotic.mk _ fun z =>
  (Body.tap (L z.1).lab d id + ∑ j, (M z j).atSite (h j)).cost
    (Env.pi fun i => Env.atom (S i) _)

/-- Scaled lifts on the multi-input environment. -/
def valAt (s : I → J → ℝ) (z : Ω × LocalModel.ι B) (j : J) (i : I) :
    (I → (L z.1).R z.2) → B :=
  fun x => (L z.1).lab.scl (s i j / b z.1) * (L z.1).lift z.2 (x i)

def plain (s : I → J → ℝ) : Legs J I L :=
  fun z j => ∑ i, Leg.power (L z.1).lab (valAt L b s z j i)

/--
`Bonus` is monomial membership: prices gain `g` (so valuations lose `g`)
on top of the ordinary input scores.
-/
def Bonus (s : I → J → ℝ) (M : Legs J I L)
    (g : Ω → J → (I → ℕ) → ℝ) : Prop :=
  ∀ᶠ z in flat B u, ∀ j k,
    (L z.1).lab.scl (-g z.1 j k) • ∏ i, valAt L b s z j i ^ k i ∈ (M z j).space

end determinant

/--
Determinant estimate consequence for the Segre application.
Here s, a and e can vary by line but not input; d is the floor site,
h j the site of all queries at line j. a j is the exposure for every
input at line j (i.e. negative derivative of single-input price in score).
The `Bonus` hypothesis calls for monomial membership with gain
`e j / b * segreCount`. Zero-e lines need no gains.
-/
class SegreTheory : Prop where
  bound {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
      {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
      (rate : Rate u L b)
      {J : Type} [Fintype J] [DecidableEq J]
      {K : ℕ} (S : Bool × Fin K → Sector) (d : Plane) (h : J → Plane)
      (s a e : J → ℝ)
      (M : Legs J (Bool × Fin K) L)
      (hs : ∀ j, 0 < s j)
      (hes : ∀ j, e j ≤ s j) (he : ∀ j, 0 ≤ e j) (ha : ∀ j, 0 ≤ a j)
      (hex : ∀ i, Exposed u L b (S i) d h s a)
      (bonus : Bonus u L b (fun _ => s) M (fun ω j k => e j / b ω * segreCount k)) :
    Asymptotic.const _ ((2*(K:ℝ) - √(2*(K:ℝ)))/2 * ∑ j, e j * a j) ≤
      multiCost u L S d h M - multiCost u L S d h (plain L b (fun _ => s))

/--
The pricing-penalty inequality. Applies to an arbitrary context under the
typedness and strict valuation hypotheses on the power argument Z. The
conclusion charges the weak composition loss bound `G` (continuous at the required
point only) and charges for the floor tap by including that tap on the right.
-/
class PenaltyTheory : Prop where
  bound {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
      {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
      (rate : Rate u L b)
      {X : Ω → Type} [∀ ω, Finite (X ω)] [∀ ω, Nonempty (X ω)]
      (A : ∀ ω, Env (X ω)) (c : ∀ ω, Body (L ω).lab (X ω))
      (S : Sector) (Z : ∀ ω, X ω → B)
      (d h s : ℝ) (hd : d < h) (hs : 0 < s)
      (pen : Ω → ℕ → ℝ) (G : ℝ × ℝ → ℝ) (ct : ContinuousAt G (0, (h-d)*S.mass/s))
      (ok : ∀ᶠ ω in u, (c ω).Sep ∧ (A ω).Typed S (Z ω) ∧
        (∀ x, (L ω).av (Z ω x) < exp (-(s / b ω))) ∧
        pen ω 0 = 0 ∧ Monotone (pen ω) ∧
        ∀ n [NeZero n] k, (𝔼 w : WeakComposition n k, pen ω (w.val 0)) ≤ G (1/b ω, (k:ℝ)/n/b ω)) :
    Asymptotic.mk u (fun ω =>
      (c ω + (Leg.series _ (Z ω) 0).atSite (up h)).cost (A ω)) ≤
      Asymptotic.mk u (fun ω =>
        (c ω + (Leg.series _ (Z ω) (pen ω)).atSite (up h) +
          Body.tap _ (up d) (Z ω)).cost (A ω)) +
      Asymptotic.const u (G (0, (h-d)*S.mass/s))

end OAI.NumberTheory.Beal.Degree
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
open Cone Body Real

variable {L : PriceModel} {X I J : Type} {n : ℕ}

/-- Available scaled monomials. `pen` is the total penalty. -/
def Load [Fintype I] (M : Leg L X) (z : I → X → L.K) (pen : (I → ℕ) → ℝ) : Prop :=
  ∀ k, L.scl (pen k) • ∏ i, z i ^ k i ∈ M.space

namespace Scene

variable (C : Scene L X I J)

/-- All the lifts: error coordinatewise at most `exp (-q)`. -/
def Near (q : ℝ) (w : Data L X I n) : Prop :=
  ∀ x i r, L.av (w x i r - C.z i (x r)) ≤ exp (-q)

def err (w : Data L X I n) (r : Fin n) (i : I) : (Fin n → X) → L.K :=
  fun x => w x i r - C.z i (x r)

variable [Finite X]

variable [Fintype I]

def plus (M : Leg L X) (w : Data L X I n) : Leg L (Fin n → X) :=
  copiesLeg M n + ∑ r, ∑ i, Leg.power L (C.err w r i)

variable {C} {s : I → J → ℝ} {g : J → (I → ℕ) → ℝ} {q : ℝ} {w : Data L X I n}

def factor (L : PriceModel) (g : J → (I → ℕ) → ℝ)
    (j : J) (k : Fin n → I → ℕ) : L.Kˣ :=
  ∏ r, Units.mk0 (L.scl (-g j (k r))) (L.scl_ne_zero _)

open Matrix

variable [Fintype J]

/-- Lift error budget per copy. -/
def budget (I : Type) [Fintype I] (d : Plane) (h : J → Plane) (q : ℝ) : ℝ :=
  ∑ j, ∑ _ : I, boseCost (dist d (h j)) q

variable [Costs] [Nonempty X]

variable [DecidableEq I]

def mat (L : PriceModel) (g : J → (I → ℕ) → ℝ) (n : ℕ) (d : J → I → ℕ) (j : J) :
    GL (Keys n (d j)) L.K :=
  dia (fun m => factor L g j (parts m))

end Scene
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_OrdinaryDeterminant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Cone Real Matrix
open scoped BigOperators

variable {L : PriceModel} {X I J : Type} {n : ℕ}

namespace Scene
variable [Finite X] (C : Scene L X I J)

/-- Any mixer induces an approximate symmetry on assignments. -/
def Symmetry (q : ℝ) (S : Subring L.K) : Prop :=
  ∀ (n : ℕ) (G : Mixers L.av S I n),
    ∃ e : Equiv.Perm (Fin n → X), copies C.base n ≤ (copies C.base n).comap e ∧
      ∀ x i r, L.av (((G.val i).val *ᵥ C.data n x i) r - C.data n (e x) i r) ≤ exp (-q)

end Scene

variable [Fintype I] [DecidableEq I] [NeZero n]

/-- Uniform-composition expected gain. -/
def mean (d : I → ℕ) (n : ℕ) [NeZero n] (g : (I → ℕ) → ℝ) : ℝ :=
  𝔼 m : Keys n d, g (parts m 0)

namespace Scene

variable [Finite X] [Nonempty X] [Fintype J] [Costs] [CharZero L.K]
variable {C : Scene L X I J} {s : I → J → ℝ} {d : J → I → ℕ}

def loss (n : ℕ) (d : I → ℕ) (a t w : ℝ) : ℝ :=
  (∑ i, (6*a*d i - (n*t + d i / t) * w)) / n

end Scene
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Rear
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree.Rear

open Cone Body Real Matrix

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) (k : LocalModel.ι B)

variable {I J : Type} [Fintype I]

def rows (S : I → Sector) : Rows (I → L.R k) where
  ι := I
  tag := S
  α _ := L.R k
  equiv := .refl _

variable (S : I → Sector) (d : Plane) (h : J → Plane) (r : ℝ)

def scene : Scene L.lab (I → L.R k) I J where
  c := view L.lab ((rows L k S).backs r)
  h := h
  z i x := L.lift k (x i)
  d := d
  int _ _ := L.lift_av _

variable [Fintype J]

def front (M : J → Leg L.lab (I → L.R k)) : Body L.lab (I → L.R k) :=
  tap L.lab d id + ∑ j, (M j).atSite (h j)

def cost (M : J → Leg L.lab (I → L.R k)) : ℝ :=
  (front L k d h M).cost (.pi fun i => Env.atom (S i) _)

open Filter Topology

def oneBody (s : J → ℝ) : Body L.lab (L.R k) :=
  tap L.lab d id + ∑ j, (Leg.power L.lab (L.lab.scl (s j) • L.lift k)).atSite (h j)

end OAI.NumberTheory.Beal.Degree.Rear
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_ExposedDeterminant
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Filter Topology Cone Real

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {Ω I J : Type} [Fintype I] [Fintype J]

/-- Setup with positive scores and exposure information. -/
structure Trial (B : Type) [Field B] [CharZero B] (p : Nat.Primes)
    (Ω I J : Type) [Fintype J] [DecidableEq J] where
  u : Ultrafilter Ω
  L : Ω → LocalModel B p
  b : Ω → ℝ
  rate : Rate u L b
  S : I → Sector
  d : Plane
  h : J → Plane
  s : I → J → ℝ
  hs : ∀ i j, 0 < s i j
  a : I → J → ℝ
  ex : ∀ i, Exposed u L b (S i) d h (s i) (a i)

namespace Trial

abbrev Sample (B Ω : Type) := (Ω × LocalModel.ι B) × ℝ

variable [DecidableEq J] (T : Trial B p Ω I J)

section
omit [Fintype I]
abbrev full : Ultrafilter (Sample B Ω) :=
  tensor (flat B T.u) rear

abbrev zoom (z : Sample B Ω) := T.b z.1.1

abbrev scores (ω : Ω) : I → J → ℝ := fun i j => T.s i j / T.b ω

end

abbrev scene (z : Sample B Ω) := Rear.scene (T.L z.1.1) z.1.2 T.S T.d T.h z.2

abbrev raw := plain T.L T.b T.s

abbrev cost (M : Legs J I T.L) := multiCost T.u T.L T.S T.d T.h M

def diff (M : Legs J I T.L) (z : Sample B Ω) :=
  ((T.scene z).body (M z.1)).ord - ((T.scene z).body (T.raw z.1)).ord

variable [Costs]

def Valid (r : Sample B Ω → Report I J) : Prop :=
  ∀ᶠ z in T.full, (T.scene z).Good (T.scores z.1.1) (1/T.zoom z) (r z).n (r z).D

variable {T} {r : Sample B Ω → Report I J}

variable (T)

abbrev cut (z : Sample B Ω) := 1 / (T.zoom z)^2
abbrev logp (z : Sample B Ω) := log ((T.L z.1.1).av p.val)

def loss (r : Sample B Ω → Report I J) (j : J) (z : Sample B Ω) :=
  Scene.loss (r z).n ((r z).D j) (T.cut z) √(T.zoom z) (T.logp z)

end Trial
end OAI.NumberTheory.Beal.Degree
end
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

/-! ## Polar coefficients of the degree-twelve Klein form

In `Z (u P + v Q)` the coefficient of `u^(12-i) v^i` is the polar
coefficient times `choose(12,i)`, divided by seven when `i = 6`.
This is the basis of `Form`. Swapping `P` and `Q` gives the opposite slot.
-/

variable (P Q : Point)


/-- Candidate second vector in the frame constructed from a target solution. -/
def partner (P : Point) (a b : ℝ) : Point := add (dil a (WZ P)) (dil b (WY P))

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

def size (P : Point) : ℝ := max (|Z P| ^ 5) (|Y P| ^ 3)

structure ShortPair (P Q : Point) : Prop where
  det_sq : det P Q ^ 2 = 1
  low : 0.36 ≤ N P
  ordered : 0.999 * N P ≤ N Q
  centered : |dot P Q| ≤ 0.5 * N P

end
end OAI.NumberTheory.Beal.Edwards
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

/-! ### Initial masks -/

/-- Basic mask, covering indices `t < count` on the progression
`step*t-bias`. -/
def basic (i j q step bias count Z : Nat) : Nat :=
  copies q (count/q + 1) (row i j q step bias (Z.mod q))

/-! ### Exact test -/

/-- Run `p` on all set bit positions (plus `start`), splitting the set
by binary recursion; also checks that fuel suffices. -/
def allBits (p : Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec
    (fun start m => m.beq 0 || (m.beq 1 && p start))
    (fun b next start m =>
      let width := Nat.shiftLeft 1 b
      m.beq 0 ||
        (next start (m.land (low width)) &&
          next (start.add width) (m.shiftRight width)))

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

/-! ## Final tests on recovered forms -/

/-- Reject a value if it's degenerate, not primitive, or -(z^5+y^3) cannot be a
positive fourth power. -/
def rejectBody (zy : Diff × Diff) : Bool :=
  let z := zy.1
  let y := zy.2
  let d := (-(z^5 + y^3)).pos
  let r := root d
  z.mag.gcd y.mag != 1 || z.mag == 0 || y.mag == 0 || d == 0 ||
    (!(d.ble (r^4)) && !(((r+1)^4 : ℕ).ble d))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def reject : Diff × Diff → Bool := (fun (zy : Prod OAI.NumberTheory.Beal.Diff OAI.NumberTheory.Beal.Diff) ↦ Bool.or (Bool.or (Bool.or (Bool.or (Bool.not (@Decidable.rec (@Eq Nat (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1)) (fun (x : Decidable (@Eq Nat (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1))) ↦ Bool) (fun (h : @Eq Nat (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1) → False) ↦ Bool.false) (fun (h : @Eq Nat (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ @Eq Bool (Nat.beq (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1)) x → Decidable (@Eq Nat (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1))) (fun (h : @Eq Bool (Nat.beq (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1)) Bool.false) ↦ @Decidable.isFalse (@Eq Nat (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1)) (@Nat.ne_of_beq_eq_false (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1) h)) (fun (h : @Eq Bool (Nat.beq (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1)) Bool.true) ↦ @Decidable.isTrue (@Eq Nat (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1)) (@Nat.eq_of_beq_eq_true (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1) h)) (Nat.beq (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1)) (@Eq.refl Bool (Nat.beq (Nat.gcd (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1))) (nat_lit 1)))))) (@Decidable.rec (@Eq Nat (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0)) (fun (x : Decidable (@Eq Nat (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ @Eq Bool (Nat.beq (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0)) x → Decidable (@Eq Nat (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0))) (fun (h : @Eq Bool (Nat.beq (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0)) Bool.false) ↦ @Decidable.isFalse (@Eq Nat (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0)) (@Nat.ne_of_beq_eq_false (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0) h)) (fun (h : @Eq Bool (Nat.beq (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0)) Bool.true) ↦ @Decidable.isTrue (@Eq Nat (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0)) (@Nat.eq_of_beq_eq_true (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0) h)) (Nat.beq (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0)) (@Eq.refl Bool (Nat.beq (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 0)))))) (@Decidable.rec (@Eq Nat (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0)) (fun (x : Decidable (@Eq Nat (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ @Eq Bool (Nat.beq (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0)) x → Decidable (@Eq Nat (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0))) (fun (h : @Eq Bool (Nat.beq (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0)) Bool.false) ↦ @Decidable.isFalse (@Eq Nat (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0)) (@Nat.ne_of_beq_eq_false (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0) h)) (fun (h : @Eq Bool (Nat.beq (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0)) Bool.true) ↦ @Decidable.isTrue (@Eq Nat (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0)) (@Nat.eq_of_beq_eq_true (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0) h)) (Nat.beq (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0)) (@Eq.refl Bool (Nat.beq (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 0)))))) (@Decidable.rec (@Eq Nat (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0)) (fun (x : Decidable (@Eq Nat (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ @Eq Bool (Nat.beq (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0)) x → Decidable (@Eq Nat (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0))) (fun (h : @Eq Bool (Nat.beq (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0)) Bool.false) ↦ @Decidable.isFalse (@Eq Nat (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0)) (@Nat.ne_of_beq_eq_false (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0) h)) (fun (h : @Eq Bool (Nat.beq (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0)) Bool.true) ↦ @Decidable.isTrue (@Eq Nat (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0)) (@Nat.eq_of_beq_eq_true (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0) h)) (Nat.beq (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0)) (@Eq.refl Bool (Nat.beq (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (nat_lit 0)))))) (Bool.and (Bool.not (Nat.ble (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3)))) (Nat.pow (OAI.NumberTheory.Beal.Edwards.Search.root (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3))))) (nat_lit 4)))) (Bool.not (Nat.ble (Nat.pow (Nat.add (OAI.NumberTheory.Beal.Edwards.Search.root (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3))))) (nat_lit 1)) (nat_lit 4)) (Nat.sub (Nat.add (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub zy.1.2 zy.1.1) (nat_lit 5))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub zy.2.2 zy.2.1) (nat_lit 3)))) (Nat.add (Nat.pow (Nat.add (Nat.sub zy.1.1 zy.1.2) (Nat.sub zy.1.2 zy.1.1)) (nat_lit 5)) (Nat.pow (Nat.add (Nat.sub zy.2.1 zy.2.2) (Nat.sub zy.2.2 zy.2.1)) (nat_lit 3))))))))

/-- Box search after cheap tests. -/
def finish (v : Form Diff) : Bool :=
  let q := ht (eval v 0 1)
  content v != 1 ||
    16*q < ht (eval v (.nat 1) 0) ||
    16*ht (eval v (.nat 1) 1) < q ||
    16*ht (eval v (-Diff.nat 1) 1) < q ||
  loop 51 fun k =>
    let m : Diff := ⟨k,25⟩
    loop 16 fun n =>
      m.mag.gcd n != 1 || reject (eval v m n)

/-! ## Reconstructing from chart data -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def shear : Form Diff → Diff → Form Diff := (fun (v : OAI.NumberTheory.Beal.Edwards.Form OAI.NumberTheory.Beal.Diff) (a : OAI.NumberTheory.Beal.Diff) ↦
  let cse_0 := Nat.add v.7.2;
  let cse_1 := Nat.add v.7.1;
  let cse_2 := Nat.mul (nat_lit 7) v.1.1;
  let cse_3 := Nat.mul (nat_lit 7) v.1.2;
  let cse_4 := Nat.add (Nat.mul a.1 v.1.2) (Nat.mul a.2 v.1.1);
  let cse_5 := Nat.add (Nat.mul a.1 v.1.1) (Nat.mul a.2 v.1.2);
  let cse_6 := Nat.add (Nat.mul (nat_lit 2) v.2.1) cse_5;
  let cse_7 := Nat.add (Nat.mul (nat_lit 12) v.2.2) cse_4;
  let cse_8 := Nat.add (Nat.mul (nat_lit 10) v.2.1) cse_5;
  let cse_9 := Nat.add (Nat.mul (nat_lit 4) v.2.1) cse_5;
  let cse_10 := Nat.add (Nat.mul (nat_lit 5) v.2.1) cse_5;
  let cse_11 := Nat.add (Nat.mul (nat_lit 12) v.2.1) cse_5;
  let cse_12 := Nat.add (Nat.mul (nat_lit 11) v.2.2) cse_4;
  let cse_13 := Nat.add (Nat.mul (nat_lit 4) v.2.2) cse_4;
  let cse_14 := Nat.add (Nat.mul (nat_lit 8) v.2.2) cse_4;
  let cse_15 := Nat.add (Nat.mul (nat_lit 10) v.2.2) cse_4;
  let cse_16 := Nat.add (Nat.mul (nat_lit 11) v.2.1) cse_5;
  let cse_17 := Nat.add (Nat.mul (nat_lit 9) v.2.1) cse_5;
  let cse_18 := Nat.add (Nat.mul (nat_lit 7) v.2.2) cse_4;
  let cse_19 := Nat.add (Nat.mul (nat_lit 5) v.2.2) cse_4;
  let cse_20 := Nat.add (Nat.mul (nat_lit 8) v.2.1) cse_5;
  let cse_21 := Nat.add (Nat.mul (nat_lit 3) v.2.2) cse_4;
  let cse_22 := Nat.add (Nat.mul (nat_lit 9) v.2.2) cse_4;
  let cse_23 := Nat.add (Nat.mul (nat_lit 7) v.2.1) cse_5;
  let cse_24 := Nat.add (Nat.mul (nat_lit 3) v.2.1) cse_5;
  let cse_25 := Nat.add (Nat.mul (nat_lit 2) v.2.2) cse_4;
  let cse_26 := Nat.add (Nat.mul (nat_lit 42) v.2.2) (Nat.add (Nat.mul a.1 cse_3) (Nat.mul a.2 cse_2));
  let cse_27 := Nat.add (Nat.mul (nat_lit 42) v.2.1) (Nat.add (Nat.mul a.1 cse_2) (Nat.mul a.2 cse_3));
  let cse_28 := Nat.add (Nat.mul (nat_lit 6) v.3.2) (Nat.add (Nat.mul a.1 cse_13) (Nat.mul a.2 cse_9));
  let cse_29 := Nat.add (Nat.mul (nat_lit 6) v.3.1) (Nat.add (Nat.mul a.1 cse_9) (Nat.mul a.2 cse_13));
  let cse_30 := Nat.add (Nat.mul (nat_lit 45) v.3.2) (Nat.add (Nat.mul a.1 cse_15) (Nat.mul a.2 cse_8));
  let cse_31 := Nat.add (Nat.mul (nat_lit 45) v.3.1) (Nat.add (Nat.mul a.1 cse_8) (Nat.mul a.2 cse_15));
  let cse_32 := Nat.add (Nat.mul (nat_lit 10) v.3.2) (Nat.add (Nat.mul a.1 cse_19) (Nat.mul a.2 cse_10));
  let cse_33 := Nat.add (Nat.mul (nat_lit 21) v.3.1) (Nat.add (Nat.mul a.1 cse_23) (Nat.mul a.2 cse_18));
  let cse_34 := Nat.add (Nat.mul (nat_lit 66) v.3.2) (Nat.add (Nat.mul a.1 cse_7) (Nat.mul a.2 cse_11));
  let cse_35 := Nat.add (Nat.mul (nat_lit 3) v.3.1) (Nat.add (Nat.mul a.1 cse_24) (Nat.mul a.2 cse_21));
  let cse_36 := Nat.add (Nat.mul (nat_lit 10) v.3.1) (Nat.add (Nat.mul a.1 cse_10) (Nat.mul a.2 cse_19));
  let cse_37 := Nat.add (Nat.mul (nat_lit 3) v.3.2) (Nat.add (Nat.mul a.1 cse_21) (Nat.mul a.2 cse_24));
  let cse_38 := Nat.add (Nat.mul (nat_lit 55) v.3.1) (Nat.add (Nat.mul a.1 cse_16) (Nat.mul a.2 cse_12));
  let cse_39 := Nat.add (Nat.mul (nat_lit 21) v.3.2) (Nat.add (Nat.mul a.1 cse_18) (Nat.mul a.2 cse_23));
  let cse_40 := Nat.add (Nat.mul (nat_lit 66) v.3.1) (Nat.add (Nat.mul a.1 cse_11) (Nat.mul a.2 cse_7));
  let cse_41 := Nat.add (Nat.mul (nat_lit 55) v.3.2) (Nat.add (Nat.mul a.1 cse_12) (Nat.mul a.2 cse_16));
  let cse_42 := Nat.add (Nat.mul (nat_lit 36) v.3.2) (Nat.add (Nat.mul a.1 cse_22) (Nat.mul a.2 cse_17));
  let cse_43 := Nat.add (Nat.mul (nat_lit 28) v.3.1) (Nat.add (Nat.mul a.1 cse_20) (Nat.mul a.2 cse_14));
  let cse_44 := Nat.add (Nat.mul (nat_lit 28) v.3.2) (Nat.add (Nat.mul a.1 cse_14) (Nat.mul a.2 cse_20));
  let cse_45 := Nat.add (Nat.mul (nat_lit 36) v.3.1) (Nat.add (Nat.mul a.1 cse_17) (Nat.mul a.2 cse_22));
  let cse_46 := Nat.add (Nat.mul (nat_lit 105) v.3.2) (Nat.add (Nat.mul a.1 cse_26) (Nat.mul a.2 cse_27));
  let cse_47 := Nat.add (Nat.mul (nat_lit 105) v.3.1) (Nat.add (Nat.mul a.1 cse_27) (Nat.mul a.2 cse_26));
  let cse_48 := Nat.add (Nat.mul (nat_lit 56) v.4.2) (Nat.add (Nat.mul a.1 cse_44) (Nat.mul a.2 cse_43));
  let cse_49 := Nat.add (Nat.mul (nat_lit 10) v.4.1) (Nat.add (Nat.mul a.1 cse_36) (Nat.mul a.2 cse_32));
  let cse_50 := Nat.add (Nat.mul (nat_lit 4) v.4.1) (Nat.add (Nat.mul a.1 cse_29) (Nat.mul a.2 cse_28));
  let cse_51 := Nat.add (Nat.mul (nat_lit 220) v.4.1) (Nat.add (Nat.mul a.1 cse_40) (Nat.mul a.2 cse_34));
  let cse_52 := Nat.add (Nat.mul (nat_lit 165) v.4.1) (Nat.add (Nat.mul a.1 cse_38) (Nat.mul a.2 cse_41));
  let cse_53 := Nat.add (Nat.mul (nat_lit 10) v.4.2) (Nat.add (Nat.mul a.1 cse_32) (Nat.mul a.2 cse_36));
  let cse_54 := Nat.add (Nat.mul (nat_lit 165) v.4.2) (Nat.add (Nat.mul a.1 cse_41) (Nat.mul a.2 cse_38));
  let cse_55 := Nat.add (Nat.mul (nat_lit 35) v.4.1) (Nat.add (Nat.mul a.1 cse_33) (Nat.mul a.2 cse_39));
  let cse_56 := Nat.add (Nat.mul (nat_lit 84) v.4.1) (Nat.add (Nat.mul a.1 cse_45) (Nat.mul a.2 cse_42));
  let cse_57 := Nat.add (Nat.mul (nat_lit 56) v.4.1) (Nat.add (Nat.mul a.1 cse_43) (Nat.mul a.2 cse_44));
  let cse_58 := Nat.add (Nat.mul (nat_lit 4) v.4.2) (Nat.add (Nat.mul a.1 cse_28) (Nat.mul a.2 cse_29));
  let cse_59 := Nat.add (Nat.mul (nat_lit 84) v.4.2) (Nat.add (Nat.mul a.1 cse_42) (Nat.mul a.2 cse_45));
  let cse_60 := Nat.add (Nat.mul (nat_lit 120) v.4.1) (Nat.add (Nat.mul a.1 cse_31) (Nat.mul a.2 cse_30));
  let cse_61 := Nat.add (Nat.mul (nat_lit 35) v.4.2) (Nat.add (Nat.mul a.1 cse_39) (Nat.mul a.2 cse_33));
  let cse_62 := Nat.add (Nat.mul (nat_lit 220) v.4.2) (Nat.add (Nat.mul a.1 cse_34) (Nat.mul a.2 cse_40));
  let cse_63 := Nat.add (Nat.mul (nat_lit 120) v.4.2) (Nat.add (Nat.mul a.1 cse_30) (Nat.mul a.2 cse_31));
  let cse_64 := Nat.add (Nat.mul (nat_lit 140) v.4.1) (Nat.add (Nat.mul a.1 cse_47) (Nat.mul a.2 cse_46));
  let cse_65 := Nat.add (Nat.mul (nat_lit 140) v.4.2) (Nat.add (Nat.mul a.1 cse_46) (Nat.mul a.2 cse_47));
  let cse_66 := Nat.add (Nat.mul (nat_lit 210) v.5.2) (Nat.add (Nat.mul a.1 cse_63) (Nat.mul a.2 cse_60));
  let cse_67 := Nat.add (Nat.mul (nat_lit 495) v.5.1) (Nat.add (Nat.mul a.1 cse_51) (Nat.mul a.2 cse_62));
  let cse_68 := Nat.add (Nat.mul (nat_lit 70) v.5.2) (Nat.add (Nat.mul a.1 cse_48) (Nat.mul a.2 cse_57));
  let cse_69 := Nat.add (Nat.mul (nat_lit 5) v.5.1) (Nat.add (Nat.mul a.1 cse_49) (Nat.mul a.2 cse_53));
  let cse_70 := Nat.add (Nat.mul (nat_lit 35) v.5.2) (Nat.add (Nat.mul a.1 cse_61) (Nat.mul a.2 cse_55));
  let cse_71 := Nat.add (Nat.mul (nat_lit 126) v.5.2) (Nat.add (Nat.mul a.1 cse_59) (Nat.mul a.2 cse_56));
  let cse_72 := Nat.add (Nat.mul (nat_lit 330) v.5.1) (Nat.add (Nat.mul a.1 cse_52) (Nat.mul a.2 cse_54));
  let cse_73 := Nat.add (Nat.mul (nat_lit 126) v.5.1) (Nat.add (Nat.mul a.1 cse_56) (Nat.mul a.2 cse_59));
  let cse_74 := Nat.add (Nat.mul (nat_lit 495) v.5.2) (Nat.add (Nat.mul a.1 cse_62) (Nat.mul a.2 cse_51));
  let cse_75 := Nat.add (Nat.mul (nat_lit 70) v.5.1) (Nat.add (Nat.mul a.1 cse_57) (Nat.mul a.2 cse_48));
  let cse_76 := Nat.add (Nat.mul (nat_lit 210) v.5.1) (Nat.add (Nat.mul a.1 cse_60) (Nat.mul a.2 cse_63));
  let cse_77 := Nat.add (Nat.mul (nat_lit 330) v.5.2) (Nat.add (Nat.mul a.1 cse_54) (Nat.mul a.2 cse_52));
  let cse_78 := Nat.add (Nat.mul (nat_lit 35) v.5.1) (Nat.add (Nat.mul a.1 cse_55) (Nat.mul a.2 cse_61));
  let cse_79 := Nat.add (Nat.mul (nat_lit 5) v.5.2) (Nat.add (Nat.mul a.1 cse_53) (Nat.mul a.2 cse_49));
  let cse_80 := Nat.add (Nat.mul (nat_lit 105) v.5.2) (Nat.add (Nat.mul a.1 cse_65) (Nat.mul a.2 cse_64));
  let cse_81 := Nat.add (Nat.mul (nat_lit 105) v.5.1) (Nat.add (Nat.mul a.1 cse_64) (Nat.mul a.2 cse_65));
  let cse_82 := Nat.add (Nat.mul (nat_lit 462) v.6.1) (Nat.add (Nat.mul a.1 cse_72) (Nat.mul a.2 cse_77));
  let cse_83 := Nat.add (Nat.mul (nat_lit 126) v.6.1) (Nat.add (Nat.mul a.1 cse_73) (Nat.mul a.2 cse_71));
  let cse_84 := Nat.add (Nat.mul (nat_lit 126) v.6.2) (Nat.add (Nat.mul a.1 cse_71) (Nat.mul a.2 cse_73));
  let cse_85 := Nat.add (Nat.mul (nat_lit 21) v.6.2) (Nat.add (Nat.mul a.1 cse_70) (Nat.mul a.2 cse_78));
  let cse_86 := Nat.add (Nat.mul (nat_lit 252) v.6.1) (Nat.add (Nat.mul a.1 cse_76) (Nat.mul a.2 cse_66));
  let cse_87 := Nat.add (Nat.mul (nat_lit 462) v.6.2) (Nat.add (Nat.mul a.1 cse_77) (Nat.mul a.2 cse_72));
  let cse_88 := Nat.add (Nat.mul (nat_lit 792) v.6.2) (Nat.add (Nat.mul a.1 cse_74) (Nat.mul a.2 cse_67));
  let cse_89 := Nat.add (Nat.mul (nat_lit 792) v.6.1) (Nat.add (Nat.mul a.1 cse_67) (Nat.mul a.2 cse_74));
  let cse_90 := Nat.add (Nat.mul (nat_lit 21) v.6.1) (Nat.add (Nat.mul a.1 cse_78) (Nat.mul a.2 cse_70));
  let cse_91 := Nat.add (Nat.mul (nat_lit 56) v.6.1) (Nat.add (Nat.mul a.1 cse_75) (Nat.mul a.2 cse_68));
  let cse_92 := Nat.add (Nat.mul (nat_lit 252) v.6.2) (Nat.add (Nat.mul a.1 cse_66) (Nat.mul a.2 cse_76));
  let cse_93 := Nat.add (Nat.mul (nat_lit 56) v.6.2) (Nat.add (Nat.mul a.1 cse_68) (Nat.mul a.2 cse_75));
  let cse_94 := Nat.add (Nat.mul (nat_lit 42) v.6.1) (Nat.add (Nat.mul a.1 cse_81) (Nat.mul a.2 cse_80));
  let cse_95 := Nat.add (Nat.mul (nat_lit 42) v.6.2) (Nat.add (Nat.mul a.1 cse_80) (Nat.mul a.2 cse_81));
  let cse_96 := cse_1 (Nat.add (Nat.mul a.1 cse_90) (Nat.mul a.2 cse_85));
  let cse_97 := cse_0 (Nat.add (Nat.mul a.1 cse_85) (Nat.mul a.2 cse_90));
  let cse_98 := Nat.add (Nat.mul (nat_lit 4) v.7.1) (Nat.add (Nat.mul a.1 cse_91) (Nat.mul a.2 cse_93));
  let cse_99 := Nat.add (Nat.mul (nat_lit 12) v.7.2) (Nat.add (Nat.mul a.1 cse_84) (Nat.mul a.2 cse_83));
  let cse_100 := Nat.add (Nat.mul (nat_lit 4) v.7.2) (Nat.add (Nat.mul a.1 cse_93) (Nat.mul a.2 cse_91));
  let cse_101 := Nat.add (Nat.mul (nat_lit 132) v.7.1) (Nat.add (Nat.mul a.1 cse_89) (Nat.mul a.2 cse_88));
  let cse_102 := Nat.add (Nat.mul (nat_lit 30) v.7.1) (Nat.add (Nat.mul a.1 cse_86) (Nat.mul a.2 cse_92));
  let cse_103 := Nat.add (Nat.mul (nat_lit 66) v.7.1) (Nat.add (Nat.mul a.1 cse_82) (Nat.mul a.2 cse_87));
  let cse_104 := Nat.add (Nat.mul (nat_lit 12) v.7.1) (Nat.add (Nat.mul a.1 cse_83) (Nat.mul a.2 cse_84));
  let cse_105 := Nat.add (Nat.mul (nat_lit 30) v.7.2) (Nat.add (Nat.mul a.1 cse_92) (Nat.mul a.2 cse_86));
  let cse_106 := Nat.add (Nat.mul (nat_lit 132) v.7.2) (Nat.add (Nat.mul a.1 cse_88) (Nat.mul a.2 cse_89));
  let cse_107 := Nat.add (Nat.mul (nat_lit 66) v.7.2) (Nat.add (Nat.mul a.1 cse_87) (Nat.mul a.2 cse_82));
  let cse_108 := Nat.add (Nat.mul (nat_lit 120) v.8.2) (Nat.add (Nat.mul a.1 cse_105) (Nat.mul a.2 cse_102));
  let cse_109 := Nat.add (Nat.mul (nat_lit 792) v.8.2) (Nat.add (Nat.mul a.1 cse_106) (Nat.mul a.2 cse_101));
  let cse_110 := Nat.add (Nat.mul (nat_lit 120) v.8.1) (Nat.add (Nat.mul a.1 cse_102) (Nat.mul a.2 cse_105));
  let cse_111 := Nat.add (Nat.mul (nat_lit 8) v.8.1) (Nat.add (Nat.mul a.1 cse_98) (Nat.mul a.2 cse_100));
  let cse_112 := Nat.add (Nat.mul (nat_lit 36) v.8.2) (Nat.add (Nat.mul a.1 cse_99) (Nat.mul a.2 cse_104));
  let cse_113 := Nat.add (Nat.mul (nat_lit 330) v.8.2) (Nat.add (Nat.mul a.1 cse_107) (Nat.mul a.2 cse_103));
  let cse_114 := Nat.add (Nat.mul (nat_lit 792) v.8.1) (Nat.add (Nat.mul a.1 cse_101) (Nat.mul a.2 cse_106));
  let cse_115 := Nat.add (Nat.mul (nat_lit 330) v.8.1) (Nat.add (Nat.mul a.1 cse_103) (Nat.mul a.2 cse_107));
  let cse_116 := Nat.add (Nat.mul (nat_lit 36) v.8.1) (Nat.add (Nat.mul a.1 cse_104) (Nat.mul a.2 cse_99));
  let cse_117 := Nat.add (Nat.mul (nat_lit 8) v.8.2) (Nat.add (Nat.mul a.1 cse_100) (Nat.mul a.2 cse_98));
  let cse_118 := Nat.add (Nat.mul (nat_lit 45) v.9.1) (Nat.add (Nat.mul a.1 cse_110) (Nat.mul a.2 cse_108));
  let cse_119 := Nat.add (Nat.mul (nat_lit 45) v.9.2) (Nat.add (Nat.mul a.1 cse_108) (Nat.mul a.2 cse_110));
  let cse_120 := Nat.add (Nat.mul (nat_lit 495) v.9.1) (Nat.add (Nat.mul a.1 cse_114) (Nat.mul a.2 cse_109));
  let cse_121 := Nat.add (Nat.mul (nat_lit 165) v.9.1) (Nat.add (Nat.mul a.1 cse_115) (Nat.mul a.2 cse_113));
  let cse_122 := Nat.add (Nat.mul (nat_lit 9) v.9.2) (Nat.add (Nat.mul a.1 cse_112) (Nat.mul a.2 cse_116));
  let cse_123 := Nat.add (Nat.mul (nat_lit 165) v.9.2) (Nat.add (Nat.mul a.1 cse_113) (Nat.mul a.2 cse_115));
  let cse_124 := Nat.add (Nat.mul (nat_lit 495) v.9.2) (Nat.add (Nat.mul a.1 cse_109) (Nat.mul a.2 cse_114));
  let cse_125 := Nat.add (Nat.mul (nat_lit 9) v.9.1) (Nat.add (Nat.mul a.1 cse_116) (Nat.mul a.2 cse_112));
  let cse_126 := Nat.add (Nat.mul (nat_lit 55) v.10.2) (Nat.add (Nat.mul a.1 cse_123) (Nat.mul a.2 cse_121));
  let cse_127 := Nat.add (Nat.mul (nat_lit 10) v.10.1) (Nat.add (Nat.mul a.1 cse_118) (Nat.mul a.2 cse_119));
  let cse_128 := Nat.add (Nat.mul (nat_lit 220) v.10.1) (Nat.add (Nat.mul a.1 cse_120) (Nat.mul a.2 cse_124));
  let cse_129 := Nat.add (Nat.mul (nat_lit 10) v.10.2) (Nat.add (Nat.mul a.1 cse_119) (Nat.mul a.2 cse_118));
  let cse_130 := Nat.add (Nat.mul (nat_lit 220) v.10.2) (Nat.add (Nat.mul a.1 cse_124) (Nat.mul a.2 cse_120));
  let cse_131 := Nat.add (Nat.mul (nat_lit 55) v.10.1) (Nat.add (Nat.mul a.1 cse_121) (Nat.mul a.2 cse_123));
  let cse_132 := Nat.add (Nat.mul (nat_lit 66) v.11.1) (Nat.add (Nat.mul a.1 cse_128) (Nat.mul a.2 cse_130));
  let cse_133 := Nat.add (Nat.mul (nat_lit 11) v.11.2) (Nat.add (Nat.mul a.1 cse_126) (Nat.mul a.2 cse_131));
  let cse_134 := Nat.add (Nat.mul (nat_lit 11) v.11.1) (Nat.add (Nat.mul a.1 cse_131) (Nat.mul a.2 cse_126));
  let cse_135 := Nat.add (Nat.mul (nat_lit 66) v.11.2) (Nat.add (Nat.mul a.1 cse_130) (Nat.mul a.2 cse_128));
  let cse_136 := Nat.add (Nat.mul (nat_lit 12) v.12.2) (Nat.add (Nat.mul a.1 cse_135) (Nat.mul a.2 cse_132));
  let cse_137 := Nat.add (Nat.mul (nat_lit 12) v.12.1) (Nat.add (Nat.mul a.1 cse_132) (Nat.mul a.2 cse_135));
  @OAI.NumberTheory.Beal.Edwards.Form.mk OAI.NumberTheory.Beal.Diff v.1 (OAI.NumberTheory.Beal.Diff.mk (Nat.add v.2.1 cse_5) (Nat.add v.2.2 cse_4)) (OAI.NumberTheory.Beal.Diff.mk (Nat.add v.3.1 (Nat.add (Nat.mul a.1 cse_6) (Nat.mul a.2 cse_25))) (Nat.add v.3.2 (Nat.add (Nat.mul a.1 cse_25) (Nat.mul a.2 cse_6)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add v.4.1 (Nat.add (Nat.mul a.1 cse_35) (Nat.mul a.2 cse_37))) (Nat.add v.4.2 (Nat.add (Nat.mul a.1 cse_37) (Nat.mul a.2 cse_35)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add v.5.1 (Nat.add (Nat.mul a.1 cse_50) (Nat.mul a.2 cse_58))) (Nat.add v.5.2 (Nat.add (Nat.mul a.1 cse_58) (Nat.mul a.2 cse_50)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add v.6.1 (Nat.add (Nat.mul a.1 cse_69) (Nat.mul a.2 cse_79))) (Nat.add v.6.2 (Nat.add (Nat.mul a.1 cse_79) (Nat.mul a.2 cse_69)))) (OAI.NumberTheory.Beal.Diff.mk (cse_1 (Nat.add (Nat.mul a.1 cse_94) (Nat.mul a.2 cse_95))) (cse_0 (Nat.add (Nat.mul a.1 cse_95) (Nat.mul a.2 cse_94)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add v.8.1 (Nat.add (Nat.mul a.1 cse_96) (Nat.mul a.2 cse_97))) (Nat.add v.8.2 (Nat.add (Nat.mul a.1 cse_97) (Nat.mul a.2 cse_96)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add v.9.1 (Nat.add (Nat.mul a.1 cse_111) (Nat.mul a.2 cse_117))) (Nat.add v.9.2 (Nat.add (Nat.mul a.1 cse_117) (Nat.mul a.2 cse_111)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add v.10.1 (Nat.add (Nat.mul a.1 cse_125) (Nat.mul a.2 cse_122))) (Nat.add v.10.2 (Nat.add (Nat.mul a.1 cse_122) (Nat.mul a.2 cse_125)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add v.11.1 (Nat.add (Nat.mul a.1 cse_127) (Nat.mul a.2 cse_129))) (Nat.add v.11.2 (Nat.add (Nat.mul a.1 cse_129) (Nat.mul a.2 cse_127)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add v.12.1 (Nat.add (Nat.mul a.1 cse_134) (Nat.mul a.2 cse_133))) (Nat.add v.12.2 (Nat.add (Nat.mul a.1 cse_133) (Nat.mul a.2 cse_134)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add v.13.1 (Nat.add (Nat.mul a.1 cse_137) (Nat.mul a.2 cse_136))) (Nat.add v.13.2 (Nat.add (Nat.mul a.1 cse_136) (Nat.mul a.2 cse_137)))))

/-- Shear a chart form and undo scaling. We check exact division on two slots as a
cheap way to prune most of the extraneous candidates. -/
def recover (v : Form Diff) (d k : Diff) : Bool :=
  let w := shear v k
  w.a11.mag % d.mag^11 != 0 ||
  w.a12.mag % d.mag^12 != 0 ||
  finish (unscale w d)

/-! ## z = 0

Write b,c for slots 1 and 2. In this case we must have
1 ≤ b ≤ 300, y = -b², x = b³, |c| ≤ b and 4b ∣ 3c².
Use chart Y to recover the form.
-/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def frameY : ℕ → Form Diff := (fun (b : Nat) ↦ @OAI.NumberTheory.Beal.Edwards.Form.mk OAI.NumberTheory.Beal.Diff (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 0)) (nat_lit 0)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 0) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 0))) (nat_lit 0))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 0)) (nat_lit 0)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 0) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 0))) (nat_lit 0)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 1)) (nat_lit 0)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 1))) (Nat.pow b (nat_lit 3)))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 1)) (Nat.pow b (nat_lit 3))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 1) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 1))) (nat_lit 0)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 2)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4)
    (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 4)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 2))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 4)))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 2)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 4))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 2))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 4)))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 3)) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 3)))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 3))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 3))))
    (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 3)))))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 3)) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 3))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 3))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 3)))))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 4)) (Nat.add (Nat.mul (nat_lit 4) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 2))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))
    (nat_lit 3))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 2)))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 7)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 4))) (Nat.add (Nat.mul (nat_lit 4) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 2)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 2))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 7)))))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 4)) (Nat.add (Nat.mul (nat_lit 4) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 2)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3)
    (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 2))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 7))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 4))) (Nat.add (Nat.mul (nat_lit 4) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 2))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 2)))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 7)))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 5)) (Nat.add (Nat.mul (nat_lit 12) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2)
    (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (nat_lit 0)) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (nat_lit 0)))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 6)))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 5))) (Nat.add (Nat.mul (nat_lit 12) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (nat_lit 0)) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub
    (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (nat_lit 0)))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 6))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 6)))))))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 5)) (Nat.add (Nat.mul (nat_lit 12) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (nat_lit 0)) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (nat_lit 0)))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 6))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub
    (nat_lit 0) (nat_lit 0)) (nat_lit 6))))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 5))) (Nat.add (Nat.mul (nat_lit 12) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (nat_lit 0)) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (nat_lit 0)))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 6)))))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 6)) (Nat.add (Nat.add (Nat.mul (nat_lit 144) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))
    (nat_lit 6)))) (Nat.mul (nat_lit 196) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 5)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 5)))))) (Nat.mul (nat_lit 7) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 10)))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 6))) (Nat.add (Nat.add (Nat.mul (nat_lit 144) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6))) (Nat.mul (nat_lit 196) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 5))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0))
    (nat_lit 5))))))) (Nat.mul (nat_lit 7) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 10)))))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 6)) (Nat.add (Nat.add (Nat.mul (nat_lit 144) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6))) (Nat.mul (nat_lit 196) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 5))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 5))))))) (Nat.mul (nat_lit 7) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 10))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 6))) (Nat.add (Nat.add (Nat.mul (nat_lit 144) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (nat_lit 196) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub
    (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 5)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 5)))))) (Nat.mul (nat_lit 7) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 10)))))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 7)) (Nat.add (Nat.mul (nat_lit 52) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 4))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)))
    (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 4)))))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 9))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 9))))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 7))) (Nat.add (Nat.mul (nat_lit 52) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 4)))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 4))))) (Nat.add
    (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 9)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 9))))))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 7)) (Nat.add (Nat.mul (nat_lit 52) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 4)))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 4))))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 9)))) (Nat.mul
    (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 9)))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 7))) (Nat.add (Nat.mul (nat_lit 52) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 4))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 4)))))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 9))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 9))))))))) (OAI.NumberTheory.Beal.Diff.mk
    (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 8)) (Nat.add (Nat.add (Nat.mul (nat_lit 48) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 3))))) (Nat.mul (nat_lit 88) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 8))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 8))))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 13)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 8))) (Nat.add (Nat.add (Nat.mul (nat_lit 48) (Nat.add (Nat.mul (Nat.pow
    (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 3))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 3)))))) (Nat.mul (nat_lit 88) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 8)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 8)))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 13) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 13)))))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 8)) (Nat.add (Nat.add (Nat.mul (nat_lit 48) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub
    (nat_lit 0) (nat_lit 0))) (nat_lit 3))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 3)))))) (Nat.mul (nat_lit 88) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 8)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 8)))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 13) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 13))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 8))) (Nat.add (Nat.add (Nat.mul (nat_lit 48) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b
    (nat_lit 2)) (nat_lit 0)) (nat_lit 6))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 3))))) (Nat.mul (nat_lit 88) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 8))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 8))))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 13)))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 9)) (Nat.add (Nat.add (Nat.mul (nat_lit 432) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 2))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod
    (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 2)))))) (Nat.mul (nat_lit 136) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 7)))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 7)))))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 12) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 12)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub
    (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 12)))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 9))) (Nat.add (Nat.add (Nat.mul (nat_lit 432) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 2)))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 2))))) (Nat.mul (nat_lit 136) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))))
    (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 7))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 7))))))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 12))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 12) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 12)))))))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 9)) (Nat.add (Nat.add (Nat.mul (nat_lit 432) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 2)))) (Nat.mul (Nat.add (Nat.mul
    (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 2))))) (Nat.mul (nat_lit 136) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 7))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 7))))))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 12))) (Nat.mul (nat_lit 0) (Nat.mul
    (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 12) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 12))))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 9))) (Nat.add (Nat.add (Nat.mul (nat_lit 432) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 2))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 2)))))) (Nat.mul (nat_lit 136) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub
    (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 7)))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 7)))))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 12) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 12)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 12)))))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 10)) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 3456) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 9)) (nat_lit 0)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 9))) (nat_lit 0)))) (Nat.mul (nat_lit 1232) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0)
    (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 6))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 6))))))) (Nat.mul (nat_lit 200) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 11) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 11)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 11)))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 16) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 16))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 10))) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 3456) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 9)) (nat_lit 0)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod
    (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 9))) (nat_lit 0)))) (Nat.mul (nat_lit 1232) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 6)))))) (Nat.mul (nat_lit 200) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 11))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 11) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 11))))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 16))))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 10)) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 3456) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub
    (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 9)) (nat_lit 0)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 9))) (nat_lit 0)))) (Nat.mul (nat_lit 1232) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 6)))))) (Nat.mul (nat_lit 200) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 11))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 11) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 11))))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 16)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10)
    (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 10))) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 3456) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 9)) (nat_lit 0)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 9))) (nat_lit 0)))) (Nat.mul (nat_lit 1232) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 6))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 6))))))) (Nat.mul (nat_lit 200) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 11) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 11)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 11))))))
    (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 16) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 16))))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 11)) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 20736) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 9)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 9))))) (Nat.mul (nat_lit 3312) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 5)))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)))) (Nat.pow (Nat.add (Nat.sub
    (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 5)))))) (Nat.mul (nat_lit 280) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 10))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 10))))))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 15))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 15) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 15))))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 11) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 11))) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 20736) (Nat.add (Nat.mul
    (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 9))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 9)))))) (Nat.mul (nat_lit 3312) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 5))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 5))))))) (Nat.mul (nat_lit 280) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod
    (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 10)))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 10)))))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 15) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 15)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 15))))))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 11)) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 20736) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 9))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 9)))))) (Nat.mul (nat_lit 3312) (Nat.add (Nat.mul (Nat.add
    (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 5))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 5))))))) (Nat.mul (nat_lit 280) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 10)))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b
    (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 10)))))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 15) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 15)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 15)))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 11) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 11))) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 20736) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 9)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 9))))) (Nat.mul (nat_lit 3312) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod
    (nat_lit 5) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 5)))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 5)))))) (Nat.mul (nat_lit 280) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 10))) (Nat.mul (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3)))) (Nat.mul (nat_lit 0) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 10) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 10))))))) (Nat.add (Nat.mul (Nat.pow b (nat_lit 3)) (Nat.pow (Nat.add
    (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 15))) (Nat.mul (nat_lit 0) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 15) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 15))))))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 12)) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 98496) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 9)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 4)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 9))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 4))))) (Nat.mul (nat_lit 6992) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 9)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 9)))))) (Nat.mul (nat_lit 380)
    (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 14))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 14) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 14))))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 19)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 12) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2)) (nat_lit 12))) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 98496) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 9)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 4))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 9))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 4)))))) (Nat.mul (nat_lit 6992) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)) (Nat.pow (Nat.add (Nat.sub
    (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 9))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 9))))))) (Nat.mul (nat_lit 380) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 14) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 14)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 14)))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 19) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 19)))))) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 2) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 2))) (nat_lit 12)) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 98496) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 9)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 4))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow
    (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 9))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 4)))))) (Nat.mul (nat_lit 6992) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 9))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 9))))))) (Nat.mul (nat_lit 380) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 14) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 14)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 3))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 14)))))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 19) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 19))))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 12) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 2))
    (nat_lit 12))) (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 98496) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 9)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 4)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 9))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 4))))) (Nat.mul (nat_lit 6992) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 6)) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 9)))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0)) (nat_lit 6))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 9)))))) (Nat.mul (nat_lit 380) (Nat.add (Nat.mul (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (Nat.pow b (nat_lit 2))) (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))) (nat_lit 3)) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 14))) (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2))) (Nat.pow (Nat.sub (Nat.pow b (nat_lit 2)) (nat_lit 0))
    (nat_lit 3))) (Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 14) (nat_lit 2))) (Nat.pow (Nat.sub (nat_lit 0) (nat_lit 0)) (nat_lit 14))))))) (Nat.pow (Nat.add (Nat.sub (nat_lit 0) (nat_lit 0)) (Nat.sub (nat_lit 0) (nat_lit 0))) (nat_lit 19)))))))

def zeroCase (b : ℕ) : Bool :=
  let v := frameY b
  let d := -Diff.nat (2*b^2)
  loop (b+1) fun c =>
    (3*c^2) % (4*b) != 0 ||
    both c fun k => recover v d (-(b • k))

/-! ## z ≠ 0

For each Z₀ = |z|, sieve y' (equal to y if z < 0; -y otherwise) using
Z₀⁵ - y'³ = ±x². Since z ≠ 0, we can recover the form from chart Z and
b (slot 1) alone. Prune b using z*c = y+b² and the bound on |c|.
-/

def candidatesBody (x : ℕ) (y z : Diff) : Bool :=
  let v := frameZ (.nat x) y z
  let d := z.mag
  loop ((600+d)/2+1) fun b =>
    let t := (y + Diff.nat (b^2)).mag
    t % d != 0 || !(t.ble (d * (b+2*d))) ||
      both b (recover v z)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def candidates : ℕ → Diff → Diff → Bool :=
  (fun (x : Nat) (y z : OAI.NumberTheory.Beal.Diff) ↦ OAI.NumberTheory.Beal.Edwards.Search.loop (Nat.add (Nat.div (Nat.add (nat_lit 600) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 2)) (nat_lit 1)) fun (b : Nat) ↦ Bool.or (Bool.or (Bool.not (@Decidable.rec (@Eq Nat (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0)) (fun (x : Decidable (@Eq Nat (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ @Eq Bool (Nat.beq (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0)) x → Decidable (@Eq Nat (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0))) (fun (h : @Eq Bool (Nat.beq (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0)) Bool.false) ↦ @Decidable.isFalse (@Eq Nat (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0)) (@Nat.ne_of_beq_eq_false (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0) h)) (fun (h : @Eq Bool (Nat.beq (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0)) Bool.true) ↦ @Decidable.isTrue (@Eq Nat (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0)) (@Nat.eq_of_beq_eq_true (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0) h)) (Nat.beq (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0)) (@Eq.refl Bool (Nat.beq (Nat.mod (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1))) (nat_lit 0)))))) (Bool.not (Nat.ble (Nat.add (Nat.sub (Nat.add y.1 (Nat.pow b (nat_lit 2))) (Nat.add y.2 (nat_lit 0))) (Nat.sub (Nat.add y.2 (nat_lit 0)) (Nat.add y.1 (Nat.pow b (nat_lit 2))))) (Nat.mul (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)) (Nat.add b (Nat.mul (nat_lit 2) (Nat.add (Nat.sub z.1 z.2) (Nat.sub z.2 z.1)))))))) (OAI.NumberTheory.Beal.Edwards.Search.both b (OAI.NumberTheory.Beal.Edwards.Search.recover (OAI.NumberTheory.Beal.Edwards.Search.frameZ (OAI.NumberTheory.Beal.Diff.mk x (nat_lit 0)) y z) z)))

def test (y z : Diff) : Bool :=
  let a := -(z^5 + y^3)
  let d := a.pos
  let x := root (d^2)
  a.neg != 0 ||
    (x^2 < d && d < (x+1)^2) ||
    (x^2 == d && candidates x y z)

def mask (z : ℕ) : ℕ :=
  Pair.sift (fun q => Pair.basic 2 3 (max 1 q) 1 90000 180001 (z^5))
    mods (Pair.low 180001)

def bothTests (z t : ℕ) : Bool :=
  let y : Diff := ⟨t,90000⟩
  test y (-Diff.nat z) && test (-y) (.nat z)

def nonzeroCase (z : ℕ) : Bool :=
  Pair.allBits (bothTests z) 18 0 (mask z)

end OAI.NumberTheory.Beal.Edwards.Search
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_PriceAt
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K]

theorem soft_scale {I : Type*} [Fintype I]
    (w : ℝ) (f : I → WithBot ℝ) {a : ℝ} (ha : 0 < a) :
    scaleBot a (soft w f) = soft (a*w) (fun i => scaleBot a (f i)) := by
  by_cases hw : w = 0
  · rw [hw, mul_zero, soft_zero, soft_zero]
    generalize (Finset.univ : Finset I) = s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, (scaleBot_mono ha.le).map_sup, ih]
  simp only [soft, ite_eq_right hw, ite_eq_right (mul_ne_zero ha.ne' hw), scaleBot_scaleBot,
    mul_inv_rev, inv_mul_cancel_right₀ ha.ne']

theorem logBot_pow {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    logBot (x ^ a) = scaleBot a (logBot x) := by
  rcases hx.eq_or_lt with hx | hx
  · subst x; simp [Real.zero_rpow ha.ne']
  simp only [logBot, ite_eq_right hx.ne', ite_eq_right (Real.rpow_pos_of_pos hx a).ne', Real.log_rpow hx,
    scaleBot_coe]

open scoped RealInnerProductSpace in
theorem width_scale [DecidableEq Plane]
    (s : Finset Plane) {g : ℝ} (hg : 0 ≤ g) :
    Flat.width (s.image (g • ·)) = g * Flat.width s := by
  by_cases hs : s.Nonempty
  · rw [Flat.width, dite_eq_left (hs.image _), Flat.width, dite_eq_left hs, mul_left_comm g,
      ← MeasureTheory.integral_const_mul g]
    simp only [Finset.sup'_image, Function.comp_def, real_inner_smul_right, Finset.mul₀_sup' hg]
  simp [Flat.width, hs]

def priceScale {v : AbsoluteValue K ℝ} (P : PlanePrice v) {g : ℝ} (hg : 0 < g) :
    PlanePrice (powAbs v P.ultra (inv_pos.mpr hg)) where
  val L T := scaleBot g⁻¹ (P.val (L.map (g • ·)) T)
  ultra := powAbs_ultra _ _ _
  val_eq_bot := by intros; rw [scaleBot_eq_bot, P.val_eq_bot]
  val_tmul L M T U := by rw [Layout.map_prod, P.val_tmul, scaleBot_add]
  val_smul L c T := by
    rw [P.val_smul, powAbs_apply, logBot_pow (v.nonneg _) (inv_pos.mpr hg), scaleBot_add]
  mono_kernel hf hi h := by
    apply scaleBot_mono (inv_nonneg.mpr hg.le)
    apply P.mono_kernel _ _ h
    · rw [← Layout.map_prod]
      exact hf.map _
    · exact fun i => (powAbs_le_one ..).mp (hi i)
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  direct {X I} _ _ {s L T} hs hL hT := by
    classical
    change scaleBot g⁻¹ (P.val (L.map (g • ·)) (∑ i, T i)) = _
    rw [P.direct (hs.image (g • ·)) _, soft_scale _ _ (inv_pos.mpr hg),
      width_scale _ hg.le, inv_mul_cancel_left₀ hg.ne']
    · intro a ha i j x y hr
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact hT b hb i j x y (hr b rfl)
    · rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL

namespace Cone.PriceAt
variable (p : PriceAt K) {g : ℝ} (hg : 0 < g)

/-- Use bigger units for both valuation and price. -/
def scale (p : PriceAt K) {g : ℝ} (hg : 0 < g) : PriceAt K where
  av := powAbs p.av p.ultra (inv_pos.mpr hg)
  price := priceScale p.price hg
  onto x hx := by
    obtain ⟨u, hu⟩ := p.onto _ (Real.rpow_pos_of_pos hx g)
    exact ⟨u, by rw [powAbs_apply, hu, ← Real.rpow_mul hx.le,
      mul_inv_cancel₀ hg.ne', Real.rpow_one]⟩

theorem scale_av (x : K) :
    (p.scale hg).av x = p.av x ^ g⁻¹ := powAbs_apply _ p.ultra (inv_pos.mpr hg) x

@[simp] theorem scale_int : (p.scale hg).int = p.int := by
  ext x
  exact powAbs_le_one _ p.ultra (inv_pos.mpr hg) x

end Cone.PriceAt
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_System
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.Transcendence.Arith Cone Filter Topology

variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B]

namespace Arena
variable (a : Arena A B)

variable {ν : Type} [Finite ν]

def Generic (p : PriceAt B) := ∀ r n, p.av (a.var r n) = Real.exp (-r)

end Arena

/-- A common Gauss arena, one cold price, and a thermal law over every finite place
and temperature. Only positive temperatures are used. -/
structure System (i : K →+* A) where
  B : Type
  [field : Field B]
  [charZero : CharZero B]
  arena : Arena A B
  cold : PriceAt B
  Ω : FinPlace K → ℝ → Type
  lab : ∀ {v t}, Ω v t → PriceAt B
  mean : ∀ v t, Mean (Ω v t)
  cold_emb (x : A) : cold.av (arena.emb x) = OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV A x
  av_base {v : FinPlace K} {t : ℝ} (ht : 0 < t) (s : Ω v t) (x : K) :
    (lab s).av (arena.emb (i x)) = v.abv x ^ t
  generic_cold : arena.Generic cold
  generic_lab {v t} (s : Ω v t) : arena.Generic (lab s)

attribute [instance] System.field System.charZero

variable {i : K →+* A}

/-- A simultaneous zoom: outer ultrafilter, chosen vanishing-temperature samples,
and mean spaces of thermal sample sequences. -/
structure Zoom (S : System i) where
  I : Type
  U : Ultrafilter I
  b : I → ℕ
  b_pos (j) : 0 < b j
  tendsto_b : Tendsto b U atTop
  /-- Simulating cold by vanishing temperatures. -/
  t : I → ℝ
  t_pos (j) : 0 < t j
  tendsto_t : Tendsto (fun j => b j * t j) U (𝓝 0)
  cold : ∀ v j, S.Ω v (t j)
  calm_cold {v : FinPlace K} (f : ℕ → ∀ r, S.Ω v r → ℝ)
      (hb : ∀ n, 0 < n → ∀ r, 0 < r → Mean.Bdd (f n r))
      (h0 : ∀ n, 0 < n → ∀ r, 0 < r → ∀ s, 0 ≤ f n r s)
      (h : ∀ n, 0 < n → Tendsto (fun r => S.mean v r (f n r)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun j => f (b j) (t j) (cold v j)) U (𝓝 0)
  /-- Thermal zoom at parameter κ. -/
  Z : FinPlace K → ℝ → Type
  pr : ∀ {v κ}, Z v κ → ∀ j, S.Ω v (κ / b j)
  mean : ∀ v κ, Mean (Z v κ)
  calm {v κ} (z : Z v κ) (f : ∀ n : ℕ, S.Ω v (κ / n) → ℝ)
      (hb : ∀ n, 0 < n → Mean.Bdd (f n))
      (h0 : ∀ n, 0 < n → ∀ s, 0 ≤ f n s)
      (h : Tendsto (fun n => S.mean v _ (f n)) atTop (𝓝 0)) :
    Tendsto (fun j => f (b j) (pr z j)) U (𝓝 0)
  fatou {v κ} (f : ∀ j, S.Ω v (κ / b j) → ℝ)
      (hb : ∀ j, Mean.Bdd (f j)) (h0 : ∀ j s, 0 ≤ f j s)
      {g : Z v κ → ℝ} (hg : Mean.Bdd g)
      (h : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in U, g z ≤ f j (pr z j) + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in U, mean v κ g ≤ S.mean v _ (f j) + ε

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Lift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A B : Type} [Field A] [Field B]
variable {ν X : Type}

/-- A price on the arena is good if variables have the desired valuations
and coefficient extraction from a polynomial tensor is cheap. -/
structure Good (a : Arena A B) (p : PriceAt B) : Prop where
  inj {ν : Type} [Finite ν] (w : ν → ℝ) : Function.Injective (a.eval w)
  generic : a.Generic p
  lower {ν X : Type} [Finite ν] [Finite X]
    (w : ν → ℝ) {L : Layout Plane X} {s : Finset Plane} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)}
    (hD : ∀ x, (P x).support ⊆ D) {d} (hd : coeff P d ≠ 0) :
    p.price.real L (a.emb ∘ coeff P d) - wt d w ≤
      p.price.real L (a.eval w ∘ P) + Flat.width s * Real.log D.card

/-- Ability to extend prices while preserving boundedness of sets of absolute values. -/
def Extending (a : Arena A B) : Prop :=
  ∀ f : A → ℝ, ∃ g : B → ℝ,
    ∀ (v : AbsoluteValue A ℝ) (P : PlanePrice v),
      (∀ x, v x ≤ f x) →
      DenseRange (fun x : Aˣ => Real.log (v x)) →
      ∃ p : PriceAt B, Good a p ∧
        (∀ y, p.av y ≤ g y) ∧
        (∀ x, p.av (a.emb x) = v x) ∧
        ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
          p.price.real L (a.emb ∘ T) = P.real L T

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Core
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Intermediate product formula apparatus

A Gauss system satisfying the product formula inequality for constant tensors.
-/

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith

variable {A B K : Type} [Field A] [Field B] [Field K] [NumberField K]

/-- Comparison on integral constant tensors. -/
def Dominates (a : Arena A B) (p : PriceAt B) (b : Arena A B) (q : PriceAt B) :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → A},
    (∀ x, IsIntegral ℤ (T x)) →
    q.price.real L (b.emb ∘ T) ≤ p.price.real L (a.emb ∘ T)

open scoped BigOperators

structure Core {i : K →+* A} (S : System i) : Prop where
  cold_good : Good S.arena S.cold
  good {v t} (s : S.Ω v t) : Good S.arena (S.lab s)
  dom {v t} (s : S.Ω v t) : Dominates S.arena S.cold S.arena (S.lab s)
  hom {X : Type} [Finite X] (L : Layout Plane X) {T : X → A}
      (h : ∀ x, IsIntegral ℤ (T x)) {g : ℝ} (hg : 0 < g) :
    (S.cold.scale hg).price.real L (S.arena.emb ∘ T) =
    S.cold.price.real L (S.arena.emb ∘ T)
  regular (v t) : ∃ _ : TopologicalSpace (S.Ω v t), CompactSpace (S.Ω v t) ∧
    (S.mean v t).Regular ∧
    ∀ {X : Type} [Finite X] (L : Layout Plane X) (T),
      Continuous (fun s : S.Ω v t => (S.lab s).price.real L T)
  pf {X : Type} [Fintype X] (L : Layout Plane X) {T : X → A}
     (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {M} (h : Arch i T M)
     (V : Finset (FinPlace K)) {t} (ht : 0 < t) :
    ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
      S.cold.price.real L (S.arena.emb ∘ T) - (S.lab s).price.real L (S.arena.emb ∘ T)) ≤
      t * 𝔼 σ, M σ

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_ProductFormula
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

/-- A thermal sample above a fixed place of K.
`av` is the valuation *with* the parameter included. -/
structure Sample (H : ColdPrice A) (i : K →+* A) (t : ℝ) (v : FinPlace K) where
  av : AbsoluteValue A ℝ
  price : PlanePrice av
  av_map (x : K) : av (i x) = v.abv x ^ t
  upper {X : Type} [Finite X] (L : Layout Plane X) {T : X → A} (h : ∀ x, av (T x) ≤ 1) :
    price.val L T ≤ H.val L T

end ColdPrice

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Box
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Compact box of prices

For a bounded range of temperatures, a compact space of good lifts can
accommodate all samples. This uses a small model in `Type`.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis Cone OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor

variable {A B K X : Type} [Field A] [Field B] [Field K] [NumberField K]

structure Box (H : ColdPrice A) (a : Arena A B) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  lab : Ω → PriceAt B
  good (s : Ω) : Good a (lab s)
  upper (s : Ω) {X : Type} [Finite X] (L : Layout Plane X)
      {T : X → A} (hT : ∀ x, IsIntegral ℤ (T x)) :
    (lab s).price.real L (a.emb ∘ T) ≤ H.real L T
  continuous_av (x : B) : Continuous (fun s => (lab s).av x)
  continuous_price {X : Type} [Finite X] (L : Layout Plane X) (T : X → B) :
    Continuous (fun s => (lab s).price.real L T)

attribute [instance] Box.top Box.compact

variable {H : ColdPrice A} {a : Arena A B} {i : K →+* A} {t : ℝ} {v : FinPlace K}

@[expose] def Box.Covers (b : Box H a) (i : K →+* A) (v : FinPlace K) (t : ℝ) :=
  ∀ p : H.Sample i t v,
    ∃ s : b.Ω, (∀ x, (b.lab s).av (a.emb x) = p.av x) ∧
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
        (b.lab s).price.real L (a.emb ∘ T) = p.price.real L T

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Coefficients
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]

/-- Polynomial tensor price. -/
def poly (a : Arena A B) (p : PriceAt B) (L : Layout Plane X)
    (P : X → MvPolynomial ν A) (w : ν → ℝ) :=
  p.price.real L (a.eval w ∘ P)

variable {P : X → MvPolynomial ν A} {L : Layout Plane X}

/-- Witness: lower coefficient-price estimate at every good price. -/
structure PowerCoeff (L : Layout Plane X) (P : X → MvPolynomial ν A)
    (ε : ℝ) (n : ℕ) (d : ν →₀ ℕ) : Prop where
  pos : 0 < n
  ne : coeff (tpow P n) d ≠ 0
  le {B : Type} [Field B] {a : Arena A B} {p : PriceAt B} (hg : Good a p) (w) :
    p.price.real (L.pow n) (a.emb ∘ coeff (tpow P n) d) - wt d w ≤
      n * poly a p L P w + n * ε

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Trial
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Cone.Body.instAdd _root_.OAI.NumberTheory.Beal.Cone.Body.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Body.instZero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators

structure Trial (A ν X : Type) [Field A] where
  env : Env X
  tap : View Plane X
  S : Type
  idx : S → Type
  [finS : Fintype S]
  [finIdx : ∀ s, Finite (idx s)]
  site : S → Plane
  coeff : ∀ s, idx s → X → MvPolynomial ν A
  sep : ∀ x y, (∀ a, tap.rel a x y) → x = y
  unit : ∀ s, ∃ k, ∀ x, coeff s k x = 1
  integral : ∀ s k x, coeff s k x ∈ intPoly ν A

namespace Trial

attribute [instance] finS finIdx

variable {A B K ν X : Type} [Field A] [Field B] [Field K]
variable (T : Trial A ν X)

instance instNonemptyIdx (s : T.S) : Nonempty (T.idx s) := (T.unit s).nonempty

def scale (g : ℝ) : Trial A ν X :=
  { T with
    site := fun s => g • T.site s
    tap := T.tap.map (g • ·)
    sep := fun x y h => T.sep x y (fun a => h (g • a) a rfl) }

def dim : ℝ := Real.log (Nat.card X) + ∑ s, Real.log (Nat.card (T.idx s))

/-- An archimedean bound on geometric mean over assignments and sign copies,
uniform on a torus; can vary with embedding of the base field. -/
def Arch [Fintype X] (i : K →+* A)
    (radius : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ)
    {J : Type} [Fintype J] (sign : J → ν → Bool) : Prop :=
  ∀ (σ : A →+* ℂ) (z : ν → ℂ),
    (∀ v, ‖z v‖ = Real.exp (radius (σ.comp i) v)) →
    ∃ b : J → X → ℝ,
      (∀ j x (k : ∀ s, T.idx s),
        (∏ s, ‖MvPolynomial.eval₂Hom σ
          (fun v => if sign j v then -z v else z v) (T.coeff s (k s) x)‖) ≤ Real.exp (b j x)) ∧
      (𝔼 j, 𝔼 x, b j x) ≤ M (σ.comp i)

variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : ν → ℝ) (s : T.S)

def leg : Leg p.lab X :=
  Leg.span _ (fun k x => a.eval w (T.coeff s k x)) (by
    obtain ⟨k,hk⟩ := T.unit s
    apply Submodule.subset_span
    exact ⟨k, funext fun x => by dsimp only; rw [hk, map_one]; rfl⟩)

end Trial
end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Valid
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators

variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B] {i : K →+* A}
variable {ν X : Type} [Finite ν] [Finite X]

namespace Trial

variable (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

def body : Body p.lab X :=
  Body.view p.lab T.tap + ∑ s, (T.leg a p w s).atSite (T.site s)

def price : ℝ := (T.body a p w).cost T.env

end Trial

namespace System

def coldPrice (S : System i) (T : Trial A ν X) (w : ν → ℝ) :=
  T.price S.arena S.cold w

def loss (S : System i) (T : Trial A ν X) (w : ν → ℝ) {v t} (s : S.Ω v t) :=
  S.coldPrice T w - T.price S.arena (S.lab s) w

structure Valid (S : System i) : Prop where
  hom {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
      (T : Trial A ν X) (w : ν → ℝ) {g : ℝ} (hg : 0 < g) :
    S.coldPrice (T.scale g) (g • w) = g * S.coldPrice T w
  nonneg {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
      (T : Trial A ν X) (w) {v t} (ht : 0 < t) (s : S.Ω v t) :
    0 ≤ S.loss T w s
  bdd {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
      (T : Trial A ν X) (w) (v) {t} (ht : 0 < t) :
    Mean.Bdd (S.loss T w : S.Ω v t → ℝ)
  bound {ν X : Type} [Finite ν] [Finite X] [Nonempty X] (T : Trial A ν X) (v) :
    ∃ C : ℝ, ∀ w, ∀ t, 0 < t → S.mean v t (S.loss T w) ≤ t * C
  pf {ν X : Type} [Finite ν] [Fintype X] [Nonempty X]
      (T : Trial A ν X) (w : ν → ℝ) (V : Finset (FinPlace K))
      {t} (ht : 0 < t)
      (M : (K →+* ℂ) → ℝ) (w₁ w₂ : (K →+* ℂ) → ν → ℝ)
      (q : ℝ) (hq : 0 ≤ q)
      {J : Type} [Fintype J] [Nonempty J] (sign : J → ν → Bool)
      (h : T.Arch i
        (fun σ j => (w₁ σ j - w j + q * (w₂ σ j - w j)) / t) M sign) :
    ∑ v ∈ V, v.place.weight * S.mean v t (S.loss T w) ≤
      𝔼 σ, (t * (M σ + T.dim)
        + (S.coldPrice T (w₁ σ) - S.coldPrice T w)
        + q * (S.coldPrice T (w₂ σ) - S.coldPrice T w))

end System

def Existence : Prop :=
  ∀ {K A : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A] (i : K →+* A),
    ∃ S : System i, S.Valid

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Scale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Scaling trials
-/

set_option autoImplicit false

section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Tensor Cone OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

variable {A B ν X : Type} [Field A] [Field B]

/-- Two bodies can use the same generating family before re-placement. -/
def MatchBody {p q : PriceAt B} (b : Body p.lab X) (c : Body q.lab X) : Prop :=
  ∃ t : Fam B X, b.Gen t ∧ c.Gen t

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_PolynomialFormula
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped BigOperators

structure Params (K ν : Type) [Field K] [NumberField K] where
  V : Finset (FinPlace K)
  t : ℝ
  ht : 0 < t
  w : ν → ℝ
  w₁ : (K →+* ℂ) → ν → ℝ
  w₂ : (K →+* ℂ) → ν → ℝ
  q : ℝ
  hq : 0 ≤ q

variable {K A ν : Type} [Field K] [NumberField K] [Field A]
  {i : K →+* A}

def Params.radius (d : Params K ν) (σ : K →+* ℂ) (j : ν) :=
  (d.w₁ σ j - d.w j + d.q * (d.w₂ σ j - d.w j)) / d.t

abbrev Profile (S : System i) (ν : Type) :=
  PriceAt S.B → (ν → ℝ) → ℝ

/-- product formula inequality anchored at `c` (typically the distinguished cold price).
The profile `f` specifies prices at different weights. -/
def PolynomialFormula (S : System i) (d : Params K ν)
    (M : (K →+* ℂ) → ℝ) (f : Profile S ν) (c : ℝ) : Prop :=
  ∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s => c - f (S.lab s) d.w) ≤
    𝔼 σ, (d.t * M σ + (f S.cold (d.w₁ σ) - c) + d.q * (f S.cold (d.w₂ σ) - c))

variable {S : System i} {d : Params K ν} {M : (K →+* ℂ) → ℝ}
variable {f g : Profile S ν} {c b : ℝ}

def Bounded (S : System i) (f : Profile S ν) :=
  ∀ v t w, Mean.Bdd (fun s : S.Ω v t => f (S.lab s) w)

namespace System

variable {X : Type} [Finite X]

def monProf (S : System i) (L : Layout Plane X)
    (T : X → A) (m : ν →₀ ℕ) : Profile S ν :=
  fun p w => p.price.real L (S.arena.emb ∘ T) - wt m w

def polyProf (S : System i) [Finite ν] (L : Layout Plane X)
    (P : X → MvPolynomial ν A) : Profile S ν :=
  fun p => poly S.arena p L P

end System

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_TensorTrials
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Tensor presentations of trials and batches

Place tap labels alongside tensor products of trial coefficients; the total
over assignments is the polynomial tensor used at a finite rear stage.
For batches take products first and sum only over prescribed assignment words.
-/

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis

variable {A B ν X : Type} [Field A] [Field B]
    (T : Trial A ν X)

abbrev gears : Fam (MvPolynomial ν A) X :=
  Fam.tpi (fun s => .atom (T.site s) (T.coeff s))

variable [Finite X] (R : Rows X) (r : ℝ)

def listen : View Plane X := T.tap ⊔ R.backs r

def tape : Fam (MvPolynomial ν A) X :=
  (Fam.view _ (T.listen R r)).tmul T.gears

variable {n : ℕ}

def batchTape (s : Finset (Fin n → X)) :=
  (T.tape R r).batch s

end OAI.NumberTheory.Beal.Gauss.Trial
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Dominance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Stages of the trials

Dominance, homogeneity and convergence in mean.
-/

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone Filter Topology

variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]
    {i : K →+* A} [Finite ν] [Finite X] (T : Trial A ν X)

def Trial.stage (a : Arena A B) (R : Rows X) (r : ℝ) (p : PriceAt B) (w : ν → ℝ) :=
  ((T.body a p w).backed R r).ord - r * R.base

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_LocalModel_Construction
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel

open Cone Filter Polynomial
open scoped Classical

namespace Construction

section

variable {B : Type} [Field B] (p : Nat.Primes) (P : PriceAt B)
variable {S : Subring B}

def ball (hS : S ≤ P.int) (n : ℕ) : Ideal S where
  carrier := {x | P.av x ≤ P.av p.val ^ n}
  add_mem' {x y} hx hy := (P.ultra (x : B) y).trans (max_le hx hy)
  zero_mem' := (map_zero P.av).le.trans (pow_nonneg (P.av.nonneg _) _)
  smul_mem' r x hx := (map_mul P.av (r : B) x).le.trans <|
    (mul_le_of_le_one_left (P.av.nonneg _) (hS r.property)).trans hx

abbrev RingAt (hS : S ≤ P.int) (n : ℕ) := S ⧸ ball p P hS n

abbrev π (hS : S ≤ P.int) (n : ℕ) : S →+* RingAt p P hS n :=
  Ideal.Quotient.mk (ball p P hS n)

theorem aeval_zero (hS : S ≤ P.int) (n : ℕ) (x : S) (f : ℤ[X]) :
    aeval (π p P hS n x) f = 0 ↔ P.av (aeval (x : B) f) ≤ P.av p.val ^ n := by
  change aeval ((π p P hS n).toIntAlgHom x) f = 0 ↔
    P.av (aeval (S.subtype.toIntAlgHom x) f) ≤ _
  rw [aeval_algHom_apply, aeval_algHom_apply]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem cast_pow (hS : S ≤ P.int) (n : ℕ) :
    ((p.val ^ n : ℕ) : RingAt p P hS n) = 0 := by
  rw [← map_natCast (π p P hS n)]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change P.av (((p.val ^ n : ℕ) : S) : B) ≤ P.av p.val ^ n
  simp

def scalars : Subring B :=
  ((integralClosure ℤ (RingAt p P le_rfl 1)).toSubring.comap (π p P le_rfl 1)).map
    P.int.subtype

theorem scalars_le_int : scalars p P ≤ P.int := by
  rintro x ⟨x, -, rfl⟩
  exact x.property

theorem alg_mem [CharZero B] {x : B}
    (hx : P.av x ≤ 1) (ha : IsAlgebraic ℚ x) :
    x ∈ scalars p P := by
  obtain ⟨f, hf, he⟩ := primitive ha
  let y : P.int := ⟨x, hx⟩
  have hzero : (p.val : RingAt p P le_rfl 1) = 0 := by
    simpa using cast_pow p P le_rfl 1
  refine ⟨y, integral_of_primitive p.property hzero (x := π p P le_rfl 1 y) hf ?_, rfl⟩
  refine (aeval_zero p P le_rfl 1 y f).mpr ?_
  change P.av (aeval x f) ≤ _
  rw [he, map_zero]
  exact pow_nonneg (P.av.nonneg _) _

theorem lt_mem [CharZero B] {x : B}
    (hx : P.av x < 1) : x ∈ scalars p P := by
  have hp := P.av.pos (Nat.cast_ne_zero.mpr p.property.ne_zero)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp hx
  let y : P.int := ⟨x, hx.le⟩
  refine ⟨y, ?_, rfl⟩
  change IsIntegral ℤ (π p P le_rfl 1 y)
  refine ⟨X ^ k, monic_X_pow _, ?_⟩
  refine (aeval_zero p P le_rfl 1 y (X ^ k)).mpr ?_
  simpa using hk.le

theorem integral (hS : S ≤ P.int) (h : S ≤ scalars p P)
    (n : ℕ) (x : S) : IsIntegral ℤ (π p P hS n x) := by
  obtain ⟨y, hy, he⟩ := h x.property
  change (y : B) = x at he
  change IsIntegral ℤ (π p P le_rfl 1 y) at hy
  obtain ⟨f, hf, hy⟩ := hy
  have hh := (aeval_zero p P le_rfl 1 y f).mp hy
  rw [pow_one, he] at hh
  refine ⟨f ^ n, hf.pow _, ?_⟩
  refine (aeval_zero p P hS n x (f ^ n)).mpr ?_
  rw [map_pow, map_pow]
  exact pow_le_pow_left₀ (P.av.nonneg _) hh n

theorem finite (hS : S ≤ P.int) (h : S ≤ scalars p P)
    [Algebra.FiniteType ℤ S] (n : ℕ) :
    Finite (RingAt p P hS n) :=
  finite_of_cover (π p P hS n) Ideal.Quotient.mk_surjective
    (integral p P hS h n) _ (pow_ne_zero n p.property.ne_zero)
    (cast_pow p P hS n)

end
end Construction

open Construction

variable {B : Type} [Field B] [CharZero B]

theorem exists_of_price (p : Nat.Primes) (P : PriceAt B) (hp : P.av p.val < 1)
    (halg : Nonempty (AlgebraicClosure ℚ →+* B)) (base : Finset B) :
    ∃ L : LocalModel B p, L.toPriceAt = P ∧ ∀ x ∈ base, x ∈ L.O → ∀ i, x ∈ L.S i := by
  let O := scalars p P
  let s (i : ι B) := ((base : Set B) ∪ ((fun f : ℕ → B => f (prec i)) '' i.2)) ∩ O
  have hs (i) : (s i).Finite :=
    (base.finite_toSet.union (i.2.finite_toSet.image _)).inter_of_left _
  let S (i) := Subring.closure (s i)
  have hO (i) : S i ≤ O := Subring.closure_le.mpr fun _ h => h.2
  have hS (i) : S i ≤ P.int := (hO i).trans (scalars_le_int p P)
  have hft (i) : Algebra.FiniteType ℤ (S i) := finiteType_closure (hs i)
  have hev : ∀ (x : ℕ → B), (∀ n, x n ∈ O) → ∀ᶠ i in U B, x (prec i) ∈ S i := by
    intro x hx
    filter_upwards [eventually_ge_mem 0 {x}] with i hi
    exact Subring.subset_closure
      ⟨Or.inr ⟨x, hi.2 (Finset.mem_singleton_self x), rfl⟩, hx _⟩
  let L : LocalModel B p := {
    toPriceAt := P
    av_p_lt := hp
    hasQbar := halg
    O := O
    O_le_int := scalars_le_int p P
    mem_O_of_lt := lt_mem p P
    mem_O_of_alg := alg_mem p P
    S := S
    S_le_O := hO
    eventually_mem_S_seq := hev
    R := fun i => RingAt p P (hS i) (prec i)
    finite := fun i => Construction.finite p P (hS i) (hO i) _
    π := fun i => Construction.π p P (hS i) _
    π_surj := fun _ => Ideal.Quotient.mk_surjective
    π_eq_zero := fun _ => Ideal.Quotient.eq_zero_iff_mem }
  exact ⟨L, rfl, fun _ hx ho _ => Subring.subset_closure ⟨Or.inl hx, ho⟩⟩

/-- Copy to keep definitional equality of underlying ordinary price. -/
def withPrice {p : Nat.Primes} (L : LocalModel B p) (P : PriceAt B) (h : L.toPriceAt = P) :
    LocalModel B p :=
  { L with
    toPriceAt := P
    av_p_lt := by subst P; exact L.av_p_lt
    O_le_int := by subst P; exact L.O_le_int
    mem_O_of_lt := by subst P; exact L.mem_O_of_lt
    mem_O_of_alg := by subst P; exact L.mem_O_of_alg
    π_eq_zero := by subst P; exact L.π_eq_zero }

/-- Construct inner laboratory above any price over `p`. -/
def make (p : Nat.Primes) (P : PriceAt B) (hp : P.av p.val < 1)
    (halg : Nonempty (AlgebraicClosure ℚ →+* B)) (base : Finset B) :
    LocalModel B p :=
  (exists_of_price p P hp halg base).choose.withPrice P
    (exists_of_price p P hp halg base).choose_spec.1

theorem mem_make {p : Nat.Primes} {P : PriceAt B} {hp : P.av p.val < 1}
    {halg : Nonempty (AlgebraicClosure ℚ →+* B)} {base : Finset B} {x : B} (hx : x ∈ base)
    (ho : x ∈ (make p P hp halg base).O) (i : ι B) :
    x ∈ (make p P hp halg base).S i :=
  (exists_of_price p P hp halg base).choose_spec.2 _ hx ho i

end OAI.NumberTheory.Beal.LocalModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_Construction
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Constructor for zoom laboratories. -/

section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped Classical

namespace OAI.NumberTheory.Beal.ScaledModel
open Cone

variable {K : Type} [Field K] [NumberField K]
variable (v : FinPlace K) (κ : ℝ)
variable {B : Type} [Field B] [CharZero B]
variable (emb : K →+* B)

open RingOfIntegers

variable (hq : Nonempty (AlgebraicClosure ℚ →+* B))

theorem make_mem (P : PriceAt B) (hp : P.av v.resPrime.val < 1)
    (x : 𝓞 K) (j : LocalModel.ι B) :
    emb x ∈ (LocalModel.make v.resPrime P hp hq (makeBase emb)).S j := by
  let e := emb.comp (algebraMap (𝓞 K) K)
  change e x ∈ _
  rw [← (basis K).sum_repr x, map_sum]
  apply Subring.sum_mem
  intro i hi
  rw [map_zsmul]
  apply Subring.zsmul_mem
  apply LocalModel.mem_make
  · exact Finset.mem_image.mpr ⟨_, hi, rfl⟩
  · exact LocalModel.mem_O_of_isIntegral _ (IsIntegral.map e.toIntAlgHom (RingOfIntegers.isIntegral _))

/-- Zoom lab from any family of prices, given the heated absolute value
identity and an algebraic closure of the rationals in the arena field. -/
def ofPrices {I : Type} (u : Ultrafilter I)
    (P : I → PriceAt B) (b t : I → ℝ)
    (b_pos : ∀ i, 0 < b i) (t_pos : ∀ i, 0 < t i)
    (tendsto_b : Tendsto b u atTop)
    (tendsto_bt : Tendsto (fun i => b i * t i) u (𝓝 κ))
    (bt_eq : 0 < κ → ∀ i, b i * t i = κ)
    (av_emb : ∀ i x, (P i).av (emb x) = v.abv x ^ t i) : ScaledModel v κ where
  B := B
  emb := emb
  I := I
  u := u
  lab i := LocalModel.make _ (P i) (by
    rw [← map_natCast emb, av_emb]
    exact Real.rpow_lt_one (v.abv.nonneg _) v.abv_resPrime_lt_one (t_pos i))
    hq (makeBase emb)
  b := b
  t := t
  b_pos := b_pos
  t_pos := t_pos
  tendsto_b := tendsto_b
  tendsto_bt := tendsto_bt
  bt_eq := bt_eq
  av_emb := av_emb
  emb_mem x i j := make_mem _ _ _ _ _ x j

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_LocalModel
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## ZLabs for Gauss zooms

Links empirical product formula prices to zoom laboratories.
-/

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Filter Topology

variable {K : Type} [Field K] [NumberField K]

namespace Gauss
variable {A : Type} [Field A] {i : K →+* A}

namespace Zoom
variable {S : System i} (Q : Zoom S)

theorem tendsto_b_real : Tendsto (fun j => (Q.b j : ℝ)) Q.U atTop :=
  tendsto_natCast_atTop_atTop.comp Q.tendsto_b

theorem b_pos_real (j : Q.I) : (0 : ℝ) < Q.b j :=
  Nat.cast_pos.mpr (Q.b_pos j)

theorem thermal_bt (κ : ℝ) (j : Q.I) : Q.b j * (κ / Q.b j) = κ :=
  mul_div_cancel₀ _ (Q.b_pos_real j).ne'

end Zoom

variable [CharZero A] [IsAlgClosed A]

theorem System.hasQbar (S : System i) : Nonempty (AlgebraicClosure ℚ →+* S.B) :=
  (closure_nonempty ℚ).map fun f => S.arena.emb.comp f

namespace Zoom
variable {S : System i} (Q : Zoom S)

/-- Cold zoom laboratory, built on the cold-simulating samples
(so at positive temperatures). -/
def coldLab (v : FinPlace K) : ScaledModel v 0 :=
  ScaledModel.ofPrices v 0 (S.arena.emb.comp i) S.hasQbar Q.U
    (fun j => S.lab (Q.cold v j)) (fun j => Q.b j) Q.t
    Q.b_pos_real Q.t_pos Q.tendsto_b_real Q.tendsto_t
    (fun h => (lt_irrefl _ h).elim)
    (fun j => S.av_base (Q.t_pos j) (Q.cold v j))

/-- Thermal zoom laboratory attached to a thermal zoom sample. -/
def thermalLab {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ) (z : Q.Z v κ) : ScaledModel v κ :=
  ScaledModel.ofPrices v κ (S.arena.emb.comp i) S.hasQbar Q.U
    (fun j => S.lab (Q.pr z j)) (fun j => Q.b j) (fun j => κ / Q.b j)
    Q.b_pos_real (fun j => div_pos hκ (Q.b_pos_real j)) Q.tendsto_b_real
    (by simp only [Q.thermal_bt]; exact tendsto_const_nhds) (fun _ => Q.thermal_bt κ)
    (fun j => S.av_base (div_pos hκ (Q.b_pos_real j)) (Q.pr z j))

end Zoom
end Gauss

namespace ScaledModel

variable {v : FinPlace K} {κ : ℝ}

theorem hasQbar_for_scale (L : ScaledModel v κ) : Nonempty (AlgebraicClosure ℚ →+* L.B) := by
  obtain ⟨i,_⟩ := (show ∀ᶠ _ in L.u.toFilter, True from Eventually.of_forall fun _ => trivial).exists
  exact (L.lab i).hasQbar

/-- Change units. Preserves the arena field, outer index, and prices up to
rescaling. Rebuilds inner laboratory data. -/
def scale (L : ScaledModel v κ) (g : ℝ) (hg : 0 < g) : ScaledModel v κ :=
  ofPrices v κ L.emb L.hasQbar_for_scale L.u
    (fun i => (L.lab i).toPriceAt.scale hg)
    (fun i => g * L.b i) (fun i => L.t i / g)
    (fun i => mul_pos hg (L.b_pos i)) (fun i => div_pos (L.t_pos i) hg)
    (L.tendsto_b.const_mul_atTop hg)
    (L.tendsto_bt.congr (by intro; field_simp))
    (fun hκ i => Eq.trans (by field_simp) (L.bt_eq hκ i))
    (fun i x => by rw [Cone.PriceAt.scale_av, L.av_emb,
      ← Real.rpow_mul (v.abv.nonneg _), div_eq_mul_inv])

end ScaledModel
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Descent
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

/-- Surjective pull preserves defect against a probe above the floor. -/
theorem defect_pull_of_surjective (h : tap a ≤ G)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull a f).defect (G.pull a f) = F.defect G := by
  simp only [defect, ← pull_sup]
  simpa only [cap, sub_sub_sub_cancel_right] using
    congrArg₂ (· - ·) (cap_pull_of_surjective f (F ⊔ G) (h.trans le_sup_right) hf)
      (cap_pull_of_surjective f G h hf)

theorem pull_le_iff_of_surjective (h : tap a ≤ G)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull a f ≤ G.pull a f ↔ F ≤ G := by
  rw [← defect_eq_zero, defect_pull_of_surjective f h hf, defect_eq_zero]

end OAI.NumberTheory.Beal.ProbeCalculus.Probe
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_BoundedProbes
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

/-- Probe with bounded length above floor zero. -/
@[ext]
structure BProbe {ι : Type} {u : Ultrafilter ι} (L : Series u)
    (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  raw : Probe L I X
  floor : Probe.tap 0 ≤ raw
  bd : ∃ r : ℝ, raw.len ≤ Asymptotic.const u r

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

theorem raw_injective : Function.Injective (raw : BProbe L I X → _) :=
  fun _ _ => BProbe.ext

instance instPartialOrder : PartialOrder (BProbe L I X) := PartialOrder.lift _ raw_injective

theorem raw_le : P.raw ≤ Q.raw ↔ P ≤ Q := .rfl

theorem le_iff :
    P ≤ Q ↔ ∀ (W : World L) (x : W.Val X), W.Has Q.raw x → W.Has P.raw x := Probe.le_iff

instance instOrderBot : OrderBot (BProbe L I X) where
  bot := ⟨Probe.tap 0, le_rfl, 0, by simp⟩
  bot_le := floor

@[simp] theorem raw_bot : (⊥ : BProbe L I X).raw = Probe.tap 0 := rfl

theorem bd_of_le {q : Probe L I X} (h : q ≤ P.raw) :
    ∃ r : ℝ, q.len ≤ Asymptotic.const u r :=
  let ⟨r, hr⟩ := P.bd
  ⟨r, (Probe.len_mono h).trans hr⟩

instance instMin : Min (BProbe L I X) where
  min P Q :=
    ⟨P.raw ⊓ Q.raw, le_inf P.floor Q.floor, bd_of_le (P := P) inf_le_left⟩

theorem len_nonneg (P : BProbe L I X) : 0 ≤ P.raw.len := by
  simpa only [Probe.len_tap_zero] using Probe.len_mono P.floor

instance instMax : Max (BProbe L I X) where
  max P Q := ⟨P.raw ⊔ Q.raw, P.floor.trans le_sup_left, by
    obtain ⟨a, ha⟩ := P.bd
    obtain ⟨b, hb⟩ := Q.bd
    refine ⟨a+b, ?_⟩
    apply (le_add_of_nonneg_right (len_nonneg (P ⊓ Q))).trans
    change _ + (P.raw ⊓ Q.raw).len ≤ _
    rw [Probe.len_sup_add_len_inf, map_add]
    exact add_le_add ha hb⟩

instance instLattice : Lattice (BProbe L I X) :=
  raw_injective.lattice _ raw_le .rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem raw_sup (P Q : BProbe L I X) : (P ⊔ Q).raw = P.raw ⊔ Q.raw := rfl

@[simp] theorem raw_inf (P Q : BProbe L I X) : (P ⊓ Q).raw = P.raw ⊓ Q.raw := rfl

/-! ## Capacity -/

/-- Convert real capacity (normalized by sector mass) to probe length. -/
def scale (u : Ultrafilter ι) (I : Sector) : ℝ →ₗ[ℝ] Asymptotic u :=
  (Asymptotic.const u).comp (I.mass • LinearMap.id)

theorem scale_apply (r : ℝ) : scale u I r = Asymptotic.const u (I.mass * r) := rfl

theorem scale_strictMono : StrictMono (scale u I) :=
  fun _ _ h => Asymptotic.const_strictMono (mul_lt_mul_of_pos_left h I.mass_pos)

theorem scale_inj (u : Ultrafilter ι) (I : Sector) : Function.Injective (scale u I) :=
  scale_strictMono.injective

theorem scale_le (u : Ultrafilter ι) (I : Sector) {r s : ℝ} :
    scale u I r ≤ scale u I s ↔ r ≤ s :=
  scale_strictMono.le_iff_le

/-- Real length, normalized by sector mass. -/
def cap (P : BProbe L I X) : ℝ := Asymptotic.st P.raw.len / I.mass

@[simp] theorem scale_cap (P : BProbe L I X) : scale u I P.cap = P.raw.len := by
  obtain ⟨_, hb⟩ := P.bd
  rw [cap, scale_apply, mul_div_cancel₀ _ I.mass_pos.ne']
  exact Asymptotic.const_st_of_nonneg P.len_nonneg hb

@[simp] theorem cap_bot : (⊥ : BProbe L I X).cap = 0 := by simp [cap]

theorem cap_mono (h : P ≤ Q) : P.cap ≤ Q.cap := by
  rw [← scale_le u I, scale_cap, scale_cap]
  exact Probe.len_mono h

theorem cap_nonneg (P : BProbe L I X) : 0 ≤ P.cap := by
  rw [← cap_bot (L := L) (I := I) (X := X)]
  exact cap_mono bot_le

/-- Capacity squeeze. -/
theorem eq_of_cap_le (h : P ≤ Q) (hc : Q.cap ≤ P.cap) : P = Q := by
  rw [← scale_le u I, scale_cap, scale_cap] at hc
  exact raw_injective (Probe.eq_of_len_le h hc)

@[simp] theorem cap_le_zero : P.cap ≤ 0 ↔ P = ⊥ :=
  ⟨fun h => (eq_of_cap_le bot_le (by simpa)).symm, by rintro rfl; simp⟩

@[simp] theorem cap_eq_zero : P.cap = 0 ↔ P = ⊥ := by
  rw [← cap_le_zero, le_antisymm_iff, and_iff_left P.cap_nonneg]

/-- Real defect: price for adding `P` given `Q`. -/
def defect (P Q : BProbe L I X) : ℝ := (P ⊔ Q).cap - Q.cap

@[simp] theorem scale_defect (P Q : BProbe L I X) :
    scale u I (P.defect Q) = P.raw.defect Q.raw := by
  rw [defect, map_sub, scale_cap, scale_cap, raw_sup, Probe.defect]

@[simp] theorem defect_bot (P : BProbe L I X) : P.defect ⊥ = P.cap := by simp [defect]

/-! ## Pull -/

section Pull
variable (f : ∀ i, X i →+ Y i)

theorem len_pull (F : BProbe L I Y) :
    (F.raw.pull 0 f).len ≤ F.raw.len := by
  simpa only [Probe.cap_zero] using Probe.cap_pull_le f F.raw F.floor

def pull (F : BProbe L I Y) (f : ∀ i, X i →+ Y i) : BProbe L I X :=
  ⟨F.raw.pull 0 f, Probe.tap_le_pull _ _ _,
    let ⟨r, h⟩ := F.bd; ⟨r, (len_pull f F).trans h⟩⟩

theorem raw_pull (F : BProbe L I Y) : (F.pull f).raw = F.raw.pull 0 f := rfl

@[simp] theorem pull_bot : (⊥ : BProbe L I Y).pull f = ⊥ :=
  raw_injective (Probe.pull_tap ..)

theorem pull_sup (F G : BProbe L I Y) :
    (F ⊔ G).pull f = F.pull f ⊔ G.pull f :=
  raw_injective (Probe.pull_sup ..)

theorem pull_finset_sup (s : Finset κ) (p : κ → BProbe L I Y) :
    (s.sup p).pull f = s.sup (fun i => (p i).pull f) :=
  through_sup (fun F => pull F f) (pull_sup f) (pull_bot f) s p

theorem pull_le_iff (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull f ≤ G.pull f ↔ F ≤ G :=
  Probe.pull_le_iff_of_surjective f G.floor hf

theorem pull_inj (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull f = G.pull f ↔ F = G := by
  rw [le_antisymm_iff, pull_le_iff f hf, pull_le_iff f hf, ← le_antisymm_iff]

variable {f}

theorem has_pull :
    W.Has (F.pull f).raw x ↔
      W.Has (Probe.tap 0 : Probe L I X) x ∧
      W.Has F.raw (fun i w => f i (x i w)) := World.has_pull

end Pull

theorem eq_semantic
    (h : ∀ (W : World L) (x : W.Val X), W.Has (Probe.tap 0 : Probe L I X) x →
      (W.Has P.raw x ↔ W.Has Q.raw x)) : P = Q :=
  le_antisymm
    (le_iff.mpr fun W x hx => (h W x (hx.mono Q.floor)).mpr hx)
    (le_iff.mpr fun W x hx => (h W x (hx.mono P.floor)).mp hx)

/-- Tap image (also for non-homogeneous maps). -/
theorem tap_map {a : Plane}
    (hx : W.Has (Probe.tap a : Probe L I X) x) (f : ∀ i, X i → Y i) :
    W.Has (Probe.tap a : Probe L I Y) (fun i w => f i (x i w)) :=
  World.has_tap.mpr ⟨hx.typed.map f, (World.has_tap.mp hx).2.map f⟩

@[simp] theorem pull_id (P : BProbe L I X) :
    P.pull (fun i => .id (X i)) = P := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, and_iff_right hx]
  rfl

theorem pull_pull (F : BProbe L I Z) (f : ∀ i, Y i →+ Z i)
    (g : ∀ i, X i →+ Y i) :
    (F.pull f).pull g = F.pull (fun i => (f i).comp (g i)) := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, has_pull, has_pull,
    and_iff_right (tap_map hx (fun i => g i))]
  rfl

theorem pull_congr (F : BProbe L I Y) {f g : ∀ i, X i →+ Y i}
    (h : ∀ᶠ i in u, ∀ x, f i x = g i x) :
    F.pull f = F.pull g := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, has_pull, and_iff_right hx, and_iff_right hx]
  exact ⟨fun hf => hf.congr (h.mono fun _ hi => funext fun _ => hi _),
    fun hg => hg.congr (h.mono fun _ hi => funext fun _ => (hi _).symm)⟩

theorem pull_zero (F : BProbe L I Y) :
    F.pull (0 : ∀ i, X i →+ Y i) = ⊥ :=
  le_bot_iff.mp (le_iff.mpr fun _ _ hx => has_pull.mpr ⟨hx, World.has_zero⟩)

/-! ## Ceilings -/

/-- A ceiling, i.e. vertical tap upper bound. -/
def Ceil (P : BProbe L I X) (t : ℝ) : Prop := P.raw ≤ Probe.tap (up t)

variable {t t' : ℝ}

theorem ceil_bot (ht : 0 ≤ t) : (⊥ : BProbe L I X).Ceil t :=
  Probe.tap_mono fun _ _ => by simpa

theorem Ceil.sup (h : P.Ceil t) (h' : Q.Ceil t) : (P ⊔ Q).Ceil t :=
  sup_le h h'

theorem Ceil.pull (h : F.Ceil t) (ht : 0 ≤ t) (f : ∀ i, X i →+ Y i) :
    (F.pull f).Ceil t :=
  Probe.le_iff.mpr fun _ _ hx =>
    has_pull.mpr ⟨hx.mono (Probe.tap_mono fun _ _ => by simpa), (tap_map hx _).mono h⟩

section Tap

variable {A : Type} [Finite A] [AddCommGroup A]

theorem len_up (t : ℝ) :
    (Probe.tap (up t) : Probe L I (fun _ => A)).len =
      scale u I (t * Real.log (Nat.card A)) := by
  rw [Probe.len_tap, Asymptotic.mk_const, Sector.dot_up, mul_assoc, scale_apply]

/-- Vertical tap (negative heights clipped at zero) on constant alphabet. -/
def tap (t : ℝ) : BProbe L I (fun _ => A) :=
  ⟨Probe.tap (up (max t 0)), Probe.tap_mono fun _ _ => by simp,
    by rw [len_up, scale_apply]; exact ⟨_, le_rfl⟩⟩

theorem raw_tap (h : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => A)).raw = Probe.tap (up t) :=
  congrArg (Probe.tap ∘ up) (max_eq_left h)

theorem le_tap {P : BProbe L I (fun _ => A)} (h : 0 ≤ t) :
    P ≤ tap t ↔ P.Ceil t := by rw [← raw_le, raw_tap h, Ceil]

@[simp] theorem tap_zero : (tap 0 : BProbe L I (fun _ => A)) = ⊥ :=
  raw_injective (by rw [raw_tap le_rfl, up_zero, raw_bot])

theorem cap_tap (h : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => A)).cap = t * Real.log (Nat.card A) := by
  apply scale_inj u I
  rw [scale_cap, raw_tap h, len_up]

end Tap

/-! ## Cooling down to the floor -/

theorem raw_cool_le (P : BProbe L I X) (h : 0 ≤ t) :
    P.raw.shift (-up t) ⊔ Probe.tap 0 ≤ P.raw := by
  refine sup_le ?_ P.floor
  nth_rw 2 [← P.raw.shift_zero]
  exact Probe.shift_mono _ fun _ _ => by simpa

def cool (P : BProbe L I X) (t : ℝ) : BProbe L I X :=
  ⟨P.raw.shift (-up (max t 0)) ⊔ Probe.tap 0, le_sup_right,
    bd_of_le (raw_cool_le P (le_max_right _ _))⟩

theorem cool_le (P : BProbe L I X) (t : ℝ) : P.cool t ≤ P :=
  raw_cool_le P (le_max_right _ _)

theorem raw_cool (P : BProbe L I X) (h : 0 ≤ t) :
    (P.cool t).raw = P.raw.shift (-up t) ⊔ Probe.tap 0 := by
  simp only [cool, max_eq_left h]

@[simp] theorem cool_bot (t : ℝ) : (⊥ : BProbe L I X).cool t = ⊥ :=
  le_bot_iff.mp (cool_le _ _)

theorem cool_sup (P Q : BProbe L I X) (t : ℝ) :
    (P ⊔ Q).cool t = P.cool t ⊔ Q.cool t := by
  apply raw_injective
  simp only [cool, raw_sup, Probe.shift_sup]
  rw [sup_sup_sup_comm _ (Probe.tap 0), sup_idem]

theorem cool_pull (F : BProbe L I Y) (f : ∀ i, X i →+ Y i) (t : ℝ) :
    (F.pull f).cool t = (F.cool t).pull f := by
  apply raw_injective
  simp only [cool, raw_pull, Probe.pull_sup, Probe.shift_pull, zero_add, Probe.pull_tap]
  rw [← Probe.pull_raise, sup_eq_left.mpr (Probe.tap_le_pull _ _ _)]
  intro r _
  simp

end BProbe

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Frame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open Cone ProbeCalculus Profile Filter NumberField

variable {p : Nat.Primes}

/-- Rectangular fundamental band for log-period log p. -/
def Period (p : Nat.Primes) (D : Band) : Prop := D.hi = p.val * D.lo

/-- Window profile (at floor zero, in relative frequency) respecting
the energy budget. Normalized to zero at nonpositive frequencies. -/
@[ext]
structure Strip (b : Budget p) where
  val : ℝ → ℝ
  win : Window 0 val
  low {r : ℝ} : 0 < r → r * val r ≤ b.energy
  off {r : ℝ} : r ≤ 0 → val r = 0

namespace Strip

variable {b : Budget p}
instance instCoeFunForallReal : CoeFun (Strip b) (fun _ => ℝ → ℝ) := ⟨val⟩

/-- Normalized mass. -/
def area (g : Strip b) : ℝ := ∫ r, g r ∂logHaar

/-- Constant height on a band, zero elsewhere. -/
def Flat (g : Strip b) (D : Band) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ r, 0 < r → g r = D.up 0 t r

/-- Energy bound. -/
def Low (g : Strip b) (E : ℝ) : Prop := ∀ r, 0 < r → r * g r ≤ E

/-- Energy condition, for all radii in the indicated ratio range. -/
def Gate (a : Angle) (g₁ g₂ g : Strip b) : Prop :=
  ∀ {r₁ r₂ r : ℝ}, 0 < r → r₁+r₂=r →
    r₁ ∈ Set.Icc ((1-a.η)/2*r) ((1+a.η)/2*r) →
    r₂ ∈ Set.Icc ((1-a.η)/2*r) ((1+a.η)/2*r) →
    r * g r ≤ r₁ * g₁ r₁ + r₂ * g₂ r₂

def Chord (t : ℝ) (f g h : Strip b) : Prop :=
  t ∈ Set.Icc 0 1 ∧ ∀ r, 0 < r → h r = (1-t)*f r + t*g r

end Strip

variable {ι : Type}

variable {u : Ultrafilter ι}

/-- Interpolation property, tested on readings in atomic alphabets. -/
def Curved {b : Budget p} {L : Series u} {I : Sector} {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Strip b → BProbe L I X) : Prop :=
  ∀ {t f g h}, Strip.Chord t f g h →
    ∀ {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
      (x : ∀ i, Y i → X i),
      Read.Interp t ((P f).raw.read x : Read L (fun i => Env.atom I (Y i)))
        ((P g).raw.read x) ((P h).raw.read x)

variable {K : Type} [Field K] [NumberField K]

/-- A frame: finite ring sequence with a literal map (global integers),
coefficient action (prism), main and ghost profile probes. -/
structure Frame (L : Series u) (P : Prism p K) (b : Budget p) where
  X : ι → Type
  [ring : ∀ i, CommRing (X i)]
  [finite : ∀ i, Finite (X i)]
  literal (i) : ModO K (p.val ^ b.n) →+* X i
  C : Coeff u P.R X
  compatible (a : 𝓞 K) : ∀ᶠ i in u, C.rep (P.of a) i = literal i (modO _ a)

  /-- Main profile reading. -/
  F (I : Sector) (g : Strip b) : BProbe L I X
  cap_F I g : (F I g).cap = b.n * (Module.finrank ℚ K * g.area)
  ceil_F I g {t} : (∀ r, 0 < r → g r ≤ t) → (F I g).Ceil t
  sup_F I {f g h} : (∀ r, 0 < r → h r = max (f r) (g r)) → F I h = F I f ⊔ F I g
  cool_F I {f g} {t} : 0 ≤ t →
    (∀ r, 0 < r → g r = max 0 (f r - t)) → (F I f).cool t = F I g
  interp_F I : Curved (F I)
  /-- Saturation on the literal ring, for a rectangular fundamental period.
  We need only tiny energy. -/
  saturate I (g : Strip b) {D : Band} {t} :
    Period p D → g.Flat D t → g.Low (Real.log p.val) →
    (F I g).pull (fun i => (literal i).toAddMonoidHom) = BProbe.tap t
  stable I g (x : ∀ i, X i) :
    (F I g).pull (fun i => .mulLeft (x i)) ≤ F I g
  teich I {c} (s : Slot p K) {f g} : P.isTeich c → c ≠ 0 →
    (∀ r, 0 < r → g r = max 0 (f r - P.w s c / r)) →
    (F I f).pull (C.act c) = F I g
  gate (a : Angle) {f g h} {W : World L} {x y : W.Val X} :
    Strip.Gate a f g h →
    W.Has (F a.left f).raw x →
    W.Has (F a.right g).raw y →
    W.Has ((F a.mid h).raw.focus a.all 0) (x * y)

  /-- Ghost, giving the ordinary window on literal arguments
  (identification required separately). Only at shifts ≤ the budget. -/
  ghost (s : Slot p K) (I : Sector) (g : Strip b) : BProbe L I X
  ghost_le {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    ghost s I g ≤ F I g
  ghost_killed {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).pull (C.act (P.eta s)) = ⊥
  sup_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) I {f g h} :
    (∀ r, 0 < r → h r = max (f r) (g r)) →
      ghost s I h = ghost s I f ⊔ ghost s I g
  interp_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) I : Curved (ghost s I)
  cap_ghost_le {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).cap ≤ g.area
  le_cap_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) I (g : Strip b) {D : Band} {t} :
    Period p D → g.Flat D t → g.Low (Real.log p.val / p.val ^ s.1) →
    g.area ≤ (ghost s I g).cap

attribute [instance] Frame.ring Frame.finite

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Coefficients
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero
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

namespace Jets.Coeff
open ProbeCalculus.BProbe

variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {a b : R}

omit [∀ i, Finite (X i)] in
theorem zero : ∀ᶠ i in u, C.rep 0 i = 0 := by
  simpa using C.add 0 0

omit [∀ i, Finite (X i)] in
theorem act_apply (a : R) (i : ι) (x : X i) : C.act a i x = C.rep a i * x := rfl

/-- Pull by a coefficient. -/
def star (a : R) (P : BProbe L I X) : BProbe L I X := P.pull (C.act a)

@[simp] theorem star_bot (a : R) : C.star a (⊥ : BProbe L I X) = ⊥ :=
  pull_bot _

@[simp] theorem star_one (P : BProbe L I X) : C.star 1 P = P := by
  refine (pull_congr P ?_).trans (pull_id P)
  filter_upwards [C.one] with i h x
  simp [act_apply, h]

theorem star_zero_of (P : BProbe L I X) (h : ∀ᶠ i in u, C.rep a i = 0) : C.star a P = ⊥ := by
  refine (pull_congr _ ?_).trans (pull_zero _)
  filter_upwards [h] with i hi x
  simp [act_apply, hi]

@[simp] theorem star_zero (P : BProbe L I X) : C.star 0 P = ⊥ :=
  C.star_zero_of P C.zero

/-! ## Kernel -/

/-- Largest subprobe killed by a coefficient. -/
def ker (a : R) (P : BProbe L I X) : BProbe L I X :=
  ⟨P.raw.transfer (C.act a) (Probe.tap 0),
    (Probe.le_transfer_iff _ _ _ le_rfl).mpr ⟨P.floor, (Probe.pull_tap ..).le⟩,
    bd_of_le (Probe.transfer_le _ _ _)⟩

theorem le_ker : P ≤ C.ker a Q ↔ P ≤ Q ∧ C.star a P = ⊥ := by
  rw [← le_bot_iff]
  exact Probe.le_transfer_iff _ _ _ le_rfl

@[simp] theorem kill_ker (a : R) (P : BProbe L I X) :
    C.star a (C.ker a P) = ⊥ :=
  (C.le_ker.mp le_rfl).2

/-! ## Loss -/

def loss (a : R) (P : BProbe L I X) : ℝ :=
  P.cap - (C.star a P).cap

@[simp] theorem loss_one (P : BProbe L I X) : C.loss 1 P = 0 := by simp [loss]

/-! ## Full rank -/

end Jets.Coeff

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Strip
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

theorem Period.len (h : Period p D) : D.len = Real.log p.val := by
  rw [Band.len, h, mul_div_cancel_right₀ _ D.pos.ne']

namespace Strip

variable {f g k : Strip b}

theorem ext_pos (h : ∀ r, 0 < r → f r = g r) : f = g := by
  refine Strip.ext (funext fun r => ?_)
  rcases lt_or_ge 0 r with hr | hr
  · exact h r hr
  · rw [f.off hr, g.off hr]

theorem nonneg (g : Strip b) (r) : 0 ≤ g r := by
  rcases lt_or_ge 0 r with hr | hr
  · exact g.win.le hr
  · exact (g.off hr).ge

theorem measurable (g : Strip b) : Measurable g :=
  g.win.measurable

/-! ## Support and energy -/

/-- Supported on a band. -/
def On (g : Strip b) (D : Band) : Prop :=
  ∀ ⦃r⦄, r ∉ D → g r = 0

theorem on_of_pos (h : ∀ r, 0 < r → r ∉ D → g r = 0) : g.On D :=
  fun {r} hr => (lt_or_ge 0 r).elim (fun hp => h r hp hr) g.off

/-- Height bound. -/
def Ceil (g : Strip b) (t : ℝ) : Prop := ∀ r, 0 < r → g r ≤ t

theorem Ceil.nonneg (h : g.Ceil t) : 0 ≤ t :=
  (g.nonneg 1).trans (h _ one_pos)

theorem Flat.onBand (h : g.Flat D t) : g.On D :=
  on_of_pos fun r hr hd => (h.2 r hr).trans (D.up_of_notMem _ _ hd)

theorem Flat.of_mem (h : g.Flat D t) (hr : r ∈ D) : g r = t := by
  rw [h.2 r (D.mem_pos hr), D.up_of_mem _ _ hr, max_eq_right h.1]

theorem Flat.ceil (h : g.Flat D t) : g.Ceil t := by
  intro r hr
  by_cases hd : r ∈ D
  · exact (h.of_mem hd).le
  · exact (h.onBand hd).le.trans h.1

/-! ## Lattice -/

instance instPartialOrder : PartialOrder (Strip b) :=
  PartialOrder.lift val (fun _ _ => Strip.ext)

theorem le_def : f ≤ g ↔ ∀ r, f r ≤ g r := .rfl

instance instOrderBot : OrderBot (Strip b) where
  bot := ⟨fun _ => 0, Window.const 0,
          fun _ => by simpa using b.pos.le, fun _ => rfl⟩
  bot_le g := g.nonneg

@[simp] theorem bot_apply (r : ℝ) : (⊥ : Strip b) r = 0 := rfl

instance instMax : Max (Strip b) where
  max f g :=
    ⟨fun r => max (f r) (g r), f.win.sup g.win, by
      intro r hr
      rw [mul_max_of_nonneg _ _ hr.le]
      exact max_le (f.low hr) (g.low hr),
    fun hr => by rw [f.off hr, g.off hr, max_self]⟩

instance instMin : Min (Strip b) where
  min f g :=
    ⟨fun r => min (f r) (g r), f.win.inf g.win,
      fun hr => (mul_le_mul_of_nonneg_left (min_le_left ..) hr.le).trans (f.low hr),
      fun hr => by rw [f.off hr, g.off hr, min_self]⟩

@[simp] theorem sup_apply (f g : Strip b) (r : ℝ) :
    (f ⊔ g) r = max (f r) (g r) := rfl

@[simp] theorem inf_apply (f g : Strip b) (r : ℝ) :
    (f ⊓ g) r = min (f r) (g r) := rfl

/-! ## Operations -/

/-- Lower a strip measurably. -/
def lower (g : Strip b) (φ : ℝ → ℝ) (hm : Measurable φ)
    (h : ∀ r, 0 < r → 0 ≤ φ r ∧ φ r ≤ g r)
    (ho : ∀ r, r ≤ 0 → φ r = 0) : Strip b where
  val := φ
  win := g.win.of_le hm (fun r hr => (h r hr).1) (fun r hr => (h r hr).2)
  low {r} hr := (mul_le_mul_of_nonneg_left (h r hr).2 hr.le).trans (g.low hr)
  off := ho _

/-- Decrease energy by t (if positive). -/
def tilt (g : Strip b) (t : ℝ) : Strip b :=
  g.lower (fun r => max 0 (g r - max (t/r) 0))
    (measurable_const.max (g.measurable.sub
      ((measurable_const.div measurable_id').max measurable_const)))
    (fun r _ => ⟨le_max_left .., max_le (g.nonneg r) (sub_le_self _ (le_max_right ..))⟩)
    (fun _ hr => by simp [g.off hr])

theorem tilt_apply (g : Strip b) (ht : 0 ≤ t) (hr : 0 < r) :
    g.tilt t r = max 0 (g r - t/r) := by
  simp [tilt, lower, max_eq_left (div_nonneg ht hr.le)]

@[simp] theorem tilt_zero (g : Strip b) : g.tilt 0 = g := by
  refine ext_pos fun r hr => ?_
  rw [tilt_apply g le_rfl hr, zero_div, sub_zero, max_eq_right (g.nonneg _)]

/-! ## Partitions -/

/-! ## Area -/

@[simp] theorem area_bot : area (⊥ : Strip b) = 0 :=
  integral_zero _ _

theorem Flat.area (h : g.Flat D t) : g.area = D.len * t := by
  have he := D.integral_up 0 t
  simp only [sub_zero, max_eq_right h.1] at he
  exact (integral_congr_ae (logHaar_ae_pos.mono h.2)).trans he

/-! ## Interpolating with a complement -/

end Strip
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Curved
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero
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

namespace Jets

open ProbeCalculus.BProbe

variable {p : Nat.Primes} {b : Budget p}
variable {D : Band} {t E : ℝ} {f g k : Strip b}

variable {K : Type} [Field K] [NumberField K]
variable {P : Prism p K} (T : Frame L P b)

namespace Frame

variable (I)

@[simp] theorem F_bot : T.F I ⊥ = ⊥ := by rw [← cap_eq_zero]; simp [cap_F]

end Frame
end Jets
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_FullRank
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero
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

/-- Residue ring reduction. -/
def reduce (h : m ∣ n) : ModO K n →+* ModO K m :=
  ModO.lift (modO m) (by obtain ⟨_, rfl⟩ := h; simp)

@[simp] theorem reduce_modO (h : m ∣ n) (x : 𝓞 K) :
    reduce h (modO n x) = modO m x := ModO.lift_modO ..

def down (h : m ∣ n) (_ : ι) : ModO K n →+ ModO K m :=
  (reduce h).toAddMonoidHom

@[simp] theorem down_modO (h : m ∣ n) (i : ι) (x : 𝓞 K) :
    down h i (modO n x) = modO m x := reduce_modO h x

end Reduction

/-! ## Teichmüller term -/

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Jet
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Fontaine.atShift_ξ _root_.OAI.NumberTheory.Beal.Jets.Fontaine.bracket_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.frob_br _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Beal.Jets.Fontaine.θ_param _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero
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

/-- Frame probe for a whole shifted ξ to depth j. -/
def block (m j : ℕ) (g : Strip b) : BProbe L I T.X :=
  T.C.star (P.xi m ^ (b.n-j)) (T.F I g)

@[simp] theorem block_bot (m j : ℕ) : T.block I m j ⊥ = ⊥ := by simp [block]

/-! ## Jets -/

/-- Probe for a branch parameter to depth j (one or two). -/
def jet (s : Slot p K) (j : ℕ) (g : Strip b) : BProbe L I T.X :=
  T.C.star (P.coeta s ^ j) (T.block I s.1 j g)

@[simp] theorem jet_bot (s : Slot p K) (j : ℕ) : T.jet I s j ⊥ = ⊥ := by simp [jet]

end Frame
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Lower
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instMax _root_.OAI.NumberTheory.Beal.Jets.Strip.instMin _root_.OAI.NumberTheory.Beal.Jets.Strip.instOrderBot _root_.OAI.NumberTheory.Beal.Jets.Strip.instPartialOrder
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

/-- The embedding for markers that apply τ⁻¹. -/
def emb (v : FinPlace K) (τ : Gal(K/ℚ)) : K →+* ℂ_[v.resPrime] :=
  (algebraMap _ _).comp (v.embedding.comp τ.symm.toRingHom)

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}

/-- Ghost windows on global literals are the ordinary windows at
shifted frequencies. -/
def Realized (F : Frame L.series P b) : Prop :=
  ∀ {n : ℕ}, n ≤ b.shifts → ∀ (τ : Gal(K/ℚ)) (g : Strip b)
    {W : World L.series} (c : Cut) (x : W.Val (fun _ => 𝓞 K)),
    W.Typed c.I x → W.At 0 x →
    (W.Has ((F.ghost (n, emb v τ) c.J g).raw.focus c.I 0)
       (fun i w => F.literal i (modO _ (x i w))) ↔
      L.RealizesProfile W c (fun r => g (r / (κ * v.resPrime.val ^ n))) (τ⁻¹ • x))

/-- Realizations for a fixed place and prism. -/
def Available (v : FinPlace K) (P : Prism v.resPrime K) : Prop :=
  ∀ {κ : ℝ} (L : ScaledModel v κ), 0 < κ → ∀ b : Budget v.resPrime,
    ∃ F : Frame L.series P b, Realized F

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Mark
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

abbrev Budget.alphabet {p : Nat.Primes} (b : Budget p) (K : Type) [Field K] :=
  ModO K (p.val ^ b.n)

/-! ## Marker -/

/-! ## Regrouping by rows -/

/-! ## Height and budget thresholds -/

/-! ## Capacity -/

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Sweep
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

/-- Energy requirement for height H on an absolute band. -/
def need (κ : ℝ) (B : Band) (H : ℝ) := κ⁻¹ * B.hi * H

end

/-! ## Sweep pack -/

open OAI.NumberTheory.Transcendence.Arith

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_BuildProfile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open Cone ProbeCalculus Profile Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {p : Nat.Primes} {b : Budget p}
variable {A X Y : ι → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

structure Tracks (P : Strip b → BProbe L I X) : Prop where
  ceil {t g} : g.Ceil t → (P g).Ceil t
  sup {f g h} : (∀ r, 0 < r → h r = max (f r) (g r)) → P h = P f ⊔ P g
  cool {f g t} : 0 ≤ t → (∀ r, 0 < r → g r = max 0 (f r - t)) → (P f).cool t = P g
  curved : Curved P

lemma read_atom_pull (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) (x : ∀ i, A i → X i) :
    ((P.pull f).raw.read x : Read L (fun i => Env.atom I (A i))) =
      P.raw.read (fun i a => f i (x i a)) := by
  refine Read.ext fun W v hv => ?_
  have ⟨ht,ha⟩ := World.assigns_atom.mp hv
  rw [World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      BProbe.has_pull, and_iff_right (World.has_tap.mpr ⟨ht.map x,ha.map x⟩)]

variable {P : Strip b → BProbe L I Y}

lemma curved_pull (hp : Curved P) (f : ∀ i, X i →+ Y i) :
    Curved (fun g => (P g).pull f) := by
  intro _ _ _ _ hc _ _ _ x
  simp only [read_atom_pull]
  exact hp hc _

lemma Tracks.pull (hp : Tracks P) (f : ∀ i, X i →+ Y i) :
    Tracks (fun g => (P g).pull f) where
  ceil hc := (hp.ceil hc).pull hc.nonneg f
  sup hs := by rw [hp.sup hs, BProbe.pull_sup]
  cool ht hc := by rw [BProbe.cool_pull, hp.cool ht hc]
  curved := curved_pull hp.curved f

lemma curved_of_pull {f : ∀ i, X i →+ Y i} (hf : ∀ i, Function.Surjective (f i))
    (hp : Curved (fun g => (P g).pull f)) : Curved P := by
  intro _ _ _ _ hc _ _ _ x
  simpa only [read_atom_pull, Function.surjInv_eq]
    using hp hc (fun i a => Function.surjInv (hf i) (x i a))

lemma tracks_of_pull {f : ∀ i, X i →+ Y i} (hf : ∀ i, Function.Surjective (f i))
    (hp : Tracks (fun g => (P g).pull f)) : Tracks P where
  ceil {t g} hc := Probe.le_iff.mpr fun W _ hy => by
    simpa only [Function.surjInv_eq] using (BProbe.has_pull.mp
      ((BProbe.tap_map hy (fun i => Function.surjInv (hf i))).mono (hp.ceil hc))).2
  sup hs := (BProbe.pull_inj f (Eventually.of_forall hf)).mp (by
    rw [BProbe.pull_sup]
    exact hp.sup hs)
  cool ht hc := (BProbe.pull_inj f (Eventually.of_forall hf)).mp (by
    rw [← BProbe.cool_pull]
    exact hp.cool ht hc)
  curved := curved_of_pull hf hp.curved

variable {Q : Strip b → BProbe L I Y}

lemma curved_sup (hp : Curved P) (hq : Curved Q) :
    Curved (fun g => P g ⊔ Q g) := by
  intro _ _ _ _ hc _ _ _ x
  simp only [BProbe.raw_sup, Probe.read_sup (Eventually.of_forall fun _ => Env.typed_atom)]
  exact (hp hc x).sup (hq hc x)

lemma Tracks.join (hp : Tracks P) (hq : Tracks Q) :
    Tracks (fun g => P g ⊔ Q g) where
  ceil hc := (hp.ceil hc).sup (hq.ceil hc)
  sup hs := by rw [hp.sup hs, hq.sup hs, sup_sup_sup_comm]
  cool ht hc := by rw [BProbe.cool_sup, hp.cool ht hc, hq.cool ht hc]
  curved := curved_sup hp.curved hq.curved

lemma tracks_bot : Tracks (fun _ : Strip b => (⊥ : BProbe L I X)) where
  ceil hc := BProbe.ceil_bot hc.nonneg
  sup _ := (sup_idem _).symm
  cool _ _ := BProbe.cool_bot _
  curved := by intro _ _ _ _ _ _ _ _ _; exact Read.interp_refl _ _

lemma tracks_finset_sup {D : Type*} (s : Finset D) {F : D → Strip b → BProbe L I X}
    (h : ∀ d, Tracks (F d)) : Tracks (fun g => s.sup (fun d => F d g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using tracks_bot
  | @insert d s _ ih => simpa only [Finset.sup_insert] using (h d).join ih

end OAI.NumberTheory.Beal.Jets.Build
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Push
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {I : Sector} {a : Plane}
variable {P P' : Probe L I X} {Q : Probe L I Y}
variable {x : W.Val X} {y : W.Val Y} {f : ∀ i, X i →+ Y i}

lemma World.Has.post_tapSeq {s} (hx : W.Has (Probe.tapSeq s : Probe L I X) x)
    (g : ∀ i, X i → Y i) :
    W.Has (Probe.tapSeq s : Probe L I Y) (fun i ω => g i (x i ω)) := by
  rw [World.has_tapSeq] at hx ⊢
  exact ⟨hx.1.map _, hx.2.map _⟩

lemma World.Has.post_tap (hx : W.Has (Probe.tap a : Probe L I X) x)
    (g : ∀ i, X i → Y i) :
    W.Has (Probe.tap a : Probe L I Y) (fun i ω => g i (x i ω)) :=
  hx.post_tapSeq g

/-- Quotient probe; intended for surjective `f`. -/
def Probe.push (P : Probe L I X) (f : ∀ i, X i →+ Y i) : Probe L I Y :=
  (Probe.tapSeq (fun i => up (P.exists_le_tapSeq.choose i))).transfer f P

lemma World.Has.post_push (hx : W.Has P x) (f : ∀ i, X i →+ Y i) :
    W.Has (P.push f) (fun i ω => f i (x i ω)) := by
  rw [Probe.push, World.has_transfer]
  exact ⟨x,hx, by simp only [sub_self]; exact World.has_zero⟩

lemma World.has_push (hf : ∀ i, Function.Surjective (f i)) :
    W.Has (P.push f) y ↔ ∃ x, W.Has P x ∧ (fun i ω => f i (x i ω)) = y := by
  refine ⟨?_, by rintro ⟨x,hx,rfl⟩; exact hx.post_push f⟩
  rw [Probe.push, World.has_transfer]
  rintro ⟨x,hx,ht⟩
  refine ⟨_, ((ht.post_tapSeq (fun i => Function.surjInv (hf i))).mono
    P.exists_le_tapSeq.choose_spec).add hx, ?_⟩
  funext i ω
  simp [Function.surjInv_eq]

namespace Probe

lemma le_push_iff (hf : ∀ i, Function.Surjective (f i)) :
    Q ≤ P.push f ↔ ∀ (W : World L) (x : W.Val X), W.Has P x → W.Has Q (fun i ω => f i (x i ω)) := by
  refine ⟨fun h W x hx => (hx.post_push f).mono h, fun h => le_iff.mpr fun W y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (World.has_push hf).mp hy
  exact h W x hx

lemma pull_le_iff_le_push (hf : ∀ i, Function.Surjective (f i)) (hp : tap a ≤ P) :
    Q.pull a f ≤ P ↔ Q ≤ P.push f := by
  rw [le_push_iff hf, le_iff]
  exact ⟨fun h W x hx => (World.has_pull.mp (h W x hx)).2,
    fun h W x hx => World.has_pull.mpr ⟨hx.mono hp, h W x hx⟩⟩

lemma tap_le_push (hf : ∀ i, Function.Surjective (f i)) (hp : tap a ≤ P) :
    tap a ≤ P.push f := by
  rw [← pull_le_iff_le_push hf hp, pull_tap]
  exact hp

lemma pull_push_le (hf : ∀ i, Function.Surjective (f i)) (hp : tap a ≤ P) :
    (P.push f).pull a f ≤ P :=
  (pull_le_iff_le_push hf hp).mpr le_rfl

lemma pull_push_exact (g : ∀ i, Z i →+ X i)
    (hf : ∀ i, Function.Surjective (f i)) (h : ∀ i, Function.Exact (g i) (f i))
    (hp : tap a ≤ P) :
    (P.push f).pull a f = P.transfer g (tap a) := by
  apply le_antisymm <;> refine le_iff.mpr ?_ <;> intro W x <;>
    rw [World.has_transfer, World.has_pull, World.has_push hf]
  · rintro ⟨z,hz,hx⟩
    refine ⟨?_, _, hx, ?_⟩
    · apply ((hx.mono hp).add (hz.post_tap (fun i => g i))).congr
      exact Eventually.of_forall fun i => funext fun _ => sub_add_cancel ..
    · funext i ω
      rw [map_sub, (h i _).mpr ⟨_, rfl⟩, sub_zero]
  · rintro ⟨hx,b,hb,hbe⟩
    refine ⟨_, (hx.sub (hb.mono hp)).post_tap (fun i => Function.invFun (g i)), ?_⟩
    apply hb.congr
    refine Eventually.of_forall fun i => funext fun ω => ?_
    have hr : x i ω - b i ω ∈ Set.range (g i) :=
      (h i _).mp (by rw [map_sub, sub_eq_zero]; exact congrFun (congrFun hbe.symm i) ω)
    rw [Pi.sub_apply, Pi.sub_apply, Function.invFun_eq hr, sub_sub_cancel]

lemma cap_push (g : ∀ i, Z i →+ X i)
    (hf : ∀ i, Function.Surjective (f i)) (h : ∀ i, Function.Exact (g i) (f i))
    (hp : tap a ≤ P) :
    (P.push f).cap a = P.cap a - (P.pull a g).cap a := by
  rw [← cap_pull_of_surjective _ _ (tap_le_push hf hp) (Eventually.of_forall hf),
    pull_push_exact g hf h hp,
    cap, len_transfer _ _ le_rfl, defect_tap_right (tap_le_pull _ _ _), sub_right_comm]
  rfl

lemma push_eq_of_exact (g : ∀ i, Z i →+ X i)
    (hf : ∀ i, Function.Surjective (f i)) (h : ∀ i, Function.Exact (g i) (f i))
    (hp : tap a ≤ P) (hq : Q.pull a f ≤ P)
    (hc : P.cap a = Q.cap a + (P.pull a g).cap a) :
    P.push f = Q := by
  have : (P.push f).cap a = Q.cap a := by rw [cap_push g hf h hp, hc, add_sub_cancel_right]
  exact (eq_of_len ((pull_le_iff_le_push hf hp).mp hq) (sub_left_inj.mp this.symm)).symm

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Project
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ a : ℝ} {Z : ScaledModel v κ} {b : Budget v.resPrime}

/-- Stage writable as quotient of a shape, supporting all strips. -/
structure Project (Z : ScaledModel v κ) (b : Budget v.resPrime) (a : ℝ) (S : Shape)
    {Y : Z.ι → Type} [∀ j, CommRing (Y j)]
    (q : ∀ j, S.X (Z.R j) →+ Y j) : Prop where
  pos : 0 < a
  surj (j) : Function.Surjective (q j)
  mul : ∃ β : Shape.Bilin S S S, ∀ j x y, q j (β.f x y) = q j x * q j y
  kills (I : Sector) (g : Strip b) (W : World Z.series) (x : W.Val (fun j => S.X (Z.R j))) :
    W.Has (Probe.tap 0 : Probe Z.series I _) x → (∀ j ω, q j (x j ω) = 0) →
    W.Has (Z.win I S 0 (fun r => g (r/a))) x

lemma radial_strip (ha : 0 < a) (g : Strip b) : Radial 0 (fun r => g (r/a)) := by
  simpa only [div_eq_inv_mul] using g.win.toRadial.dilate (inv_pos.mpr ha)

lemma energy_strip (ha : 0 < a) {g : Strip b} {E E' : ℝ}
    (hg : g.Low E) (h : a * E ≤ E') (r : ℝ) (hr : 0 < r) :
    r * (g (r/a) - 0) ≤ E' := by
  rw [sub_zero]
  refine le_trans ?_ h
  simpa only [← mul_assoc, mul_div_cancel₀ _ ha.ne'] using
    mul_le_mul_of_nonneg_left (hg _ (div_pos hr ha)) ha.le

namespace Project

variable [Z.WindowLaws]
variable {I : Sector} {S : Shape}
variable {Y : Z.ι → Type} [∀ j, CommRing (Y j)] [∀ j, Finite (Y j)]
variable {q : ∀ j, S.X (Z.R j) →+ Y j} (P : Project Z b a S q)

lemma tracks_win (ha : 0 < a)
    {F : Strip b → BProbe Z.series I (fun j => S.X (Z.R j))}
    (h : ∀ g, (F g).raw = Z.win I S 0 (fun r => g (r/a))) : Tracks F where
  ceil {t g} hc := by
    rw [BProbe.Ceil, h]
    exact Z.win_le_tap (radial_strip ha g) (fun _ hr => hc _ (div_pos hr ha))
  sup {f g k} hs := by
    apply BProbe.raw_injective
    rw [BProbe.raw_sup, h, h, h, Z.win_sup (radial_strip ha f) (radial_strip ha g),
      show k = f ⊔ g from Strip.ext_pos hs]
    rfl
  cool {f g t} ht hc := by
    apply BProbe.raw_injective
    have ht' : 0 + -t ≤ 0 := by simpa
    have hf := radial_strip ha f
    rw [BProbe.raw_cool _ ht, h, h, ← up_neg, Z.win_shift hf,
      ← up_zero, Z.win_raise (hf.shift _) ht']
    exact Z.win_congr ((hf.shift _).raise ht') (radial_strip ha g)
      (fun _ hr => (hc _ (div_pos hr ha)).symm)
  curved := by
    intro t f g k hc _ _ _ x
    rw [h, h, h]
    exact Z.interp_win (radial_strip ha f) (radial_strip ha g) (radial_strip ha k)
      hc.1 (fun _ hr => (hc.2 _ (div_pos hr ha)).le)
      (Eventually.of_forall fun _ => Env.typed_atom)

include P in
lemma pull_push (I : Sector) (g : Strip b) :
    ((Z.win I S 0 (fun r => g (r/a))).push q).pull 0 q =
      Z.win I S 0 (fun r => g (r/a)) := by
  have hf := Z.tap_le_win_zero (S := S) (I := I) (radial_strip P.pos g)
  refine le_antisymm (Probe.pull_push_le P.surj hf) (Probe.le_iff.mpr fun W x hx => ?_)
  obtain ⟨ht,hy⟩ := World.has_pull.mp hx
  obtain ⟨y,hy,he⟩ := (World.has_push P.surj).mp hy
  have hd := P.kills I g W (x-y) (ht.sub (hy.mono hf)) (fun j ω => by
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, sub_eq_zero]
    exact congrFun (congrFun he.symm j) ω)
  simpa only [sub_add_cancel] using hd.add hy

include P in
lemma len_push (I : Sector) (g : Strip b) :
    ((Z.win I S 0 (fun r => g (r/a))).push q).len =
      BProbe.scale Z.U I (Nat.card S.D * g.area) := by
  have hf := Z.tap_le_win_zero (S := S) (I := I) (radial_strip P.pos g)
  rw [← Probe.cap_zero, ← Probe.cap_pull_of_surjective q _
    (Probe.tap_le_push P.surj hf) (Eventually.of_forall P.surj), P.pull_push]
  simp only [div_eq_inv_mul]
  have h := inv_pos.mpr P.pos
  rw [Z.win_cap_zero (g.win.dilate h), logHaar_integral_mul h,
    mul_comm _ I.mass, mul_assoc, BProbe.scale_apply, Strip.area]

/-- The descended height probe. -/
def heights (I : Sector) (g : Strip b) : BProbe Z.series I Y where
  raw := (Z.win I S 0 (fun r => g (r/a))).push q
  floor := Probe.tap_le_push P.surj (Z.tap_le_win_zero (radial_strip P.pos g))
  bd := ⟨_, (P.len_push I g).le⟩

lemma cap (I : Sector) (g : Strip b) :
    (P.heights I g).cap = Nat.card S.D * g.area := by
  apply BProbe.scale_inj Z.U I
  rw [BProbe.scale_cap]
  exact P.len_push I g

lemma pull (I : Sector) (g : Strip b) :
    ((P.heights I g).pull q).raw = Z.win I S 0 (fun r => g (r/a)) :=
  P.pull_push I g

lemma tracks (I : Sector) : Tracks (P.heights I) :=
  tracks_of_pull P.surj (tracks_win P.pos (P.pull I))

variable {W : World Z.series} {g : Strip b}

lemma has {x : W.Val Y} :
    W.Has (P.heights I g).raw x ↔
    ∃ x', W.Has (Z.win I S 0 (fun r => g (r/a))) x' ∧ (fun j ω => q j (x' j ω)) = x :=
  World.has_push P.surj

lemma has_focus (c : Cut) (g : Strip b)
    (x : W.Val (fun j => S.X (Z.R j))) :
    W.Has (Z.view c S 0 (fun r => g (r/a))) x ↔
      W.Has (Probe.tap 0 : Probe Z.series c.I _) x ∧
      W.Has ((P.heights c.J g).raw.focus c.I 0) (fun j ω => q j (x j ω)) := by
  rw [ScaledModel.view, up_zero, ← P.pull, BProbe.raw_pull, ← Probe.pull_focus _ _ _ c.le,
    World.has_pull]

lemma has_mul (z : ∀ j, Y j) {x : W.Val Y} (hx : W.Has (P.heights I g).raw x) :
    W.Has (P.heights I g).raw (fun j ω => z j * x j ω) := by
  obtain ⟨β,hβ⟩ := P.mul
  choose t ht using fun j => P.surj j (z j)
  obtain ⟨x,hx',rfl⟩ := P.has.mp hx
  obtain ⟨_,hy⟩ := World.has_pull.mp (hx'.mono (Z.win_pull_bilin_le (radial_strip P.pos g) β t))
  exact P.has.mpr ⟨_,hy,funext fun j => funext fun _ => by rw [hβ, ht]⟩

lemma gate (d : Angle) {f g h : Strip b} (he : Strip.Gate d f g h)
    {x y : W.Val Y} (hx : W.Has (P.heights d.left f).raw x)
    (hy : W.Has (P.heights d.right g).raw y) :
    W.Has ((P.heights d.mid h).raw.focus d.all 0) (x * y) := by
  have he' : EnergyLe d.left d.right d.mid f g h := by
    intro s hs t ht u hu _ _ _ _ _ hr ha hv
    obtain ⟨h₁,h₂⟩ := d.radii hs ht hu hr.le ha hv
    exact he hr ha h₁ h₂
  obtain ⟨β,hβ⟩ := P.mul
  obtain ⟨x',hx',rfl⟩ := P.has.mp hx
  obtain ⟨y',hy',rfl⟩ := P.has.mp hy
  have hz := Z.has_view_bilin (c := ⟨d.all,d.mid,d.mid_le⟩)
    (radial_strip P.pos f) (radial_strip P.pos g) (radial_strip P.pos h)
    d.left_le d.right_le
    (by simpa only [div_eq_inv_mul] using he'.dilate (inv_pos.mpr P.pos))
    β hx' hy'
  exact ((P.has_focus _ _ _).mp hz).2.congr
    (Eventually.of_forall fun _ => funext fun _ => hβ ..)

end Project
end OAI.NumberTheory.Beal.Jets.Build
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_LateGhost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace Red

variable {R : Type} [CommRing R]
variable (k : ℕ)

variable {k}

instance instFinite [Finite R] : Finite (Red k R) := Finite.of_surjective _ (surj k)

end Red
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Over
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open NumberField
open scoped TensorProduct

variable (K : Type) [Field K] [NumberField K] (A : Type) [CommRing A]

namespace Over

variable {K A}

variable {n : ℕ}

def literal (hn : (n : A) = 0) : ModO K n →+* Over K A :=
  ModO.lift r (by rw [← map_natCast l, hn, map_zero])

omit [NumberField K] in
lemma literal_modO (hn : (n : A) = 0) (x : 𝓞 K) :
    literal hn (modO n x) = r x :=
  ModO.lift_modO ..

lemma literal_proj (hn : (n : A) = 0) (f : ZMod n →+* A) (x : ModO K n) (i : Ix K) :
    proj i (literal hn x) = f (ModO.equiv (basis K) n x i) := by
  obtain ⟨x,rfl⟩ := modO_surjective x
  rw [literal_modO, proj_r, ModO.equiv_modO, map_intCast]

end Over
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_StageRings
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Jets.Strip.instMax _root_.OAI.NumberTheory.Beal.Jets.Strip.instMin _root_.OAI.NumberTheory.Beal.Jets.Strip.instOrderBot _root_.OAI.NumberTheory.Beal.Jets.Strip.instPartialOrder
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.Strip.area_bot _root_.OAI.NumberTheory.Beal.Jets.Strip.bot_apply _root_.OAI.NumberTheory.Beal.Jets.Strip.inf_apply _root_.OAI.NumberTheory.Beal.Jets.Strip.sup_apply _root_.OAI.NumberTheory.Beal.Jets.Strip.tilt_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith NumberField
open OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime)

local notation "p" => v.resPrime.val

abbrev T (n : ℕ) (j : Z.ι) := W p n (Red p (Z.R j))

abbrev X (j : Z.ι) := Over K (T Z b.n j)

abbrev Q (j : Z.ι) := Red (p^b.n) (Z.R j)

lemma t_cast (n : ℕ) (j : Z.ι) : ((p^n : ℕ) : T Z n j) = 0 :=
  W.cast_p_pow Red.cast_self

def lit (j : Z.ι) : ModO K (p^b.n) →+* X Z b j :=
  Over.literal (t_cast Z b.n j)

lemma lit_modO (j : Z.ι) (x : 𝓞 K) : lit Z b j (modO _ x) = Over.r x :=
  Over.literal_modO ..

/-- Scalar ghost map. -/
@[expose] def late (s : ℕ) (j : Z.ι) : T Z b.n j →+* Q Z b j :=
  W.late (show b.n ≤ (2*b.n+s)+1 by omega)

/-- Evaluation on global literals at a given stage. -/
def branch (τ : Gal(K/ℚ)) (j : Z.ι) : 𝓞 K →+* Q Z b j :=
  (Red.mk _).comp ((Z.glob j).comp (MulSemiringAction.toRingHom _ _ τ⁻¹))

/-- Evaluation of frame elements at a ghost: its profile pullback is
the ghost probe. -/
def listen (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) : X Z b j →+* Q Z b j :=
  Over.lift (late Z b s j) (branch Z b τ j)

@[simp] lemma listen_l (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : T Z b.n j) :
    listen Z b s τ j (Over.l x) = late Z b s j x :=
  Over.lift_l ..

@[simp] lemma listen_r (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : 𝓞 K) :
    listen Z b s τ j (Over.r x) = branch Z b τ j x :=
  Over.lift_r ..

lemma listen_sum (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : X Z b j) :
    listen Z b s τ j x =
      ∑ i, late Z b s j (Over.proj i x) * branch Z b τ j (Over.basis K i) := by
  conv_lhs => rw [← Over.sum x, map_sum]
  simp

end OAI.NumberTheory.Beal.Jets.Build
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_WittView
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory
open OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] {Ω : World Z.series}
variable {c : Cut} {a : ℝ} {f : ℝ → ℝ}
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}

lemma view_cap_of_integrable {S} (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar) :
    (Z.view c S a f).cap (up a) =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - a ∂logHaar) := by
  rw [Probe.cap, ← view_const]
  exact view_len_sub hf (.const _) hi

lemma view_pull_final (hf : Radial a f) :
    (Z.view c (W.shape p (n+1)) a f).pull (up a) (fun _ => W.final) =
      Z.view c .id a (fun r => f (((p : ℝ)^n)⁻¹ * r)) := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  simpa only [Nat.cast_one, Nat.cast_pow, one_div] using
    (Z.view_pull_unary (c := c) hf (W.final_op p n) (by positivity) one_pos
      (W.reflects_final p n))

lemma view_pull_trunc_le (hf : Radial a f) (h : m ≤ n) :
    (Z.view c (W.shape p m) a f).pull (up a) (fun _ => (W.trunc h).toAddMonoidHom) ≤
      Z.view c (W.shape p n) a f := by
  simpa only [Nat.cast_one, div_one, one_mul] using
    (Z.view_pull_unary_le (c := c) hf (W.trunc_op p h) one_pos one_pos)

lemma view_push_trunc_succ (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar) :
    (Z.view c (W.shape p (n+1)) a f).push (fun _ => (W.trunc n.le_succ).toAddMonoidHom) =
      Z.view c (W.shape p n) a f := by
  apply Probe.push_eq_of_exact (fun _ => W.final)
    (fun _ => W.trunc_surjective _) (fun _ => W.exact_final)
    (tap_le_view hf) (view_pull_trunc_le hf _)
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have ht : 0 < ((p : ℝ)^n)⁻¹ := by positivity
  rw [view_pull_final hf, view_cap_of_integrable hf hi, view_cap_of_integrable hf hi,
    view_cap_of_integrable (hf.dilate ht) ((logHaar_integrable_mul ht _).mpr hi),
    logHaar_integral_mul ht (fun r => f r - a), ← map_add]
  simp [add_mul]

lemma has_trunc_lift (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar)
    {x} (hx : Ω.Has (Z.view c (W.shape p m) a f) x) (h : m ≤ n) :
    ∃ y, Ω.Has (Z.view c (W.shape p n) a f) y ∧ (fun j ω => W.trunc h (y j ω)) = x := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨x,hx,rfl⟩
  | succ n h ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    rw [← view_push_trunc_succ hf hi,
      World.has_push (fun _ => W.trunc_surjective _)] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨y,hy,rfl⟩

lemma has_view_ghost (hf : Radial a f)
    {x} (hx : Ω.Has (Z.view c (W.shape p (n+1)) a (fun r => f (((p^n : ℕ) : ℝ) * r))) x) :
    Ω.Has (Z.view c .id a f) (fun j ω => W.ghost (x j ω)) := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have h := Z.view_pull_unary_le (c := c) hf (W.ghost_op p n) one_pos (by positivity)
  simp only [Nat.cast_one, div_one] at h
  exact (World.has_pull.mp (hx.mono h)).2

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_Padic
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Beal.ScaledModel

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}

namespace CPLift

variable {p : ℕ} [Fact p.Prime] {F : Type}

section

variable [NormedField F] [IsAlgClosed F] [CompleteSpace F]
variable (w : PPlace K p) (e : K →+* F) (he : ∀ x, ‖e x‖ = w.place.abv x)
include he

lemma algCl :
    ∃ f : PadicAlgCl p →+* F, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (w.embedding x) = e x := by
  let i := w.extension w.embedding w.ofHom_embedding
  let := i.toRingHom.toAlgebra
  let g := w.place.extend e he
  let := g.toAlgebra
  have : IsScalarTower ℚ_[p] w.place.Completion (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  have : Algebra.IsAlgebraic w.place.Completion (PadicAlgCl p) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  let f : PadicAlgCl p →ₐ[w.place.Completion] F := IsAlgClosed.lift
  have heq (x) : f (i x) = g x := f.commutes x
  refine ⟨f.toRingHom, fun x => ?_, fun x => ?_⟩
  · change NumberField.place f.toRingHom x = spectralNorm ℚ_[p] _ x
    refine spectralNorm_unique_field_norm_ext (fun y => ?_) x
    change ‖f _‖ = _
    rw [← i.commutes, heq]
    exact (w.place.norm_extend ..).trans (norm_algebraMap' ..)
  · change f _ = _
    have h : i (algebraMap _ _ x) = w.embedding x := w.extension_apply ..
    rw [← h, heq]
    exact w.place.extend_apply ..

open UniformSpace.Completion in
lemma complex :
    ∃ f : ℂ_[p] →+* F, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (w.embedding x) = e x := by
  obtain ⟨g, hg, h⟩ := algCl w e he
  have hi : Isometry g := .of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hg]
  let f := extensionHom g hi.continuous
  refine ⟨f, fun x => ?_, fun x => (extensionHom_coe ..).trans (h _)⟩
  have cf : Continuous f := continuous_extension
  refine induction_on x ?_ ?_
  · exact isClosed_eq cf.norm continuous_norm
  · intro y
    rw [show f _ = g y from extensionHom_coe .., hg]
    exact (PadicComplex.norm_extends p _).symm
end

section

variable {A : Type} [NormedField A] [IsUltrametricDist A]
  [IsAlgClosed A] [CharZero A]

open UniformSpace
lemma approx_complex (w : PPlace K p) (e : K →+* A)
    (he : ∀ x, ‖e x‖ = w.place.abv x) {r : ℝ} (hr : 0 < r) :
    ∃ f : ℂ_[p] → A, (∀ x, f (w.embedding x) = e x) ∧
      (∀ x, ‖f x‖ = ‖x‖) ∧
      (∀ x y, ‖f (x+y) - (f x + f y)‖ ≤ r) ∧
      (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖f (x*y) - f x * f y‖ ≤ r) := by
  let g := algebraMap A (Completion A)
  obtain ⟨x0,hx0⟩ : ∃ x, 1 < w.place.abv x := w.place.isNontrivial.exists_abv_gt_one
  let : NontriviallyNormedField (Completion A) := .mk ⟨(e x0 : A), by
    rwa [Completion.norm_coe, he]⟩
  have : CharZero (Completion A) := (RingHom.charZero_iff g.injective).mp inferInstance
  have : IsUltrametricDist (Completion A) := IsUltrametricDist.of_normedAlgebra A
  have : IsAlgClosed (Completion A) := IsAlgClosed.of_denseRange (K:=A) (L:=Completion A) Completion.denseRange_coe
  have norm (x) : ‖g x‖ = ‖x‖ := Completion.norm_coe _
  obtain ⟨ι, hi, hi'⟩ := complex w (g.comp e) fun x => (norm _).trans (he x)
  choose f err val exact_ using fun x => approx g Completion.denseRange_coe hr (ι x)
  refine ⟨f, fun x => exact_ _ _ (hi' x), fun x => ?_, fun x y => ?_, fun x y hx hy => ?_⟩
  · rw [← norm, val, hi]
  · rw [← norm, map_sub, map_add]
    exact add_error (err x) (err y) (by rw [← map_add]; exact err _)

  · rw [← norm, map_sub, map_mul]
    apply mul_error (err x) (err y)
    · rw [← map_mul]; exact err _
    · rw [val, hi]; exact hx
    · rw [hi]; exact hy

end

variable {κ : ℝ}

structure Spec (L : ScaledModel v κ) (i : L.I) (n : ℕ)
    (c : ℂ_[v.resPrime] → L.B) : Prop where
  alg (x) : IsAlgebraic ℚ (c x)
  emb (x : K) : c (v.embedding x) = L.emb x
  val (x) : (L.lab i).av (c x) = ‖x‖ ^ L.t i
  add (x y) :
    (L.lab i).av (c (x+y) - (c x + c y)) ≤ (L.lab i).av v.resPrime.val ^ n
  mul {x y} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (L.lab i).av (c (x*y) - c x * c y) ≤ (L.lab i).av v.resPrime.val ^ n

lemma exists_spec (L : ScaledModel v κ) (i : L.I) (n : ℕ) :
    ∃ c, Spec L i n c := by
  obtain ⟨g⟩ := (L.lab i).hasQbar
  obtain ⟨e, he⟩ := factor g L.emb
  have ht := inv_pos.mpr (L.t_pos i)
  let a := powAbs _ (L.lab i).ultra ht
  let := (a.comp g.injective).toNormedField
  have : IsUltrametricDist (AlgebraicClosure ℚ) := by
    rw [IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm]
    intro x y
    change a (g (x+y)) ≤ _
    rw [map_add]
    exact powAbs_ultra _ _ _ _ _

  have gn (x) : ‖x‖ = (L.lab i).av (g x) ^ (L.t i)⁻¹ :=
    powAbs_apply (L.lab i).av (hv := (L.lab i).ultra) (ha := ht) (g x)
  let w : PPlace K v.resPrime := ⟨v,rfl⟩
  have he' (x) : ‖e x‖ = w.place.abv x := by
    rw [gn, he, L.av_emb, ← Real.rpow_mul (v.abv.nonneg _),
      mul_inv_cancel₀ (L.t_pos i).ne', Real.rpow_one]
    rfl
  have hp := pow_pos (L.lab i).av_p_pos n
  obtain ⟨f, hfe, hf, ha, hm⟩ := approx_complex w e he'
    (Real.rpow_pos_of_pos hp (L.t i)⁻¹)
  refine ⟨g ∘ f, fun x => @map_alg _ _ _ _ _ _ g
    (AlgebraicClosure.isAlgebraic ℚ) (f x), fun x =>
    (congrArg g (hfe x)).trans (he _), fun x => ?_, fun x y => ?_, fun {x y} hx hy => ?_⟩
  · rw [← hf, gn, ← Real.rpow_mul ((L.lab i).av.nonneg _),
      inv_mul_cancel₀ (L.t_pos i).ne', Real.rpow_one]
    rfl
  · apply (Real.rpow_le_rpow_iff ((L.lab i).av.nonneg _) hp.le ht).mp
    simpa only [gn, map_add, map_sub] using! ha x y
  · apply (Real.rpow_le_rpow_iff ((L.lab i).av.nonneg _) hp.le ht).mp
    simpa only [gn, map_mul, map_sub] using! hm x y hx hy

end CPLift

variable {κ : ℝ} (L : ScaledModel v κ)

section
variable (i : L.I) (n : ℕ)

/-- A copy of `ℂ_[p]` in the lab, accurate to precision `n`. -/
def cp : ℂ_[v.resPrime] → L.B := (CPLift.exists_spec L i n).choose

theorem cp_spec : CPLift.Spec L i n (L.cp i n) := (CPLift.exists_spec L i n).choose_spec

theorem cp_alg (x) : IsAlgebraic ℚ (L.cp i n x) := (L.cp_spec ..).alg x

@[simp] theorem cp_embedding (x : K) :
    L.cp i n (v.embedding x) = L.emb x := (L.cp_spec ..).emb x

@[simp] theorem av_cp (x) :
    (L.lab i).av (L.cp i n x) = ‖x‖ ^ L.t i := (L.cp_spec ..).val x

@[simp] theorem cp_zero : L.cp i n 0 = 0 := by
  simpa using L.cp_embedding i n 0

@[simp] theorem cp_one : L.cp i n 1 = 1 := by
  simpa [PadicComplex.coe_eq] using L.cp_embedding i n 1

theorem cp_mem_O {x} (hx : ‖x‖ ≤ 1) : L.cp i n x ∈ (L.lab i).O := by
  apply (L.lab i).mem_O_of_alg _ ((L.cp_spec ..).alg _)
  rw [av_cp]
  exact Real.rpow_le_one (norm_nonneg _) hx (L.t_pos i).le

end

section

/-- p-adic shadows in the stage rings. Used within the closed unit ball.
Eventually compatible with ring operations there. -/
def sec (x : ℂ_[v.resPrime]) (j : L.ι) : L.R j :=
  L.red j (L.cp j.1 (LocalModel.prec j.2) x)

variable {x y : ℂ_[v.resPrime]}

theorem eventually_cp_mem (hx : ‖x‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.cp j.1 (LocalModel.prec j.2) x ∈ (L.lab j.1).S j.2 := by
  apply L.eventually_iff.mpr
  refine Eventually.of_forall fun i => ?_
  exact (L.lab i).eventually_mem_S_seq (L.cp i · x) (fun n => L.cp_mem_O i n hx)

@[simp] theorem sec_zero (j : L.ι) : L.sec 0 j = 0 := by simp [sec]
@[simp] theorem sec_one (j : L.ι) : L.sec 1 j = 1 := by simp [sec]

@[simp] theorem sec_embedding (x : 𝓞 K) (j : L.ι) :
    L.sec (v.embedding x) j = L.glob j x := by simp [sec]

@[simp] theorem sec_natCast (n : ℕ) (j : L.ι) : L.sec n j = n := by
  simpa [PadicComplex.coe_eq] using L.sec_embedding n j

@[simp] theorem sec_intCast (n : ℤ) (j : L.ι) : L.sec n j = n := by
  simpa [PadicComplex.coe_eq] using L.sec_embedding n j

theorem sec_mul (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (x*y) j = L.sec x j * L.sec y j := by
  have hz : ‖x*y‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  filter_upwards [L.eventually_cp_mem hx, L.eventually_cp_mem hy,
    L.eventually_cp_mem hz] with j hx' hy' hz'
  unfold sec red
  rw [← LocalModel.red_mul _ hx' hy', LocalModel.red_eq_iff _ hz' (Subring.mul_mem _ hx' hy')]
  exact (L.cp_spec ..).mul hx hy

theorem sec_pow (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ∀ᶠ j in L.U.toFilter, L.sec (x^n) j = L.sec x j ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : ‖x^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    filter_upwards [L.sec_mul this hx, ih] with j hm ih
    rw [pow_succ, hm, ih, pow_succ]

end
end OAI.NumberTheory.Beal.ScaledModel
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_WittScale
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ScaledModel

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter
open OAI.NumberTheory.ABC.Witt Jets

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (L : ScaledModel v κ)
local notation "p" => v.resPrime.val
variable {x : ℂ_[v.resPrime.val]}

/-- Section with arbitrary precision choice as a function of the stage precision. -/
def sample (f : ℕ → ℕ) (x : ℂ_[p]) (j : L.ι) : L.R j :=
  L.red j (L.cp j.1 (f (LocalModel.prec j.2)) x)

lemma cp_ne (h : x ≠ 0) (i n) : L.cp i n x ≠ 0 := by
  intro h0
  have hp : (0:ℝ) < ‖x‖ ^ L.t i := by positivity
  rwa [← L.av_cp i n, h0, map_zero, lt_self_iff_false] at hp

lemma sample_dvd (hx : ‖x‖ ≤ 1) (h : x ≠ 0) (f g : ℕ → ℕ) :
    ∀ᶠ j in L.U, sample L f x j ∣ sample L g x j := by
  rw [L.eventually_iff]
  refine Eventually.of_forall fun i => ?_
  let c (n : ℕ) := L.cp i (g n) x / L.cp i (f n) x
  have hc (n : ℕ) : c n ∈ (L.lab i).O := by
    refine (L.lab i).mem_O_of_alg ?_ ?_
    · unfold c
      rw [map_div₀, L.av_cp, L.av_cp]
      exact div_self_le_one _
    · unfold c
      rw [div_eq_mul_inv]
      exact (L.cp_alg ..).mul (L.cp_alg ..).inv
  filter_upwards [(L.lab i).eventually_mem_S_seq c hc,
    (L.lab i).eventually_mem_S_seq (fun n => L.cp i (f n) x) (fun n => L.cp_mem_O i (f n) hx)] with k hc hk
  refine ⟨(L.lab i).red k (c (LocalModel.prec k)), ?_⟩
  unfold sample red; dsimp
  rw [← LocalModel.red_mul _ hk hc]
  simp [c, mul_div_cancel₀ _ (cp_ne L h _ _)]

lemma val_associated_sec (hx : ‖x‖ ≤ 1) (h : x ≠ 0) :
    ∃ y, L.Val y (κ * (-Real.log ‖x‖)) ∧
      (∀ᶠ j in L.U, y j ∣ L.sec x j) ∧ (∀ᶠ j in L.U, L.sec x j ∣ y j) := by
  refine ⟨sample L (fun _ => 0) x, ?_, sample_dvd L hx h _ id, sample_dvd L hx h id _⟩
  refine ⟨fun i => L.cp i 0 x, Eventually.of_forall fun _ => ⟨L.cp_mem_O _ _ hx, cp_ne L h _ _⟩,
    Eventually.of_forall fun _ => rfl, ?_⟩
  apply (L.tendsto_bt.mul_const _).congr
  intro i
  rw [L.av_cp, Real.log_rpow (norm_pos_iff.mpr h), mul_assoc, mul_neg]

variable {L} [WindowLaws L]
variable {c : Cut} {a : ℝ} {f : ℝ → ℝ}
variable {n : ℕ} {Ω : World L.series}

lemma view_pull_witt_dvd (hf : Radial a f) {x y : ∀ j, L.R j}
    (h : ∀ᶠ j in L.U, x j ∣ y j) :
    (L.view c (W.shape p n) a f).pull (up a) (fun j => .mulLeft (W.teich (y j))) ≤
      (L.view c (W.shape p n) a f).pull (up a) (fun j => .mulLeft (W.teich (x j))) := by
  obtain ⟨z,hz⟩ : ∃ z : ∀ j, L.R j, ∀ᶠ j in L.U, y j = x j * z j := by
    choose! z hz using fun j (h : x j ∣ y j) => h
    exact ⟨z,h.mono hz⟩

  rw [Probe.le_iff]
  intro Ω u
  rw [World.has_pull, World.has_pull]
  rintro ⟨ht,hu⟩
  refine ⟨ht, (has_view_bilin_const hf (W.mul_op p n) (fun j => W.teich (z j)) hu).congr ?_⟩
  filter_upwards [hz] with j hj
  funext ω
  change W.teich (z j) * (W.teich (x j) * u j ω) = W.teich (y j) * u j ω
  rw [hj, mul_comm (x j), map_mul, mul_assoc]

lemma view_pull_witt_sec (hf : Radial a f) (hx : ‖x‖ ≤ 1) (h : x ≠ 0) :
    (L.view c (W.shape p n) a f).pull (up a) (fun j => .mulLeft (W.teich (L.sec x j))) =
      L.view c (W.shape p n) a (fun r => max a (f r - (κ * (-Real.log ‖x‖)) / r)) := by
  obtain ⟨_,hv,h₁,h₂⟩ := val_associated_sec L hx h
  rw [le_antisymm (view_pull_witt_dvd hf h₁) (view_pull_witt_dvd hf h₂)]
  exact view_pull_scale hf hv

omit [WindowLaws L] in
lemma pow_root (L : ScaledModel v κ) (n : ℕ) :
    ∃ y, L.Val y (κ * (Real.log p / (p : ℝ)^n)) ∧
      ∀ᶠ j in L.U, y j ^ (p ^ n) ∣ (p : L.R j) := by
  have hp := pow_pos v.resPrime.prop.pos n
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hp
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne'] at hx
    exact (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero) hx.symm
  have hx₁ : ‖x‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg x) hp.ne', ← norm_pow, hx]
    exact (Local.norm_p_lt_one ..).le
  obtain ⟨y,hv,hd,_⟩ := val_associated_sec L hx₁ hx₀
  refine ⟨y, ?_, ?_⟩
  · have he := congrArg (fun x => Real.log ‖x‖) hx
    rw [norm_pow, Real.log_pow, Nat.cast_pow, Local.norm_p, Real.log_inv] at he
    have hp' : 0 < (p : ℝ)^n := by exact_mod_cast hp
    rwa [show Real.log p / (p : ℝ)^n = -Real.log ‖x‖ from
      (div_eq_iff hp'.ne').mpr (by rw [neg_mul, mul_comm, he, neg_neg])]
  · filter_upwards [hd,L.sec_pow hx₁ (p^n)] with j hd he
    rw [hx, sec_natCast] at he
    rw [he]
    exact pow_dvd_pow_of_dvd hd _

lemma has_view_witt_kernel (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * (Real.log p / (p : ℝ)^n))
    {z} (hz : Ω.Has (Probe.tap (up a) :
      Probe L.series c.I (fun j => W p n (L.R j))) z)
    (hk : ∀ j ω, W.map (Red.mk p) (z j ω) = 0) :
    Ω.Has (L.view c (W.shape p n) a f) z := by
  obtain ⟨_,hv,hd⟩ := pow_root L n
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  refine has_view_of_range hf hv he ht ha (hd.mono fun j hd ω => ?_)
  obtain ⟨y,hy⟩ := W.teich_dvd_of_reduction hd _ (hk j ω)
  exact ⟨y,hy.symm⟩

lemma has_view_scalar_kernel (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * (n * Real.log p))
    {z} (hz : Ω.Has (Probe.tap (up a) : Probe L.series c.I L.R) z)
    (hk : ∀ j ω, Red.mk (p^n) (z j ω) = 0) :
    Ω.Has (L.view c .id a f) z := by
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  refine has_view_of_dvd hf (L.val_p.pow n) (by rwa [mul_left_comm]) ht ha
    (Eventually.of_forall fun j ω => ?_)
  simpa only [Nat.cast_pow] using Red.mk_eq_zero.mp (hk j ω)

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Base
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}

local notation "p" => v.resPrime.val

lemma enough (hs : s ≤ b.shifts) :
    (p:ℝ)^s * b.energy ≤ b.n * Real.log p := by
  obtain ⟨d,hd,h,_⟩ := b.enough
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (prime_gt _).le hs) b.pos.le).trans (h.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (log_prime_pos _).le))

include hκ

/-- The ghost stage looks at higher frequencies than the main stage. -/
lemma high (hs : s ≤ b.shifts) :
    Project Z b (κ * p^s) .id (Y := Q Z b) (fun _ => (Red.mk (p^b.n)).toAddMonoidHom) := by
  have ha : 0 < κ * p^s := mul_pos hκ (pow_pos (one_pos.trans (prime_gt _)) _)
  refine ⟨ha, fun _ => Red.surj _, ⟨Shape.mul, fun _ _ _ => map_mul (Red.mk _) ..⟩, ?_⟩
  intro I g W x hx hk
  rw [← Z.view_full]
  exact Z.has_view_scalar_kernel (radial_strip ha g)
    (energy_strip ha (fun _ => g.low)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (enough b hs) hκ.le))
    (by rwa [up_zero]) hk

lemma low_enough (hk : k ≤ b.n) :
    κ / p^(2*b.n) * b.energy ≤ κ * (Real.log p / p^k) := by
  have he : b.energy ≤ b.n * Real.log p := by simpa using enough b (Nat.zero_le _)
  have hn : (b.n:ℝ) ≤ (p:ℝ)^b.n := by
    exact_mod_cast (Nat.lt_pow_self v.resPrime.prop.one_lt).le
  have hp := prime_gt v.resPrime
  have hp' := one_pos.trans hp
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), two_mul, pow_add]
  calc
    _ ≤ ((p:ℝ)^b.n * Real.log p) * p^b.n := by
      have hp1 := hp.le
      have := log_prime_pos v.resPrime
      gcongr
      exact he.trans (by gcongr)
    _ = _ := by ring

/-- Before coefficient extension: main frame at an intermediate precision k. -/
lemma deep (hk : k ≤ b.n) :
    Project Z b (κ / p^(2*b.n)) (W.shape p k) (Y := T Z k)
      (fun _ => (W.map (Red.mk p)).toAddMonoidHom) := by
  have ha : 0 < κ / p^(2*b.n) := div_pos hκ (pow_pos (one_pos.trans (prime_gt _)) _)
  refine ⟨ha, fun _ => W.map_surj _ (Red.surj _),
    ⟨W.mul_op p k, fun _ _ _ => map_mul (W.map _) ..⟩, ?_⟩
  intro I g Ω x hx hz
  rw [← Z.view_full]
  exact Z.has_view_witt_kernel (radial_strip ha g)
    (energy_strip ha (fun _ => g.low) (low_enough hκ b hk))
    (by rwa [up_zero]) hz

/-- The base probe. -/
abbrev base (I : Sector) (g : Strip b) : BProbe Z.series I (T Z b.n) :=
  (deep Z hκ b le_rfl).heights I g

variable {I : Sector} {Ω : World Z.series}

/-- A main reading supplies a ghost reading. Lift to raw Witt vectors with
enough slots, then apply the homogeneous ghost map. -/
lemma has_late (hs : s ≤ b.shifts) (g : Strip b)
    {x} (hx : Ω.Has (base Z hκ b I g).raw x) :
    Ω.Has ((high Z hκ b hs).heights I g).raw (fun j ω => late Z b s j (x j ω)) := by
  obtain ⟨y,hy,rfl⟩ := (deep Z hκ b le_rfl).has.mp hx
  have hw : Window 0 (fun r => g (r / (κ / p^(2*b.n)))) := by
    simpa only [div_eq_inv_mul] using
      g.win.dilate (inv_pos.mpr (deep Z hκ b le_rfl).pos)
  rw [← Z.view_full] at hy
  obtain ⟨z,hz,rfl⟩ := Z.has_trunc_lift hw.toRadial hw.logIntegrable hy
    (show b.n ≤ 2*b.n+s+1 by omega)
  refine (high Z hκ b hs).has.mpr
    ⟨fun j ω => W.ghost (z j ω), ?_, funext fun _ => funext fun _ => (W.late_trunc ..).symm⟩
  rw [← Z.view_full]
  apply Z.has_view_ghost (radial_strip (high Z hκ b hs).pos g)
  have hp := one_pos.trans (prime_gt v.resPrime)
  have e (r : ℝ) : (p:ℝ)^(2*b.n+s) * r / (κ * p^s) = r / (κ / p^(2*b.n)) := by
    rw [pow_add]
    field_simp
  simpa only [Nat.cast_pow, e]

lemma base_teich (I : Sector) {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) (hne : z ≠ 0)
    {f g : Strip b}
    (hg : ∀ r, 0 < r → g r = max 0 (f r - p^(2*b.n) * (-Real.log ‖z‖) / r)) :
    (base Z hκ b I f).pull (fun j => .mulLeft (W.teich (Red.mk p (Z.sec z j)))) =
      base Z hκ b I g := by
  let M := deep Z hκ b le_rfl
  apply (BProbe.pull_inj _ (Eventually.of_forall M.surj)).mp
  rw [BProbe.pull_pull]
  have e := BProbe.pull_pull (base Z hκ b I f)
    (fun _ => (W.map (Red.mk p)).toAddMonoidHom)
    (fun j => .mulLeft (W.teich (Z.sec z j)))
  refine ((BProbe.pull_congr _ ?_).trans e.symm).trans ?_
  · exact Eventually.of_forall fun j x => by simp
  apply BProbe.raw_injective
  rw [BProbe.raw_pull, M.pull, M.pull, ← Z.view_full]
  have hf := radial_strip M.pos f
  rw [← up_zero]
  refine (Z.view_pull_witt_sec hf hz hne).trans ?_
  rw [Z.view_full]
  apply Z.win_congr
    (hf.tilt (mul_nonneg hκ.le (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz))))
    (radial_strip M.pos g)
  intro r hr
  rw [hg _ (div_pos hr M.pos)]
  congr 2
  have hp := one_pos.trans (prime_gt v.resPrime)
  field_simp

end OAI.NumberTheory.Beal.Jets.Build
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Place
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instMax _root_.OAI.NumberTheory.Beal.Jets.Strip.instMin _root_.OAI.NumberTheory.Beal.Jets.Strip.instOrderBot _root_.OAI.NumberTheory.Beal.Jets.Strip.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith NumberField Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime) {P : Prism v.resPrime K}

local notation "p" => v.resPrime.val

/-- Properties of the placement needed in building the frame. -/
structure Placed (C : Coeff Z.U P.R (X Z b)) : Prop where
  compatibility (x : 𝓞 K) :
    ∀ᶠ j in Z.U, C.rep (P.of x) j = lit Z b j (modO _ x)
  teich {x} (hx : P.isTeich x) (hne : x ≠ 0) :
    ∃ z : ℂ_[p], ‖z‖ ≤ 1 ∧ z ≠ 0 ∧
      (∀ i, P.w i x = (p:ℝ)^(2*b.n) * (-Real.log ‖z‖)) ∧
      ∀ᶠ j in Z.U, C.rep x j = Over.l (W.teich (Red.mk p (Z.sec z j)))
  eta (s : ℕ) (τ : Gal(K/ℚ)) :
    ∀ᶠ j in Z.U, listen Z b s τ j (C.rep (P.eta (s, emb v τ)) j) = 0

end OAI.NumberTheory.Beal.Jets.Build
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Tap
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}

local notation "p" => v.resPrime.val

variable {I : Sector} {Ω : World Z.series}
variable {D : Band} {t : ℝ}

omit [Z.WindowLaws] in
lemma small_int (i : Z.I) (z : ℤ) :
    (Z.lab i).av z < 1 ↔ (z : ZMod p) = 0 := by
  rw [← map_intCast Z.emb, Z.av_emb, ← v.norm_embedding, map_intCast,
    ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    ← Real.one_rpow (Z.t i), Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one (Z.t_pos i),
    Padic.norm_intCast_lt_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Reading a period taps a literal digit. -/
lemma digit (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    {a : ℝ} (ha : 0 < a)
    (x : Ω.Val (fun _ => ZMod p))
    (hx : Ω.Has (Z.win I .id 0 (fun r => g (r/a))) (fun j ω => (x j ω).val)) :
    Ω.At (up t) x := by
  have hi := D.isBand.dilate (inv_pos.mpr ha)
  refine Z.at_of_win hi ⟨1, one_pos, (pow_one _).symm⟩
    ((D.covers (prime_gt _) hD.ge).dilate (inv_pos.mpr ha))
    (fun _ c => c.val) (Eventually.of_forall fun i => ⟨?_,?_,?_⟩) (I := I) ?_
  · exact fun _ => natCast_mem _ _
  · intro c
    simpa [ZMod.pow_card] using small_int Z i ((c.val:ℤ)^p - c.val)
  · intro c d hne
    refine le_antisymm ((Z.lab i).av_le_one
      (sub_mem (natCast_mem _ _) (natCast_mem _ _))) (not_lt.mp ?_)
    simpa [hne, sub_eq_zero] using small_int Z i ((c.val:ℤ) - d.val)
  · rw [← Z.win_congr (radial_strip ha g) (hi.window_rise 0 t).toRadial
      (fun r hr => by rw [hg.2 _ (div_pos hr ha), div_eq_inv_mul]; rfl)]
    simpa only [ScaledModel.red, LocalModel.red_natCast]

omit [Z.WindowLaws] in
lemma final_eq (k : ℕ) (j : Z.ι) (x : ℕ) :
    W.map (Red.mk p) (W.final (x : Z.R j)) =
      (p : T Z (k+1) j)^k * (x : T Z (k+1) j) := by
  rw [W.map_final, map_natCast, W.p_pow_final Red.cast_self, mul_comm]
  simpa using map_nsmul (W.final («p» := p) (n := k)) x (1 : Red p (Z.R j))

include hκ

lemma deep_trunc (hk : k+1 ≤ b.n) (g : Strip b)
    (x : Ω.Val (fun _ => ℕ))
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw (fun j ω => (x j ω : T Z (k+1) j))) :
    Ω.Has ((deep Z hκ b (show k ≤ b.n by omega)).heights I g).raw
      (fun j ω => (x j ω : T Z k j)) := by
  obtain ⟨y,hy,he⟩ := Project.has _ |>.mp hx
  rw [← Z.view_full] at hy
  have hz := hy.mono
    (Z.view_pull_trunc_le («p» := p) (c := .full I) (radial_strip (deep Z hκ b hk).pos g) k.le_succ)
  have hz := (World.has_pull.mp hz).2
  rw [Z.view_full] at hz
  refine (Project.has _).mpr ⟨_,hz,funext fun j => funext fun ω => ?_⟩
  exact (congrArg (W.trunc k.le_succ) (congrFun (congrFun he j) ω)).trans (map_natCast ..)

lemma deep_digit (hk : k+1 ≤ b.n)
    (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    {x : Ω.Val (fun _ => ZMod p)} (ht : Ω.Typed I x) (ha : Ω.At 0 x)
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw
      (fun j ω => (p:T Z (k+1) j)^k * (x j ω).val)) :
    Ω.At (up t) x := by
  let M := deep Z hκ b hk
  let a : ℝ := κ / p^(2*b.n)
  have hp := one_pos.trans (prime_gt v.resPrime)
  have hr := radial_strip M.pos g
  let y : Ω.Val Z.R := fun j ω => (x j ω).val
  have hy : Ω.Has (Probe.tap 0 : Probe Z.series I _) y :=
    World.has_tap.mpr ⟨ht.map (fun j z => (z.val : Z.R j)), ha.map (fun j z => (z.val : Z.R j))⟩
  refine digit Z b hD hg (a := p^k*a) (mul_pos (pow_pos hp _) M.pos) (I := I) x ?_
  have e := Z.view_pull_final («p» := p) (c := .full I) (n := k) hr
  simp only [← div_eq_inv_mul, div_div, Z.view_full, up_zero] at e
  rw [← e, ← M.pull]
  exact World.has_pull.mpr ⟨hy,BProbe.has_pull.mpr
    ⟨BProbe.tap_map hy _, hx.congr
      (Eventually.of_forall fun j => funext fun ω => (final_eq Z k j _).symm)⟩⟩

lemma deep_at (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (x : Ω.Val (fun _ => ℕ)) (ht : Ω.Typed I x) (ha : Ω.At 0 x) (hk : k ≤ b.n)
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw (fun j ω => (x j ω : T Z k j))) :
    Ω.At (up t) (fun j ω => x j ω % p^k) := by
  induction k with
  | zero => simpa [Nat.mod_one] using Ω.at_const (up t) (fun _ => (0:ℕ))
  | succ k ih =>
    have hy := ih (by omega) (deep_trunc Z hκ b hk g x hx)
    let d (m : ℕ) : ZMod p := ((m / p^k : ℕ) : ZMod p)
    have he (m : ℕ) : m % p^(k+1) = m % p^k + p^k * (d m).val := by
      rw [pow_succ, Nat.mod_mul]
      simp [d, ZMod.val_natCast]
    simp_rw [he]
    apply hy.map₂ _ (fun _ m z => m + p^k * (z : ZMod p).val)
    refine deep_digit Z hκ b hk hD hg (ht.map (fun _ => d)) (ha.map (fun _ => d)) ?_
    refine (hx.sub ((World.has_tap.mpr
      ⟨(ht.map (fun _ m => m % p^k)).map _, hy.map (fun j m => (m:T Z (k+1) j))⟩).mono
      (((deep Z hκ b hk).tracks I).ceil hg.ceil))).congr ?_
    refine Eventually.of_forall fun j => funext fun ω => ?_
    have := cast_mod (t_cast Z (k+1) j) (x j ω)
    rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at this
    exact (sub_eq_iff_eq_add'.mpr this.symm)

lemma base_at (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (f : ∀ j, ZMod (p^b.n) →+* T Z b.n j) (x : Ω.Val (fun _ => ZMod (p^b.n)))
    (ht : Ω.Typed I x) (ha : Ω.At 0 x)
    (hx : Ω.Has (base Z hκ b I g).raw (fun j ω => f j (x j ω))) :
    Ω.At (up t) x := by
  have hm (j) (z : ZMod (p^b.n)) : f j z = z.val := by
    simpa using map_natCast (f j) z.val
  simp only [hm] at hx
  have h := deep_at Z hκ b hD hg _ (ht.map (fun _ => ZMod.val)) (ha.map _) le_rfl hx
  exact (h.map (fun _ m => (m : ZMod (p^b.n)))).congr (Eventually.of_forall fun _ =>
    funext fun _ => by rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val])

omit hκ in
lemma cap_le_of_input {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {A B : ι → Type}
    [∀ i, Finite (A i)] [∀ i, AddCommGroup (A i)]
    [∀ i, Finite (B i)] [∀ i, AddCommGroup (B i)]
    {P : BProbe L I A} {F : BProbe L I B} (f : ∀ i, A i → B i)
    (h : ∀ (W : World L) (x : W.Val A), W.Typed I x → W.At 0 x →
      W.Has F.raw (fun i ω => f i (x i ω)) → W.Has P.raw x) :
    P.cap ≤ F.cap := by
  have ht : ∀ᶠ i in u, (Env.atom I (A i)).Typed I (f i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have hm : (P.raw.read (fun _ => id) : Read L (fun i => Env.atom I (A i))) ≤
      F.raw.read f := by
    refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_read ht, World.sees_read (Eventually.of_forall fun _ => Env.typed_atom)]
    exact fun ⟨hx,hf⟩ => ⟨hx,h W x (World.assigns_atom.mp hx).1 (World.assigns_atom.mp hx).2 hf⟩
  have hc := (Read.cost_mono hm).trans (F.raw.read_ub_bot ht).cost
  rw [Probe.cost_read_id, Probe.defect_of_ge P.floor, Probe.defect_of_ge F.floor,
    Probe.len_tap_zero, sub_zero, Probe.len_tap_zero, sub_zero, Read.cost_bot, zero_add] at hc
  rwa [← BProbe.scale_le u I, BProbe.scale_cap, BProbe.scale_cap]

/-- Ghost reading costs at least the normalized area, by comparison on
input of a literal digit. -/
lemma le_cap_high (hs : s ≤ b.shifts) (I : Sector)
    (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (f : ∀ j, X Z b j →+* Q Z b j) :
    g.area ≤ (((high Z hκ b hs).heights I g).pull (fun j => (f j).toAddMonoidHom)).cap := by
  have he : (BProbe.tap t : BProbe Z.series I (fun _ => ZMod p)).cap = g.area := by
    rw [BProbe.cap_tap hg.1, hg.area, hD.len, Nat.card_eq_fintype_card, ZMod.card, mul_comm]
  rw [← he]
  refine cap_le_of_input (fun j z => (z.val : X Z b j)) (fun W x ht ha hx => ?_)
  let H := high Z hκ b hs
  rw [BProbe.raw_tap hg.1, World.has_tap]
  refine ⟨ht, digit Z b hD hg H.pos (I := I) x ?_⟩
  rw [← H.pull, BProbe.has_pull]
  refine ⟨World.has_tap.mpr ⟨ht.map (fun j z => (z.val : Z.R j)),
    ha.map (fun j z => (z.val : Z.R j))⟩, ?_⟩
  exact (BProbe.has_pull.mp hx).2.congr (Eventually.of_forall fun j => funext fun ω =>
    (map_natCast (f j) _).trans (map_natCast (Red.mk _) _).symm)

end OAI.NumberTheory.Beal.Jets.Build
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Main
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}

local notation "p" => v.resPrime.val

open Over

lemma has_focus_sup {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {A Y : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {I J : Sector} (h : J ≤ I)
    {D : Type} (s : Finset D) (P : BProbe L J Y)
    (f : D → ∀ i, A i →+ Y i) {W : World L} {x : W.Val A} :
    W.Has ((s.sup (fun d => P.pull (f d))).raw.focus I 0) x ↔
      W.Has (Probe.tap 0 : Probe L I _) x ∧
      ∀ d ∈ s, W.Has (P.raw.focus I 0) (fun i ω => f d i (x i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Probe.focus_tap _ h]
  | @insert d s _ ih =>
    rw [Finset.sup_insert, BProbe.raw_sup, Probe.focus_sup _ _ _ h, World.has_sup, ih,
      BProbe.raw_pull, ← Probe.pull_focus _ _ _ h, World.has_pull,
      Finset.forall_mem_insert, and_and_and_comm, and_self]

/-- Main profile at the frame. -/
def mainProbe (I : Sector) (g : Strip b) : BProbe Z.series I (X Z b) :=
  Finset.univ.sup (fun i => (base Z hκ b I g).pull (fun _ => proj i))

variable {Z b hκ} {I J : Sector} {Ω : World Z.series} {g : Strip b}
variable {x y : Ω.Val (X Z b)}

local notation "F" => mainProbe Z hκ b
local notation "B" => base Z hκ b
local notation "M" => deep Z hκ b le_rfl

lemma tracks_main : Tracks (F I) :=
  tracks_finset_sup _ (fun _ => ((M).tracks I).pull _)

lemma has_focus_main (h : J ≤ I) :
    Ω.Has ((F J g).raw.focus I 0) x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      ∀ i, Ω.Has ((B J g).raw.focus I 0) (fun j ω => proj i (x j ω)) := by
  rw [mainProbe, has_focus_sup h]
  simp

lemma has_main :
    Ω.Has (F I g).raw x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      ∀ i, Ω.Has (B I g).raw (fun j ω => proj i (x j ω)) := by
  simpa only [Probe.focus_self] using
    has_focus_main (hκ := hκ) (J := I) (x := x) (g := g) le_rfl

lemma cap_main :
    (F I g).cap = b.n * (Module.finrank ℚ K * g.area) := by
  let P := Probe.pi (fun _ : Ix K => (B I g).raw)
  have e : (F I g).raw = P.pull 0 (fun _ => equiv.toAddMonoidHom) := by
    unfold P
    apply le_antisymm <;> refine Probe.le_iff.mpr (fun W z => ?_) <;>
      rw [World.has_pull, World.has_pi, has_main] <;> exact id
  have hp : Probe.tap 0 ≤ P := Probe.le_iff.mpr (fun W z hz =>
    World.has_tap.mpr ⟨hz.typed, World.at_pi.mpr (fun i =>
      (World.has_tap.mp ((World.has_pi.mp hz i).mono (B I g).floor)).2)⟩)
  have c : (F I g).cap = ∑ _i : Ix K, (B I g).cap := by
    apply BProbe.scale_inj Z.U I
    rw [BProbe.scale_cap, e, ← Probe.cap_zero,
      Probe.cap_pull_of_surjective _ _ hp (Eventually.of_forall (fun _ => equiv.surjective)),
      Probe.cap_zero, map_sum]
    simp only [P, Probe.len_pi, BProbe.scale_cap]
  rw [c, Finset.sum_const, base, Project.cap]
  simp [Ix, mul_left_comm]

lemma has_main_mul (hx : Ω.Has (F I g).raw x) (y : ∀ j, X Z b j) :
    Ω.Has (F I g).raw (fun j ω => y j * x j ω) := by
  obtain ⟨ht,hb⟩ := has_main.mp hx
  refine has_main.mpr ⟨BProbe.tap_map ht _, fun i => ?_⟩
  refine (World.has_sum (d := Finset.univ) (fun k _ =>
    (M).has_mul (fun j => proj i (y j * r (basis K k))) (hb k))).congr
    (Eventually.of_forall (fun j => funext fun ω => ?_))
  rw [proj_mul_left, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

lemma stable_main (z : ∀ j, X Z b j) :
    (F I g).pull (fun j => .mulLeft (z j)) ≤ F I g :=
  BProbe.le_iff.mpr fun _ _ hx =>
    BProbe.has_pull.mpr ⟨hx.mono (F I g).floor, has_main_mul hx z⟩

lemma gate_main (a : Angle) {f g h : Strip b} (he : Strip.Gate a f g h)
    (hx : Ω.Has (F a.left f).raw x) (hy : Ω.Has (F a.right g).raw y) :
    Ω.Has ((F a.mid h).raw.focus a.all 0) (x * y) := by
  refine (has_focus_main a.mid_le).mpr ⟨?_, fun i => ?_⟩
  · obtain ⟨tx,ax⟩ := World.has_tap.mp (has_main.mp hx).1
    obtain ⟨ty,ay⟩ := World.has_tap.mp (has_main.mp hy).1
    exact World.has_tap.mpr ⟨(tx.mono a.left_le).map₂ (ty.mono a.right_le) fun _ a b => a * b, ax.map₂ ay fun _ a b => a * b⟩
  · refine (World.has_sum (d := Finset.univ) (fun k _ =>
      (M).gate a he ((has_main.mp (has_main_mul hx (fun _ => r (basis K k)))).2 i)
        ((has_main.mp hy).2 k))).congr (Eventually.of_forall (fun j => funext fun ω => ?_))
    rw [Pi.mul_apply, Pi.mul_apply, proj_mul_left, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Pi.mul_apply, Pi.mul_apply, mul_comm, mul_comm _ (x j ω)]

lemma saturate_main {D : Band} {t : ℝ} (hD : Period v.resPrime D) (hg : g.Flat D t) :
    (F I g).pull (fun j => (lit Z b j).toAddMonoidHom) = BProbe.tap t := by
  refine le_antisymm ((BProbe.le_tap hg.1).mpr ((tracks_main.ceil hg.ceil).pull hg.1 _))
    (BProbe.le_iff.mpr fun W z hz => ?_)
  obtain ⟨ht,hz'⟩ := BProbe.has_pull.mp hz
  obtain ⟨tz,az⟩ := World.has_tap.mp ht
  rw [BProbe.raw_tap hg.1, World.has_tap]
  let e := ModO.equiv (basis K) (p^b.n)
  have a : W.At (up t) (fun j ω => e (z j ω)) := by
    let c (j : Z.ι) := ZMod.castHom (ringChar.dvd (t_cast Z b.n j)) (T Z b.n j)
    refine World.at_pi.mpr fun i => base_at Z hκ b hD hg c _
      (tz.map (fun _ z => e z i)) (az.map (fun _ z => e z i))
      (((has_main.mp hz').2 i).congr
        (Eventually.of_forall fun j => funext fun ω => by
          obtain ⟨w, hw⟩ := modO_surjective (z j ω)
          change proj i (lit Z b j _) = _
          rw [← hw, lit_modO, ← literal_modO (t_cast Z b.n j)]
          exact literal_proj _ (c j) _ i))
  exact ⟨tz, (a.map (fun _ => e.symm)).congr
    (Eventually.of_forall fun _ => funext fun _ => e.symm_apply_apply _)⟩

lemma teich_main {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)}
    (hC : Placed Z b C)
    (I : Sector) {c} (s : Slot v.resPrime K) {f g : Strip b}
    (hc : P.isTeich c) (hne : c ≠ 0)
    (hg : ∀ r, 0 < r → g r = max 0 (f r - P.w s c / r)) :
    (F I f).pull (C.act c) = F I g := by
  obtain ⟨z,hz,hn,hw,he⟩ := hC.teich hc hne
  rw [hw s] at hg
  rw [mainProbe, mainProbe, BProbe.pull_finset_sup]
  refine Finset.sup_congr rfl (fun i _ => ?_)
  rw [← base_teich Z hκ b I hz hn hg, BProbe.pull_pull, BProbe.pull_pull]
  refine BProbe.pull_congr _ (he.mono fun j hj x => ?_)
  change proj i (C.rep c j * x) = _
  rw [hj, proj_l_mul]
  rfl

end OAI.NumberTheory.Beal.Jets.Build
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Syntax
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice

/-- A family of signal pairs with depths, for neutral substitution. -/
structure Signals (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)
    (J : Type) where
  cut : Cut
  y : J → X → Fin 2 → 𝓞 K
  typed : ∀ j, A.Typed cut.I (y j)
  t : J → ℝ

namespace Signals

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J : Type} (Y : Signals K A J) (s : Spectral.Input K)

@[simps] def arg (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := Y.y j a i
  typed := (Y.typed j).post (fun v => v i)
  m := 0

@[simps] def flagArg (F : Spectral.Flag) (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := ∑ k, (F.mat i k : 𝓞 K) * Y.y j a k
  typed := (Y.typed j).post (fun v => ∑ k, (F.mat i k : 𝓞 K) * v k)
  m := 0

variable [Fintype J]

/-- The flagged exact taps. -/
def flagTaps (F : Spectral.Flag) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.flagArg F j i)
    (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2))

end Signals
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ReducedPowers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal

/-- Primitive solutions excluded at signature `(i,j,k)` in all orders. -/
def Exclude (i j k : ℕ) : Prop :=
  ∀ ⦃a b c : ℕ⦄, ¬PrimitiveSum (a^i) (b^j) (c^k)

end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Slots
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Successive bands for multiplexing

 A sensor multiplexes successive dilates of a
base band `B`, each shifted by `B.len` in log frequency.
-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor

/-- Ratio below one. -/
def ratio (B : Band) : ℝ := B.lo / B.hi

theorem ratio_pos (B : Band) : 0 < ratio B := div_pos B.pos B.hi_pos

/-- Band in slot number `j`. -/
def bandAt (B : Band) (j : ℕ) : Band :=
  B.scale ((ratio B)^j)⁻¹ (inv_pos.mpr (pow_pos (ratio_pos _) _))

@[simp] theorem bandAt_zero (B : Band) : bandAt B 0 = B := by
  ext <;> simp [bandAt]

@[simp] theorem ratio_scale (B : Band) (d : ℝ) (hd : 0 < d) :
    ratio (B.scale d hd) = ratio B := by
  simp [ratio, mul_div_mul_left _ _ hd.ne']

@[simp] theorem bandAt_scale (B : Band) (d : ℝ) (hd : 0 < d) (j : ℕ) :
    bandAt (B.scale d hd) j = (bandAt B j).scale d hd := by
  ext <;> simp [bandAt, mul_left_comm]

@[simp] theorem ratio_bandAt (B : Band) (j : ℕ) : ratio (bandAt B j) = ratio B :=
  ratio_scale ..

variable {N : ℕ}

/-- Truncated geometric law (terminal slot gets entire tail). -/
def prob (B : Band) (j : Fin (N+1)) : ℝ :=
  ratio B ^ j.val * (if j = Fin.last N then 1 else 1 - ratio B)

@[simp] theorem prob_scale (B : Band) (d : ℝ) (hd : 0 < d) (j : Fin (N+1)) :
    prob (B.scale d hd) j = prob B j := by simp [prob]

end OAI.NumberTheory.Beal.Sensor
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Multiplexing
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_up _root_.OAI.NumberTheory.Beal.Cone.Sector.width_const _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice

open Cone

/--
A protocol for multiplexed sensors.

`J` indexes the sheets, each carrying taps.
`D` indexes sensors. Each sensor has `N` slots for windows on different
bands; `page` says which sheet gets which slot. The alignment
condition on `off` ensures that along each sensor we can shift the
sheets vertically by successive large negative increments.
-/
structure Mux (K : Type) [Field K] {X : Type} (A : Env X) (J D : Type) (N : ℕ) where
  off : J → ℝ
  off_pos : ∀ s, 0 < off s
  tap : J → TapList X
  win : D → Win K A
  base : D → Band
  start : D → ℝ
  start_gt : ∀ i, (N:ℝ) < start i
  page : D → Fin N → J
  page_off : ∀ i j, off (page i j) = start i - j.val
  top : D → Fin N → ℝ

namespace Mux

variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)

/-- Band for the given slot. -/
def band (i : D) (j : Fin N) : Band := Sensor.bandAt (P.base i) j.val

/-- Fee factor for a sensor. -/
def weight (i : D) : ℝ := (P.win i).cut.I.mass / (P.base i).lo

/-- Multiply vertical coordinates by `g`, frequencies by `d`. -/
@[implicit_reducible]
def scale (g d : ℝ) (hd : 0 < d) : Mux K A J D N :=
  { P with tap := fun s => (P.tap s).scale g
           base := fun i => (P.base i).scale d hd
           top := fun i j => g * P.top i j }

variable (g d : ℝ) (hd : 0 < d)

@[simp] theorem off_scale : (P.scale g d hd).off = P.off := rfl
@[simp] theorem tap_scale (s : J) :
    (P.scale g d hd).tap s = (P.tap s).scale g := rfl
@[simp] theorem win_scale : (P.scale g d hd).win = P.win := rfl
@[simp] theorem base_scale (i : D) :
    (P.scale g d hd).base i = (P.base i).scale d hd := rfl
@[simp] theorem start_scale : (P.scale g d hd).start = P.start := rfl
@[simp] theorem page_scale : (P.scale g d hd).page = P.page := rfl
@[simp] theorem top_scale (i : D) (j : Fin N) :
    (P.scale g d hd).top i j = g * P.top i j := rfl

@[simp] theorem band_scale (i : D) (j : Fin N) :
    (P.scale g d hd).band i j = (P.band i j).scale d hd := by simp [band]

@[simp] theorem weight_scale (i : D) :
    (P.scale g d hd).weight i = P.weight i / d := by simp [weight, div_mul_eq_div_div_swap]

end Mux

end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Parts
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Env.atom_rel _root_.OAI.NumberTheory.Beal.Cone.Env.local_atom _root_.OAI.NumberTheory.Beal.Cone.Env.pi_rel _root_.OAI.NumberTheory.Beal.Cone.Env.prod_rel _root_.OAI.NumberTheory.Beal.Cone.Env.rel_refl _root_.OAI.NumberTheory.Beal.Cone.Env.typed_atom _root_.OAI.NumberTheory.Beal.Cone.Rows.env_atom _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_up _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.Sector.width_const _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Partition associated to a cut

For reading on the subsector `J` of `I`, use the partition containing
`J` and the (up to two) complementary pieces.

-/

section
noncomputable section

set_option autoImplicit false

open scoped Classical

namespace OAI.NumberTheory.Beal.Cut

open Cone

def cell (a b : ℝ) : Finset Sector :=
  if h : a < b then {⟨a,b,h⟩} else ∅

def parts (c : Cut) : Finset Sector :=
  insert c.J (cell c.I.lo c.J.lo ∪ cell c.J.hi c.I.hi)

theorem mem_cell {S : Sector} {a b : ℝ} :
    S ∈ cell a b ↔ S.lo = a ∧ S.hi = b := by
  unfold cell
  split
  · simp [Sector.ext_iff]
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨rfl, rfl⟩
    exact ‹¬_› S.lt

variable (c : Cut)

theorem mem_parts_iff {S : Sector} : S ∈ c.parts ↔
    S = c.J ∨ S.lo = c.I.lo ∧ S.hi = c.J.lo ∨ S.lo = c.J.hi ∧ S.hi = c.I.hi := by
  simp only [parts, Finset.mem_insert, Finset.mem_union, mem_cell]

theorem mem_parts : c.J ∈ c.parts := (c.mem_parts_iff).mpr (.inl rfl)

theorem partition_parts : c.I.Partition c.parts := by
  obtain ⟨hl, hr⟩ := Sector.le_iff.mp c.le
  have hm := c.J.lt
  constructor
  · intro J hJ
    rw [c.mem_parts_iff] at hJ
    rw [Sector.le_iff]
    rcases hJ with rfl|⟨h,h'⟩|⟨h,h'⟩
    · exact ⟨hl,hr⟩
    · rw [h,h']; exact ⟨le_rfl,hm.le.trans hr⟩
    · rw [h,h']; exact ⟨hl.trans hm.le,le_rfl⟩
  · intro J hJ K hK hne
    rw [c.mem_parts_iff] at hJ hK
    unfold Sector.Apart
    rcases hJ with rfl|⟨h,h'⟩|⟨h,h'⟩ <;> rcases hK with rfl|⟨g,g'⟩|⟨g,g'⟩
    · exact (hne rfl).elim
    · exact .inr g'.le
    · exact .inl g.ge
    · exact .inl h'.le
    · exact (hne (Sector.ext (h.trans g.symm) (h'.trans g'.symm))).elim
    · exact .inl (h'.le.trans (hm.le.trans g.ge))
    · exact .inr h.ge
    · exact .inr (g'.le.trans (hm.le.trans h.ge))
    · exact (hne (Sector.ext (h.trans g.symm) (h'.trans g'.symm))).elim
  · rintro r ⟨hrl, hrr⟩
    rcases lt_or_ge r c.J.lo with h|h
    · exact ⟨⟨_, _, hrl.trans_lt h⟩,
        c.mem_parts_iff.mpr (.inr (.inl ⟨rfl,rfl⟩)), hrl, h.le⟩
    rcases lt_or_ge c.J.hi r with g|g
    · exact ⟨⟨_, _, g.trans_le hrr⟩,
        c.mem_parts_iff.mpr (.inr (.inr ⟨rfl,rfl⟩)), g.le, hrr⟩
    · exact ⟨_, c.mem_parts, h, g⟩

end OAI.NumberTheory.Beal.Cut
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_TapRead
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Interpretation of bare taps. -/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.TapList

open ProbeCalculus Cone

variable {ι : Type} {u : Ultrafilter ι} (L : Series u) {X : Type} [Finite X] [Nonempty X]
  (A : Env X)

/-- Joint reading of all taps. -/
def read (t : TapList X) : Read L (fun _ => A) :=
  (t.map (fun b => Read.tap (up b.h) (fun _ => b.f))).sup

@[simp] theorem read_zero : (0 : TapList X).read L A = ⊥ := by simp [read]

@[simp] theorem read_ask {Y : Type} (f : X → Y) (h : ℝ) :
    (ask f h).read L A = Read.tap (up h) (fun _ => f) := by simp [read, ask]

@[simp] theorem read_add (s t : TapList X) :
    (s + t).read L A = s.read L A ⊔ t.read L A := by simp [read]

end OAI.NumberTheory.Beal.WindowPrice.TapList
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Read
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Protocol price. -/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone ProbeCalculus OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} {N : ℕ} (P : Mux K A J D N)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (δ : D → ℝ)

/-- One requested window within the protocol. The shift `δ` is added to
the slope (determined by denominator, place and temperature). -/
def slot (i : D) (j : Fin N) : Read L.series (fun _ => A) :=
  (P.win i).read L (P.band i j) (P.top i j) (δ i + (P.win i).slope v κ)

variable [Fintype D]

/-- What is read on one sheet. -/
def read (s : J) : Read L.series (fun _ => A) :=
  (P.tap s).read L.series A ⊔
    Finset.univ.sup (fun i => Finset.univ.sup (fun j =>
      if P.page i j = s then P.slot L δ i j else ⊥))

/-- Total price of the protocol. -/
def cost [Fintype J] : ℝ :=
  ∑ s, Asymptotic.st (P.read L δ s).cost

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_MarkerError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real MeasureTheory Profile
open scoped Classical

namespace Echo

/-- Common marker depth required for resonance. -/
def depth (D : Band) (p : Nat.Primes) : ℝ :=
  2 / D.lo * (log p.val / p.val)

/-- Profile saved for a matched old marker on band E, from a
current marker on band κ D. -/
def profile (D : Band) (κ : ℝ) (E : Band) (p : Nat.Primes) (r : ℝ) : ℝ :=
  if 2*r ∈ E ∧ 2*r/(κ*p.val) ∈ D then κ * log p.val / r else 0

/-- Amount saved. -/
def amount (D : Band) (κ : ℝ) (E : Band) (p : Nat.Primes) : ℝ :=
  ∫ r, profile D κ E p r ∂logHaar

end Echo
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_PrimeErrors
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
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

namespace Calibration.State

open Spectral
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

/-- Echo savings target at a prime, system normalization.
Each old slot saves its resonance amount on exactly one chosen packet
letter, on each of its two leaves. -/
def rebate (p : Nat.Primes) : ℝ :=
  2 * 𝔼 x : A, ∑ z : S.old x, Echo.amount s.band S.κ z.1.band p

end Calibration.State
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Test
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.State

open WindowPrice Spectral NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
  [Fintype A] (S : State s q A)

/-- Neutral signals with common increment t. -/
def signals (t : ℝ) : NeutralSubstitution.Signals K S.P.env (A × Fin q) where
  cut := S.P.angle.cut
  y j x i := S.X j x (.inr i)
  typed _ := S.P.typed _
  t j := S.d j.1 + t

def lockTest (U : ℝ) : Test K S.P.env :=
  (∑ j : A × Fin q, ∑ i, S.ask (fun x => cipherVal s (S.X j x) i) (S.d j.1 + U)) +
  (∑ j : A × Fin q, ∑ i, S.ask (fun x => S.Z j x i) (S.d j.1))

/-- Test with markers, cipher and Z. -/
def neutralTest (U : ℝ) : Test K S.P.env :=
  S.marks + S.lockTest U

/-- With exact flag taps on X. -/
def flagTest (U t : ℝ) (v : FinPlace K) : Test K S.P.env :=
  S.neutralTest U + (S.signals t).flagTaps (s.flag v)

/-- Archive: only old markers and basal taps. -/
def archive : Test K S.P.env :=
  S.oldMarks + S.taps .idle

/-- Archive with reserve. -/
def archivePlus (m : ℕ) (H : ℝ) : Test K S.P.env :=
  S.archive + S.reserve .idle m H

section Splice

open Cone

/-- Take X-side from the first assignment and Z-side from the second. -/
def splice (x y : S.P.Assign) : S.P.Assign
  | (a, .inl i) => x (a,.inl i)
  | (a, .inr i) => y (a,.inr i)

omit [Fintype A] in
@[simp] theorem splice_splice (x y : S.P.Assign) :
    S.splice (S.splice x y) (S.splice y x) = x := by
  funext ⟨a, i⟩
  cases i <;> rfl

/-- Swap Z-sides between paired assignments. -/
def swapZ : Equiv.Perm (S.P.Assign × S.P.Assign) where
  toFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  invFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  left_inv p := by simp
  right_inv p := by simp

@[simp] theorem X_splice (j : A × Fin q) (x y : S.P.Assign) :
    S.X j (S.splice x y) = S.X j x := rfl

@[simp] theorem Z_splice (j : A × Fin q) (x y : S.P.Assign) :
    S.Z j (S.splice x y) = S.Z j y := rfl

end Splice

end OAI.NumberTheory.Beal.Calibration.State
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowProtocol_Fee
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

def fee [Finite X] [Fintype D] : ℝ :=
  ∑ i, P.weight i * (psi (ratio (P.base i)) + (P.win i).rms)

/-- Shift paid for by the size term. -/
def discount (κ : ℝ) (i : D) := -κ * (P.win i).tau

def Covered (V : Finset (FinPlace K)) : Prop :=
  ∀ i v, v ∉ V → v.abv (P.win i).d = 1

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowProtocol_Page
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
namespace OAI.NumberTheory.Beal.Gauss.Zoom
open Cone WindowPrice OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : System e} (Z : Zoom S)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)

structure Page : Prop where
  bounded (v : FinPlace K) (κ : ℝ) (δ : D → ℝ) :
    ∃ M : ℝ, ∀ L : ScaledModel v κ, |P.cost L δ| ≤ M
  equal (v v' : FinPlace K) (δ : D → ℝ) :
    P.cost (Z.coldLab v) δ = P.cost (Z.coldLab v') δ
  dom (v₀ : FinPlace K) (hd : ∀ i, (P.win i).d = 1)
      {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) (δ : D → ℝ) :
    P.cost (Z.thermalLab hk z) δ ≤ P.cost (Z.coldLab v₀) δ
  pf (v₀ : FinPlace K) {V : Finset (FinPlace K)} (hc : P.Covered V) {κ : ℝ} (hk : 0 < κ) :
    ∑ v ∈ V, v.place.weight *
        (P.cost (Z.coldLab v₀) 0 - Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0)) ≤
      P.cost (Z.coldLab v₀) (P.discount κ) - P.cost (Z.coldLab v₀) 0 + κ * P.fee
  hom (v : FinPlace K) (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    (P.scale g 1 one_pos).cost (Z.coldLab v) (g • δ) = g * P.cost (Z.coldLab v) δ
  cold_scale (v : FinPlace K) (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    P.cost ((Z.coldLab v).scale g hg) δ =
      g⁻¹ * (P.scale g g⁻¹ (inv_pos.mpr hg)).cost (Z.coldLab v) δ
  thermal_scale {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) (δ : D → ℝ)
      {g : ℝ} (hg : 0 < g) :
    P.cost ((Z.thermalLab hk z).scale g hg) δ =
      g⁻¹ * (P.scale g g⁻¹ (inv_pos.mpr hg)).cost (Z.thermalLab hk z) δ

def WindowProtocol : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N),
      Page Z P

end OAI.NumberTheory.Beal.Gauss.Zoom
end
end


