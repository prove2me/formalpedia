-- Prove2me | Definitions.hex_f1.hex_24.Def_OAIQ842AE001
-- name    : OAIQ842AE001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:16:28.532231+00:00
-- url     : https://prove2.me/theorems/f1241e50-dc06-5da8-a10b-02078fd7b1a6
-- title:
--   Definitions bundle OAIQ842AE001 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1756 declarations of OpenAI's Lean: 943 definitions, 120 inductive types or structures, 32 instances and 661 theorems. The definitions and types are `OAI.NumberTheory.ABC.Cost.StackBound.carrier`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_0`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_1`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_143`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_23`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_24`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_27`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_30`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_31`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_34`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_40`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_52`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_62`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_71`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_85`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_90`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_16`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_165`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_226`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_28`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_336`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_34`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_37`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_38`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_40`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_43`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_59`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_12`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_251`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_318`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_319`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_35`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_36`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_408`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_43`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_56`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_58`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_66`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.cost`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Between` and 1023 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Cost_StackBoundProof`, `ABC_Effective_Assembly`, `ExtendedRiemannHypothesis_Price_Descent`, `ExtendedRiemannHypothesis_Price_Envelope_Relay`, `ExtendedRiemannHypothesis_Price_Height_Arithmetic`, `ExtendedRiemannHypothesis_Price_Joint_Coupling`, `ExtendedRiemannHypothesis_Price_Joint_Cut`, `ExtendedRiemannHypothesis_Price_Joint_Exterior`, `ExtendedRiemannHypothesis_Price_Limit`, `ExtendedRiemannHypothesis_Price_Movement`, `Transcendence_AGL_Tile`, `Transcendence_Arith_Geometry_Transfer`, `Transcendence_Arith_Place_Approx`, `Transcendence_Arith_Place_Infinity`, `Transcendence_Arith_Scl_Pack`, `Transcendence_Arith_Scl_Rules`, `Transcendence_Arith_Scl_Simplex`, `Transcendence_Basic`, `Transcendence_Drive_AGL`, `Transcendence_MatrixApprox_Coords`, `Transcendence_MatrixApprox_Defs`, `Transcendence_MatrixApprox_PiKronecker`, `Transcendence_PeriodRelations_Score_Basic`, `Transcendence_Schanuel_CAT_Basic`, `Transcendence_Schanuel_Cube_Displacement`, `Transcendence_Schanuel_Cube_Geodesic`, `Transcendence_Schanuel_Cube_Grid`, `Transcendence_Schanuel_Cube_Scaffold`, `Transcendence_Schanuel_TensorHeight_FiniteGeneration`, `Transcendence_Schanuel_TensorHeight_Local`, `Transcendence_Schanuel_TensorPrice_Basic`, `Transcendence_Schanuel_TensorPrice_Duality`, `Transcendence_Schanuel_TensorPrice_Menu`, `Transcendence_Schanuel_TensorPrice_Square`, `Transcendence_Schanuel_ThermalPrice_CompactSelection`, `Transcendence_Schanuel_ThermalPrice_Defs`, `Transcendence_Schanuel_ThermalPrice_Height`, `Transcendence_Shared_Batcher`, `Transcendence_Shared_Compound`, `Transcendence_Shared_PowerSpan`, `Transcendence_Shared_SpectralBooks_Energy`, `Transcendence_Shared_SpectralBooks_Extraction`, `Transcendence_Shared_SpectralBooks_Fermion`, `Transcendence_Shared_SpectralBooks_Kernel`, `Transcendence_Shared_SpectralBooks_Rigidity`, `Transcendence_Shared_SpectralBooks_Sector`, `Transcendence_Shared_SpectralBooks_Wick`, `Transcendence_Shared_ZariskiCurve`, `Transcendence_Tensor_Diagonal_BoundCore`, `Transcendence_Tensor_Diagonal_Clip`, `Transcendence_Tensor_Diagonal_DSL`, `Transcendence_Tensor_Diagonal_DSLArithmetic`, `Transcendence_Tensor_Diagonal_DSLGrid`, `Transcendence_Tensor_Diagonal_DSLLift`, `Transcendence_Tensor_Diagonal_DSLLogic`, `Transcendence_Tensor_Diagonal_DSLRealize`, `Transcendence_Tensor_Diagonal_Disk`, `Transcendence_Tensor_Diagonal_DiskBasic`, `Transcendence_Tensor_Diagonal_DiskCable`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_DiskSpec`, `Transcendence_Tensor_Diagonal_DiskWindow`, `Transcendence_Tensor_Diagonal_GrammarExpand`, `Transcendence_Tensor_Diagonal_GrammarKnit`, `Transcendence_Tensor_Diagonal_GrammarProject`, `Transcendence_Tensor_Diagonal_GrammarReset`, `Transcendence_Tensor_Diagonal_GrammarSocket`, `Transcendence_Tensor_Diagonal_GrammarStep`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_Host`, `Transcendence_Tensor_Diagonal_HostCargo`, `Transcendence_Tensor_Diagonal_HostCodec`, `Transcendence_Tensor_Diagonal_HostNetwork`, `Transcendence_Tensor_Diagonal_HostPacket`, `Transcendence_Tensor_Diagonal_HostSimulate`, `Transcendence_Tensor_Diagonal_HostVerify`, `Transcendence_Tensor_Diagonal_Jobs`, `Transcendence_Tensor_Diagonal_Map`, `Transcendence_Tensor_Diagonal_MesoSpec`, `Transcendence_Tensor_Diagonal_Near`, `Transcendence_Tensor_Diagonal_PatchCrossing`, `Transcendence_Tensor_Diagonal_PatchCut`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchInitial`, `Transcendence_Tensor_Diagonal_PatchLocal`, `Transcendence_Tensor_Diagonal_PatchNetwork`, `Transcendence_Tensor_Diagonal_PatchPolygon`, `Transcendence_Tensor_Diagonal_PatchSpec`, `Transcendence_Tensor_Diagonal_PatchStraighten`, `Transcendence_Tensor_Diagonal_PatchUncross`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_PhaseABus`, `Transcendence_Tensor_Diagonal_PhaseALoom`, `Transcendence_Tensor_Diagonal_PhaseASpeed`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_Scale`, `Transcendence_Tensor_Diagonal_SeparatorBlock`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorGraded`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SeparatorSpec`, `Transcendence_Tensor_Diagonal_SeparatorTree`, `Transcendence_Tensor_Diagonal_SocketCharge`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Diagonal_SoupCalculus`, `Transcendence_Tensor_Diagonal_SoupFast`, `Transcendence_Tensor_Dual_Separation`, `Transcendence_Tensor_Dual_Symmetric`, `Transcendence_Tensor_Flat_Geometry`, `Transcendence_Tensor_Flat_Mask`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Flat_Upgrade`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Price_Width`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_Grid`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Table`, `Transcendence_Tensor_Robust_TablePush`, `Transcendence_Tensor_Tropical_Crossing`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Separation`, `Transcendence_Tensor_Tropical_Simulation`, `Transcendence_Tensor_WireGeometry_Comparison`, `Transcendence_Tensor_WireGeometry_Crossing`, `Transcendence_Tensor_WireGeometry_Defs`, `Transcendence_Tensor_WireGeometry_Kirsz`, `Transcendence_Tensor_WireGeometry_Realize`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ842AE003`, `OAIQ842AE004`, `OAIQ842AE005`, `OAIQ842AE006` and `OAIQ842AE007`; the statements `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_inv`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_mul`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.mul_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_BoundCore_le_of_zeros`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.le_of_zeros_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_apply`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.apply_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_comp`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.comp_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq_const`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.eq_const_q842`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.eq_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_optionMap`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.optionMap_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_order_le`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.order_le_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_order_lt`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.order_lt_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_some`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.some_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_add`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.add_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_comp`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.comp_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_dense`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.dense_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_mono`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.mono_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_neg`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.neg_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_optionElim`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.optionElim_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sum`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sumElim`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.sumElim_q842`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.sum_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_test_zero`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.test_zero_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_comp`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.comp_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_ite`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.ite_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_neg`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.neg_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_optionElim`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.optionElim_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_prod_sign`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.prod_sign_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_Cargo_test`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_posting`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.posting_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_mem_contents`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.mem_contents_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_prod_contents`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.prod_contents_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_total_contents`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.total_contents_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_SparseGenus_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Test_imp` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.imp_q842`; the proofs of `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_inv`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_mul`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.mul_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_BoundCore_le_of_zeros`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.le_of_zeros_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_apply`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.apply_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_comp`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.comp_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq_const`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.eq_const_q842`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.eq_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_optionMap`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.optionMap_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_order_le`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.order_le_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_order_lt`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.order_lt_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_some`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.some_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_add`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.add_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_comp`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.comp_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_dense`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.dense_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_mono`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.mono_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_neg`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.neg_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_optionElim`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.optionElim_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sum`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sumElim`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.sumElim_q842`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.sum_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_test_zero`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.test_zero_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_comp`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.comp_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_ite`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.ite_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_neg`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.neg_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_optionElim`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.optionElim_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_prod_sign`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.prod_sign_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_mem_contents`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.mem_contents_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_prod_contents`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.prod_contents_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_total_contents`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.total_contents_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Test_imp` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.imp_q842`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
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
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval

section
-- module Solutions.OAIQ842AE.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Layout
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

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Joint_Coupling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coupling motions

An abstract bootstrapping lemma used to prove simultaneous convexity of price.
For a family of cost landscapes (functions of the placements of the moving legs),
we postulate the *splitting property* (`Splits`). In one leg, with endpoints
`a` and `b`, we can pass to a new landscape `g`; it is bounded above in two ways:
by the old landscape, and by “pulling” the leg to an endpoint and paying a
fraction of a shift `c` (if endpoint `b`) or `-c` (if endpoint `a`). Either
endpoint alone suffices; the shift can be prescribed, the endpoint need not be.
Importantly, `g` is as favorable as the old landscape (up to arbitrarily small
loss) at a prescribed target point.

Coupling follows the paper at `r:jointplacement` in its general-`t` form (not only
midpoints); cf. also the two-leg proof in `Crossing`. Balance the two branches
at the target to get separate convexity. To add a moving leg to the induction,
first combine separately to get a four-corner bound. Iterate: splitting (at the
same target) halves each off-diagonal coefficient of any such universal bound,
redistributing to the diagonal. Thus the bound with synchronized endpoints follows.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open Function Filter Topology
open scoped Classical

variable {S M : Type} {d : S → S → ℝ} {a b x : S} {t : ℝ}

section

/-- Between-ness at fraction `t`. -/
def Between (d : S → S → ℝ) (a b x : S) (t : ℝ) :=
  d a x = t * d a b ∧ d x b = (1 - t) * d a b

/-- Upper bounds on the branch pulling leg `i` to `b` with shift `c`. -/
def Pull (d : S → S → ℝ) (i : M) (a b : S) (c : ℝ) (f g : (M → S) → ℝ) :=
  ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c

/-- Can split any leg, prescribing the shift and (up to ε) preserving the
price at the target placement. -/
def Splits (d : S → S → ℝ) (F : ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄, F f → ∀ (i : M) (a b : S) (z : M → S) (c : ℝ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ g, F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)

end

lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x (1 - t) := by
  rw [Between, dsymm b x, dsymm x a, dsymm b a, sub_sub_cancel]
  exact ⟨h.2, h.1⟩

variable {F : ((M → S) → ℝ) → Prop} {f g : (M → S) → ℝ} {i : M} {z : M → S}
variable (splitter : Splits d F) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)

include splitter dsymm in
lemma single (hf : F f) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : Between d a b (z i) t) :
    f z ≤ (1 - t) * f (update z i a) + t * f (update z i b) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, _, h, hp|hp⟩ :=
    splitter hf i a b z (f (update z i a) - f (update z i b)) hε
  · linarith only [h, (hp z t ht hz).2]
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    linarith only [h, (hp z _ ht' (hz.swap dsymm)).2]

include dself in
lemma Pull.start {c : ℝ} (h : Pull d i a b c f g) (hz : z i = a) :
    g z ≤ f z ∧ g z ≤ f (update z i b) + c := by
  simpa only [sub_zero, one_mul] using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])

include dself in
lemma Pull.stop {c : ℝ} (h : Pull d i a b c f g) (hz : z i = b) :
    g z ≤ f z :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])).1

include splitter dself in
lemma couple (hf : F f) (i : M) (p q z : M → S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, F g ∧ f z ≤ g z + ε ∧
      g p ≤ f p ∧ g q ≤ f q ∧
      g (update q i (p i)) + g (update p i (q i)) ≤
        (f p + f q + f (update q i (p i)) + f (update p i (q i))) / 2 := by
  have e₁ := update_self i (p i) q
  have e₂ := update_self i (q i) p
  obtain ⟨g,hg,h,hp|hp⟩ := splitter hf i (p i) (q i) z
    ((f p - f (update p i (q i)) + f (update q i (p i)) - f q) / 2) hε
  · refine ⟨_, hg, h, (hp.start dself rfl).1, hp.stop dself rfl, ?_⟩
    have h₁ := (hp.start dself e₁).2
    rw [update_idem, update_eq_self] at h₁
    linarith only [h₁, hp.stop dself e₂]
  · refine ⟨_, hg, h, hp.stop dself rfl, (hp.start dself rfl).1, ?_⟩
    have h₂ := (hp.start dself e₂).2
    rw [update_idem, update_eq_self] at h₂
    linarith only [h₂, hp.stop dself e₁]

include splitter dself dsymm

/-- Joint convexity along simultaneous motion of any finite set of legs. -/
theorem Splits.joint (s : Finset M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p q z : M → S}
    (hz : ∀ i, Between d (p i) (q i) (z i) t)
    (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (hf : F f) :
    f z ≤ (1 - t) * f p + t * f q := by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp : p = z := funext fun i => (hstatic i (by simp)).1
    have hq : q = z := funext fun i => (hstatic i (by simp)).2
    rw [hp, hq]
    exact le_of_eq (by ring)
  | @insert i s _ ih =>
    let u := fun n : ℕ => (1 - t) * t * (1 / 2 : ℝ) ^ n
    let avg := fun (r : ℝ) (f : (M → S) → ℝ) =>
      (1 - t - r) * f p + (t - r) * f q + r * (f (update q i (p i)) + f (update p i (q i)))
    suffices h : ∀ n, f z ≤ avg (u n) f by
      have hu : Tendsto u atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul ((1 - t) * t)
      have hc : Continuous (fun r => avg r f) := by unfold avg; fun_prop
      simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
    have ht' := sub_nonneg.mpr ht.2
    intro n
    induction n generalizing f with
    | zero =>
      have rest (a : S) :
          f (update z i a) ≤ (1 - t) * f (update p i a) + t * f (update q i a) := by
        refine ih ?_ ?_ hf
        · intro j
          by_cases h : j = i
          · simp [Between, h, dself]
          · simpa only [update_of_ne h] using hz j
        · intro j hj
          by_cases h : j = i
          · simp [h]
          · simpa only [update_of_ne h] using hstatic j (by simp [h, hj])
      have rp := rest (p i)
      have rq := rest (q i)
      rw [update_eq_self] at rp rq
      unfold avg u
      linarith only [single splitter dsymm hf ht (hz i),
        mul_le_mul_of_nonneg_left rp ht', mul_le_mul_of_nonneg_left rq ht.1]
    | succ n hn =>
      have h0 : 0 ≤ u n := mul_nonneg (mul_nonneg ht' ht.1) (by positivity)
      have hu : u n ≤ (1 - t) * t := mul_le_of_le_one_right (mul_nonneg ht' ht.1)
        (pow_le_one₀ (by norm_num) (by norm_num))
      have hl : 0 ≤ 1 - t - u n :=
        sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right ht' ht.2))
      have hr : 0 ≤ t - u n := by linarith only [hu, sq_nonneg t]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨g, hg, h, hp, hq, hc⟩ := couple splitter dself hf i p q z hε
      rw [show u (n+1) = u n * (1 / 2) by simp only [u, pow_succ, mul_assoc]]
      have hi := hn hg
      unfold avg at hi ⊢
      linarith only [h, hi, mul_le_mul_of_nonneg_left hp hl, mul_le_mul_of_nonneg_left hq hr,
        mul_le_mul_of_nonneg_left hc h0]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Joint_Exterior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exterior apparatus

Matrices of creation and contraction, with their signed commutation
identity. We also choose an exterior degree by optimizing log dimension
minus a linear functional.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

section Signs
variable (K : Type*) [CommRing K] {Q : ℕ}

/-- Sign for inserting or removing an index in the ordered exterior monomial. -/
def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card

@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]

@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]

@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]

theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]

/-- The two orders of creation at one index and contraction at another
give opposite coefficients, including in characteristic two. -/
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, if_true, ite_false, if_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, if_true, ite_false, if_false] at he ⊢
    rw [he]
    ring
end Signs

open scoped BigOperators

/-- Ordered exterior basis of degree `b` on `Q` generators. -/
abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}

theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]

variable (K : Type*) [CommRing K] {Q b : ℕ}

/-- Matrix of left exterior multiplication by the `i`th coordinate vector. -/
def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0

/-- Matrix of contraction with the `j`th dual coordinate vector. -/
def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0

theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp

theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]

/-- The creation/contraction anticommutator on degree `b + 1`. Its two
summands factor through degrees `b + 2` and `b` respectively. -/
theorem anticommutator (i j : Fin Q) :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply, contract_create_entry, create_contract_entry]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]


lemma nonempty_Level (h : b ≤ Q) : Nonempty (Level Q b) :=
  Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos h)

open Real in
/-- Choose exterior degree `b + 1` so the two adjacent log dimensions have the
given supporting slope. This is the exact one-sided form of the asymptotic
`r:exteriorlevel` (both upper bounds needed, neither lower bound needed).
Compare `relocation_level_bounds` in
`OAI/LinearAlgebra/SpectralBooks/Levels.lean`, also with exact upper bounds;
since here we only need these one-sided bounds with an interior shift, we
give a shorter proof via finite maximization rather than explicit floors. -/
lemma exists_level (Q : ℕ) (hq : 0 < Q) {d c : ℝ}
    (h : |c| < d * log Q) :
    ∃ b, b + 2 ≤ Q ∧
      d * (log (Nat.card (Level Q (b + 2))) - log (Nat.card (Level Q (b + 1)))) ≤ c ∧
      d * (log (Nat.card (Level Q b)) - log (Nat.card (Level Q (b + 1)))) ≤ -c := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.range (Q + 1))
    (fun k => d * log (Q.choose k) - c * k) (by simp)
  rw [Finset.mem_range] at hk
  have h₁ : k ≠ 0 := by
    rintro rfl
    have := hm 1 (by simp [hq])
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_one, log_one, mul_zero, sub_zero] at this
    exact ((abs_lt.mp h).2).not_ge (sub_nonpos.mp this)
  have h₂ : k ≠ Q := by
    intro hkQ
    subst k
    have := hm (Q - 1) (by rw [Finset.mem_range]; omega)
    rw [Nat.choose_symm (by omega : 1 ≤ Q), Nat.choose_one_right, Nat.choose_self,
      Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, log_one] at this
    linarith only [this, (abs_lt.mp h).1]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  have u := hm (b+2) (by rw [Finset.mem_range]; omega)
  have l := hm b (by rw [Finset.mem_range]; omega)
  push_cast at u l
  refine ⟨b, by omega, ?_, ?_⟩
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [u]
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [l]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Joint_Cut
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two-crossing decomposition, with bounds on both slopes

The tensor identity in the paper at `r:jointplacement`, packaged in the form needed
for both separate convexity and coupling. The two terms of the decomposition
have a cut bound (`HasCut`), one with slope `c`, the other (flipped) with slope
`-c`. See also `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing` for similar
arguments with charged cuts.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Tensor Real

variable {A Y R K : Type} [Field K] [Fintype A]

section

/-- Relative to input tensor `T`, the output `U` has the following diagram.
Its legs `i` and `s` attach to one vertex, and leg `t` to another. Also at
this second vertex: the `j` leg of tensor `T`. The wire connecting the two
vertices has alphabet `B`; the vertices apply integral maps.

Additionally we have the size bound `d * log (#B / #R) ≤ c` (the shift). -/
def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K)
    (U : (A × Y) × (R × R) → K) (d c : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)

/-- Swap the legs of the additional wire. -/
def flipWire {X : Type} (U : X × (R × R) → K) : X × (R × R) → K :=
  fun z => U (z.1,z.2.swap)

end

variable (v : AbsoluteValue K ℝ)

lemma v_create {Q b : ℕ} (i : Fin Q) (u : Level Q (b+1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]

lemma v_contract {Q b : ℕ} (j : Fin Q) (u : Level Q b) (s : Level Q (b+1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Flat_Geometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width geometry for the polygon argument

We use cap steps (adapt the Euclidean tensor references, in particular
Spectral Books). At such a step we add one point `c` to a finite set,
optionally throw away some points, and achieve a width increment
exactly that for a single triangle over a pair `a,b`.

Here: to add a new point of maximal norm we can always do this,
in a controlled number of steps. Argue by a supporting line through
the new point; move along that line from first contact with the
existing hull to the new point, tracking which off-line neighbor works.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical

namespace Cap

/-! ### Cap construction -/

namespace Frame

lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m)
    (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind

end Frame

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Movement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor

variable {S I K X Y : Type}
  [Field K]
  [Finite X]
  [Finite Y]
  {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ}

lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_StackBoundProof
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack bounds

We use ERH's `val_le_of_pull_contract` for the network operations:
to bound tensor U in terms of tensor T, allow some summed-over variables z
also placed around the plane. Then produce U(y) = ∑ z, T(f(y, z)) * g(y, z)
with "local" map f (the tuple entries at each site read variables only there)
and g depending only on variables at one site. The price here uses the trivial
absolute value, so we are free to use any field-valued g.

The contraction proofs below follow a pattern: bound by wires via
`val_le_of_pull_contract`; show f local and g pure; then check the
identity by evaluating the sum, often constrained by wire indicators to
a single contributing index.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.StackBound

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K α D V δ R C E : Type}
  [Field K]

/-- W_i in the manuscript. -/
def carrier (mask : D → α) (out : E → δ) (e : Matrix E D K)
    (x : α × D × E × δ) : K :=
  if x.1 = mask x.2.1 ∧ x.2.2.2 = out x.2.2.1 then e x.2.2.1 x.2.1 else 0

end OAI.NumberTheory.ABC.Cost.StackBound
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_MatrixApprox_Defs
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

/-- A change of coordinates carrying columns indexed by `n` to columns indexed by `m`. -/
structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1

namespace Coord

attribute [simp] mat_inv inv_mat

end Coord

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_MatrixApprox_PiKronecker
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

end

section
variable [CommSemiring R]

variable [DecidableEq ι]

theorem piKVec_dotProduct [∀ i, Fintype (μ i)] (v w : ∀ i, μ i → R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, piKVec_apply]

end

/-! ## Tensor coordinates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Scl_Simplex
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

namespace Table

@[inline] def ok (v : Int) (strict : Bool) : Bool :=
  if strict then v > 0 else v ≥ 0

end Table
end Simplex
end OAI.NumberTheory.Transcendence.Arith.Scl
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Scl_Pack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
section
namespace RealTerm

-- Fixed operators, for convenient expression construction
abbrev zero : ℝ := 0
abbrev le (a b : ℝ) := a ≤ b
abbrev lt (a b : ℝ) := a < b

end RealTerm
end
end

namespace Pack
open RealTerm

variable {b c : Nat}

@[expose] def pos (c d : Nat) := Nat.add (Nat.add c c) d
@[expose] def neg (c d : Nat) := Nat.sub (Nat.add c c) d

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Scl_Rules
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

section
def sgn (neg : Bool) (x : ℝ) : ℝ := bif neg then -x else x
def swell (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then x else (↑(2 ^ n : Nat):ℝ) * x
end

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

def Scale (z x : ℝ) (s : Bool) (n d : Nat) : Prop := z = sgn s ((n : ℝ) / d * x)

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Assembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Assembly

open ABC
open Real

/-! ## Multiplicity parameters -/

@[reducible] noncomputable def ec87256_851_1_12 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec87256_851_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec87256_851_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec87256_851_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec87256_851_1_56 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec87256_851_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec87256_851_1_66 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec87256_851_1_251 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec87256_851_1_318 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec87256_851_1_319 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec87256_851_1_408 :
    Real :=
  ec87256_851_1_251 ec87256_851_1_318 ec87256_851_1_43

/-! ## Channels -/

variable {K : Type}
  [Field K]
  [NumberField K]

@[reducible] noncomputable def ec87256_2519_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 214748364799672274))

@[reducible] noncomputable def ec87256_2519_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec87256_2519_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec87256_2519_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec87256_2519_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec87256_2519_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec87256_2519_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec87256_2519_1_34 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec87256_2519_1_40 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec87256_2519_1_52 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (⟨by decide⟩ : Nat.AtLeastTwo 3))

@[reducible] noncomputable def ec87256_2519_1_62 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec87256_2519_1_71 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec87256_2519_1_85 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec87256_2519_1_90 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec87256_2519_1_143 :
    Real :=
  ec87256_2519_1_71 ec87256_2519_1_85 ec87256_2519_1_23

@[reducible] noncomputable def ec87256_2610_1_16 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec87256_2610_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec87256_2610_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec87256_2610_1_37 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec87256_2610_1_38 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec87256_2610_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec87256_2610_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec87256_2610_1_59 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec87256_2610_1_165 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec87256_2610_1_226 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec87256_2610_1_336 :
    Real :=
  ec87256_2610_1_165 ec87256_2610_1_226 ec87256_2610_1_40

/-! ## Price data -/

end OAI.NumberTheory.ABC.Effective.Assembly
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Limit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]

/-- The ring laws hold eventually for each pair of elements. -/
structure Model (l : Filter I) (φ : ∀ i, A → F i) : Prop where
  zero : ∀ᶠ i in l, φ i 0 = 0
  one : ∀ᶠ i in l, φ i 1 = 1
  add (x y : A) : ∀ᶠ i in l, φ i (x + y) = φ i x + φ i y
  mul (x y : A) : ∀ᶠ i in l, φ i (x * y) = φ i x * φ i y

variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}

namespace Model

variable (m : Model l φ)
include m

lemma sum {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∑ j ∈ s, f j) = ∑ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih =>
    filter_upwards [ih, m.add (f a) (∑ j ∈ s, f j)] with i hi h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h, hi]

lemma prod {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∏ j ∈ s, f j) = ∏ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.one
  | insert a s ha ih =>
    filter_upwards [ih, m.mul (f a) (∏ j ∈ s, f j)] with i hi h
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h, hi]

lemma comp_zero : ∀ᶠ i in l, φ i ∘ (0 : X → A) = 0 :=
  m.zero.mono fun _ h => funext fun _ => h

lemma transfer [Fintype X] [Finite Y] {T : X → A} {U : Y → A} {f : X × Y → A}
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    ∀ᶠ i in l, ∀ y, φ i (U y) = ∑ x, φ i (T x) * φ i (f (x, y)) := by
  rw [eventually_all]
  intro y
  filter_upwards [m.sum Finset.univ (fun x => T x * f (x, y)),
    eventually_all.mpr fun x => m.mul (T x) (f (x, y))] with i h₁ h₂
  simp only [h, h₁, h₂]

end Model

/-- The limiting absolute value is correct eventually, on each element. -/
def Tracks (l : Filter I) (φ : ∀ i, A → F i)
    (w : ∀ i, AbsoluteValue (F i) ℝ) (v : AbsoluteValue A ℝ) : Prop :=
  ∀ x, ∀ᶠ i in l, w i (φ i x) = v x

variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}

lemma Tracks.all (h : Tracks l φ w v) [Finite X] (T : X → A) :
    ∀ᶠ i in l, ∀ x, w i (φ i (T x)) = v (T x) :=
  eventually_all.mpr fun x => h (T x)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Place_Infinity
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

/-- A chosen square root of -1. -/
@[ext] structure RootI (K : Type*) [Field K] where
  val : K
  sq : val ^ 2 = -1

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Place_Approx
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

-- Name with no local notation involving section variables.
abbrev FracIdeal (K : Type*) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Descent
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

open scoped Classical

/-- Similar to `Stage` in `OAI.NumberTheory.Transcendence.Arith.Adelic.Defs`, also keeping i. -/
structure Stage where
  field : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ field]
  mem : Complex.I ∈ field

attribute [local instance] Stage.fd

instance instNonemptyStage : Nonempty Stage := by
  have := adjoin.finiteDimensional (IsIntegral.of_pow (n := 4) (by norm_num)
    (by rw [Complex.I_pow_four]; exact isIntegral_one) : IsIntegral ℚ Complex.I)
  exact ⟨⟨ℚ⟮Complex.I⟯, mem_adjoin_simple_self _ _⟩⟩

instance instPreorderStage : Preorder Stage := Preorder.lift Stage.field

instance instNumberFieldSubtypeComplexMemSubfieldToSubfieldRatField (s : Stage) : NumberField s.field.toSubfield :=
  @NumberField.mk _ _ _ s.fd

end Tower

open Tower

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Flat_Profile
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

namespace Profile

variable {X Y : Type}
  [Finite X]
  [Nonempty X]
  [Finite Y]
  [Nonempty Y]
  {T : X → ℂ}
  {U : Y → ℂ}

/-! ### Selector scaling -/

/-! ### Sharp sum bounds -/

variable {I : Type} [Fintype I] {n : ℕ}

lemma pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (p : ℝ) :
    (x ^ p) ^ n = (x ^ n) ^ p := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]

/-! ### Direct sum -/

end Profile

/-! ### Dropping labels -/

namespace Profile

/-! ### TP upper bound -/

variable {v}
  {X : Type}
  [Finite X]
  [Nonempty X]
  {T : X → ℂ}
  {p : ℝ}

lemma le_exp_of_forall {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ 2 ^ (p+ε)) : x ≤ 2 ^ p := by
  rcases le_or_gt x 0 with hx|hx
  · exact hx.trans (by positivity)
  simp only [← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx] at h ⊢
  exact le_of_forall_pos_le_add h

/-! ### FlatTest : exactly the tight profiles -/

end Profile

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_ThermalPrice_CompactSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## A simultaneous selection trick with no measures

Continuous scores f on a compact space of solutions. We can find a
solution with nonnegative score. Furthermore we can simultaneously
saturate all spendable nonpositive penalties, where to score_approx a penalty
it suffices to dominate a score approximately *on adding translates*.

Convolution supplies the additivity trick.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

structure ScoreSystem (A : Type*) [AddCommMonoid A] (X : Type*) where
  shift : A → X → X
  base (x) : shift 0 x = x
  compose (a b x) : shift (a+b) x = shift a (shift b x)
  score : AddSubmonoid (X → ℝ)
  stable {f} : f ∈ score → ∀ a, f ∘ shift a ∈ score
  win {f} : f ∈ score → ∃ x, 0 ≤ f x

namespace ScoreSystem

variable {A : Type*} [AddCommMonoid A] {X : Type*} (E : ScoreSystem A X)

/-- Spendable: some sum of translates, up to arbitrarily small
error per term, dominates a score function. -/
def ScoreApprox (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A), ∃ g ∈ E.score,
      ∀ x, g x ≤ ∑ i, (f (E.shift (a i) x) + ε)

lemma score_approx {f} (h : f ∈ E.score) : E.ScoreApprox f := by
  intro ε he
  exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, f, h, fun x => by simp [E.base, he.le]⟩

lemma add {f g} (hf : E.ScoreApprox f) (hg : E.ScoreApprox g) : E.ScoreApprox (f + g) := by
  intro ε he
  obtain ⟨I,_,_,a,F,hF,fF⟩ := hf _ (half_pos he)
  obtain ⟨J,_,_,b,G,hG,gG⟩ := hg _ (half_pos he)
  refine ⟨I × J, inferInstance, inferInstance, fun p => a p.1 + b p.2,
    (∑ j, F ∘ E.shift (b j)) + ∑ i, G ∘ E.shift (a i),
    E.score.add_mem (E.score.sum_mem fun _ _ => E.stable hF _)
      (E.score.sum_mem fun _ _ => E.stable hG _), fun x => ?_⟩
  simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
  refine (add_le_add (Finset.sum_le_sum fun _ _ => fF _) (Finset.sum_le_sum fun _ _ => gG _)).trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← E.compose, ← E.compose, add_comm (b j) (a i)]
  exact le_of_eq (by ring)

variable [TopologicalSpace X] [CompactSpace X]

/-- Spendable, continuous, nonpositive. -/
def penalties (E : ScoreSystem A X) : AddSubmonoid (X → ℝ) where
  carrier := {g | E.ScoreApprox g ∧ Continuous g ∧ ∀ x, g x ≤ 0}
  zero_mem' := ⟨E.score_approx E.score.zero_mem, continuous_const, fun _ => le_rfl⟩
  add_mem' hf hg := ⟨E.add hf.1 hg.1, hf.2.1.add hg.2.1,
    fun x => add_nonpos (hf.2.2 x) (hg.2.2 x)⟩

end ScoreSystem

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_ZariskiCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine Zariski closure and polynomial specialization

Includes a modified port of `OAI/LinearAlgebra/SpectralBooks/ZariskiCurve.lean` from
OpenAI's November release under Apache License 2.0 (see LICENSE). Changes include module mode,
namespace and naming conventions. We also record the definitional equality with Mathlib's
zero locus of the vanishing ideal, and add lemmas to show membership using interpolation.

For affine algebraic sets with complex coordinates and fields of definition inside ℂ, there
is also the separate Groups Preaffine API. Here we need general fields (including p-adics)
but only a few elementary lemmas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-! ## Port from ZariskiCurve -/

variable {K ι : Type*} [Field K]

/-- Affine Zariski closure expressed by polynomial equations in the coordinates. -/
def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}

theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx

@[simp] theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)

/-- Substitution into a polynomial equation transports vanishing along any
polynomial map of affine coordinate spaces. -/
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)

/-- A polynomial curve contained in `S` away from zero specializes to a point
of its Zariski closure. This also applies to curves arising from local Laurent
weights when their total exponents on the support are nonnegative. -/
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]

/-! ## Additional lemmas -/
open MvPolynomial

@[simp] theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_PowerSpan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Powers of tensors in an affine Zariski closure

A linear functional of the coefficients of an `n`th tensor power is a
polynomial in the original coefficients. The powers of points of a Zariski
closure therefore lie in the span of the powers of the original points.

Port of `OAI/LinearAlgebra/SpectralBooks/PowerSpan.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode, names and use of `Tensor.tpow`.
-/

section
namespace OAI.NumberTheory.Transcendence

section
variable {K : Type*} [Field K]

/-- Every linear subspace of a finite-dimensional coordinate space is affine
Zariski closed. -/
theorem zcl_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    zcl (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy

end

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Dual_Symmetric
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

theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T

open MvPolynomial

end Linear

open Filter

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Price_Width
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

/-- Total slope equals final minus initial position. -/
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring

/-- Penalty via local terms. Last two terms are boundary terms. -/
def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))

theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring

theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp

variable (f : Fin (n+1) → S)

def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)

end SharingCycle

/-! ### Amplification -/

variable {n : ℕ}

/-- Semiperimeter of a polygon. -/
def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2

theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Flat_Mask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The diagonal mask

To add one point `c` to a shared label, at the same time we want to
extract an independent wire between `a` and `b` (two existing points).
Think of the mask as having five ports: at `a` an old label value
and a wire endpoint, similarly at `b`, at `c` the new label value.

When the two old labels agree, it tests that the new one also agrees,
and that wire endpoints agree. We allow arbitrary Boolean values of
the mask otherwise.

We prove an economical realization: encode ports by integer vectors.
Use a linear and a quadratic constraint, each a zero-sum of functions of
local data. Quadratic testing forces a squared norm to vanish.
Via finite Fourier expansion, pay asymptotically at most
the triangle cost times bits.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter
open scoped Classical

namespace Cap

namespace Code

abbrev Vec (k m : ℕ) := Fin k → Fin m
abbrev Group' (k m : ℕ) :=
  (Fin k → ZMod (4 * m)) × ZMod (k * m ^ 2 + 1)

variable {k m : ℕ}

def entry (x : Vec k m) (i : Fin k) : ℤ := x i

lemma bounds (x : Vec k m) (i : Fin k) :
    0 ≤ entry x i ∧ entry x i < m := by
  unfold entry
  omega

def left (h u : Vec k m) : Group' k m :=
  (fun i => ↑(-entry h i - entry u i),
    ↑(∑ i, (-(entry h i) ^ 2 - 2 * entry h i * entry u i) : ℤ))

def right (h v : Vec k m) : Group' k m :=
  (fun i => ↑(entry v i), ↑(∑ i, 2 * entry h i * entry v i))

def top (g : Vec k m) : Group' k m :=
  (fun i => ↑(entry g i), ↑(∑ i, (entry g i) ^ 2))

lemma diag (h u v g : Vec k m) :
    left h u + right h v + top g = 0 ↔ g = h ∧ u = v := by
  unfold left right top
  rw [Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_add_distrib]

  constructor
  · rintro ⟨lin, quad⟩
    have e (i) : -entry h i - entry u i + entry v i + entry g i = 0 := by
      apply abs_eq_zero.mp
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) ?_ ((dvd_abs _ _).mpr (lin i))
      have := bounds h i
      have := bounds u i
      have := bounds v i
      have := bounds g i
      rw [abs_lt]
      omega
    have eq (i) : -(entry h i) ^ 2 - 2 * entry h i * entry u i +
        2 * entry h i * entry v i + (entry g i) ^ 2 = (entry g i - entry h i) ^ 2 := by
      linear_combination 2 * entry h i * e i
    simp only [eq] at quad
    have eq0 : ∑ i, (entry g i - entry h i) ^ 2 = 0 := by
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_ quad
      have b (i) : (entry g i - entry h i) ^ 2 ≤ (m:ℤ) ^ 2 := by
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have := bounds g i
        have := bounds h i
        rw [abs_le]
        omega
      refine (Finset.sum_le_sum (fun i _ => b i)).trans_lt ?_
      simp

    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at eq0
    constructor <;> intro i
    all_goals
      have hg := eq0 _ (Finset.mem_univ i)
      rw [sq_eq_zero_iff] at hg
      have hl := e i
      unfold entry at hg hl
      omega
  · rintro ⟨h1, h2⟩
    rw [funext h1, funext h2]
    ring_nf
    simp

end Code

end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Flat_Upgrade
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

variable {p q b c : ℝ}
  {J : Type}
  [Fintype J]
  [DecidableEq J]

abbrev ints := (Int.castRingHom ℂ).range

/-! ### Reduction to wires -/

end Reso

open Reso

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Envelope_Relay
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

variable {K : Subfield ℂ}
  {v : AbsoluteValue K ℝ}

lemma log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Height_Arithmetic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic tools for the height obstruction

* `rescale`: make a tensor integral while respecting given constraints
  on the absolute value of the scaling factor at each infinite place,
  as long as we have room in the mean. Application of Minkowski.
* `glue`: given local approximations to a fixed tensor, produce a
  simultaneous approximation as a linear combination of those. CRT.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open Real Filter NumberField
open OAI.NumberTheory.Transcendence.Arith

variable {K X : Type} [Field K] [NumberField K] [Finite X]

/-- Field-dependent additive cost for `rescale`. -/
def cost (K : Type) [Field K] [NumberField K] : ℝ :=
  |log (discr K)| / Module.finrank ℚ K + 1

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Drive_AGL
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine matrices

Pairs of an invertible matrix and a column vector, representing `x ↦ A x + b`.
Used for arithmetic path translations, labeling auxiliary sheets, etc.
-/

section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence

/-- Affine matrix; acts in column convention. -/
@[ext]
structure AGL (ι R : Type*) [DecidableEq ι] [Fintype ι] [CommRing R] where
  lin : GL ι R
  offset : ι → R

namespace AGL

variable {ι R S T : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]

/-- Act by the affine matrix. -/
def act (g : AGL ι R) (x : ι → R) : ι → R :=
  g.lin.val *ᵥ x + g.offset

instance instMul : Mul (AGL ι R) := ⟨fun g h => ⟨g.lin * h.lin, g.act h.offset⟩⟩
instance instOne : One (AGL ι R) := ⟨⟨1, 0⟩⟩
instance instInv : Inv (AGL ι R) := ⟨fun g => ⟨g.lin⁻¹, -(g.lin⁻¹.val *ᵥ g.offset)⟩⟩

section
variable (g h : AGL ι R)

@[simp] lemma lin_mul : (g * h).lin = g.lin * h.lin := rfl
@[simp] lemma lin_one : (1 : AGL ι R).lin = 1 := rfl
@[simp] lemma lin_inv : g⁻¹.lin = g.lin⁻¹ := rfl

@[simp] lemma offset_mul : (g * h).offset = g.act h.offset := rfl
@[simp] lemma offset_one : (1 : AGL ι R).offset = 0 := rfl
lemma offset_inv : g⁻¹.offset = -(g.lin⁻¹.val *ᵥ g.offset) := rfl

@[simp] lemma act_zero : g.act 0 = g.offset := by simp [act]
@[simp] lemma act_one (x : ι → R) : (1 : AGL ι R).act x = x := by simp [act]
lemma act_mul (x : ι → R) : (g * h).act x = g.act (h.act x) := by
  simp [act, mulVec_add, add_assoc]

end

instance instGroup : Group (AGL ι R) where
  one_mul g := AGL.ext (by simp) (by simp)
  mul_one g := AGL.ext (by simp) (by simp)
  mul_assoc g h i := AGL.ext (by simp [mul_assoc]) (by simp [act_mul])
  inv_mul_cancel g := AGL.ext (by simp) (by simp [act, offset_inv])

/-- Embed the linear group. -/
def linear : GL ι R →* AGL ι R where
  toFun A := ⟨A, 0⟩
  map_one' := rfl
  map_mul' A B := AGL.ext rfl (by simp)

@[simp] lemma lin_linear (A : GL ι R) : (linear A).lin = A := rfl
@[simp] lemma offset_linear (A : GL ι R) : (linear A).offset = 0 := rfl
@[simp] lemma act_linear (A : GL ι R) (x) : (linear A).act x = A.val *ᵥ x := by simp [act]

/-- Translation. -/
def shift (x : ι → R) : AGL ι R := ⟨1, x⟩

section
variable (x y : ι → R)

@[simp] lemma lin_shift : (shift x).lin = 1 := rfl
@[simp] lemma offset_shift : (shift x).offset = x := rfl
@[simp] lemma act_shift : (shift x).act y = y + x := by simp [act]

@[simp] lemma shift_zero : shift (0 : ι → R) = 1 := rfl

end

/-- Change of scalars. -/
def map (f : R →+* S) : AGL ι R →* AGL ι S where
  toFun g := ⟨GeneralLinearGroup.map f g.lin, f ∘ g.offset⟩
  map_one' := AGL.ext (by simp) (by ext; simp)
  map_mul' g h := AGL.ext (by simp) (by
    funext i
    simp [act, RingHom.map_mulVec])

section

variable (f : R →+* S) (g : AGL ι R)

@[simp] lemma lin_map : (map f g).lin = GeneralLinearGroup.map f g.lin := rfl
@[simp] lemma offset_map : (map f g).offset = f ∘ g.offset := rfl

@[simp] lemma map_linear (A : GL ι R) :
    map f (linear A) = linear (GeneralLinearGroup.map f A) :=
  AGL.ext rfl (by ext; simp)

@[simp] lemma map_shift (x : ι → R) : map f (shift x) = shift (f ∘ x) :=
  AGL.ext (by simp) rfl

@[simp] lemma map_id : map (RingHom.id R) g = g := rfl

end

end AGL
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_AGL_Tile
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

open Matrix

open Function

namespace AGL
open Matrix

variable {ι α R S : Type*}

section Slot
variable [Preorder α]

/-- Location of a free entry in an upper affine matrix. -/
def isSlot (b : ι → α) (i : ι) : Option ι → Prop
  | some j => b i < b j
  | none => True

@[ext]
structure Slot (b : ι → α) where
  i : ι
  j : Option ι
  h : isSlot b i j

end Slot

variable [Fintype ι] [DecidableEq ι] [Preorder α] [CommRing R] [CommRing S]

/-- Entry of an affine matrix. Column `none` is the offset. -/
def entry (g : AGL ι R) (i : ι) : Option ι → R
  | some j => g.lin.val i j
  | none => g.offset i

@[simp] theorem entry_some (g : AGL ι R) (i j : ι) : g.entry i (some j) = g.lin.val i j := rfl
@[simp] theorem entry_none (g : AGL ι R) (i : ι) : g.entry i none = g.offset i := rfl

end AGL

/-! ## Counting boundary slots -/

/-- Exceptional set of proportion at most `1 / A` (for finite types, `A > 0`). -/
def Rare {X : Type*} (A : ℕ) (p : X → Prop) : Prop :=
  A * Nat.card (Subtype p) ≤ Nat.card X

/-! ## Bounds including the inverse -/

open Matrix

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Geometry_Transfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transference interface for dual approximation arguments

Classical geometry of numbers: inhomogeneous approximation in terms of dual
obstructions. Polynomial losses suffice here. We use this to transport
information through algebraic approximations in the tensor arguments.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module Matrix
open scoped InnerProductSpace

/-- The subring of Gaussian integers in the complex numbers. -/
def gaussian : Subring ℂ := GaussianInt.toComplex.range

/-- Transference principles (assembly node). -/
class TransferLaws : Prop where
  /-- Inhomogeneous approximation in Euclidean space. -/
  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H
  /-- Coordinate formulation (sup norm). -/
  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H
  /-- Complex torus approximation by a dictionary (dual obstruction only). -/
  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common field -/

namespace OAI.NumberTheory.Transcendence

/-- The algebraic numbers, inside ℂ. Use `↥qbar` or just `qbar` as type. -/
noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

-- Bridge for instance synthesis with the default ℚ-algebra instance (diamond
-- with the IntermediateField instance; defeq at default transparency).
instance instIsAlgClosureRatSubtypeComplexMemIntermediateFieldQbar : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
instance instIsAlgClosedSubtypeComplexMemIntermediateFieldRatQbar : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ

end OAI.NumberTheory.Transcendence
end

section
-- module Solutions.OAIQ842AE.Transcendence_MatrixApprox_Coords
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of coordinates

`Coord m n K` is a change of coordinates (mutually inverse pair of
matrices), from `n` to `m`. For `G : Coord m n K`, `H : Coord p q K`,
`G.change H` takes a matrix from `q` to `n` and returns a matrix from
`p` to `m`.

* Composition: `Coord.comp_change`, `Coord.change_mul`.
* Constructors: `Coord.of` (check inverse with any decidable equalities),
  `perm`, `refl`, `map`, `diagonal`, `kronecker`, `blockDiagonal`, ...
* Estimates `Near.change`, `Coord.Small.comp`, ...
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

open scoped Kronecker

variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]

namespace Coord

section

variable [Semiring K]

@[simps]
def of [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K)
    (h : A * B = 1) (h' : B * A = 1) : Coord m n K where
  mat := A
  inv := B
  mat_inv := by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat := by intro; rw [h']; congr; exact Subsingleton.elim ..

@[ext]
theorem ext {G H : Coord m n K} (h : G.mat = H.mat) : G = H := by
  classical
  have e : G.inv = H.inv := by
    rw [← Matrix.mul_one G.inv, ← H.mat_inv, ← Matrix.mul_assoc, ← h,
        inv_mat, Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h, e⟩

end

section

variable [CommSemiring K]

@[simps (rhsMd := .default)]
def kronecker (G : Coord m n K) (H : Coord p q K) :
    Coord (m × p) (n × q) K := by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul, mat_inv, mat_inv, one_kronecker_one])
    (by rw [← mul_kronecker_mul, inv_mat, inv_mat, one_kronecker_one])

@[simps]
def transpose (G : Coord m n K) : Coord n m K where
  mat := G.matᵀ
  inv := G.invᵀ
  mat_inv := by intro; rw [← transpose_mul, inv_mat, transpose_one]
  inv_mat := by intro; rw [← transpose_mul, mat_inv, transpose_one]

end

section

variable [Semiring K]

@[simps (rhsMd := .default)]
def ofUnits [DecidableEq m] (U : (Matrix m m K)ˣ) : Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul

variable [DecidableEq ι] [Fintype ι]

@[simps (rhsMd := .default)]
def blockDiagonal (G : ι → Coord m n K) : Coord (m × ι) (n × ι) K := by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)

variable {μ ν ρ τ : ι → Type*}
  [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  [∀ i, Fintype (ρ i)] [∀ i, Fintype (τ i)]

@[simps (rhsMd := .default)]
def blockDiagonal' (G : ∀ i, Coord (μ i) (ν i) K) :
    Coord (Σ i, μ i) (Σ i, ν i) K := by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)

end

end Coord


end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_PeriodRelations_Score_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cold score extension of a plane price

Towards Schanuel, following MH §B7 “Scored tensors and the cold wire”.
Here we extend the Tensor.Flat.Profile API for scores.

Scores on a tensor format are just a function of the index. We
particularly want scores that are sums of per-leg contributions
(`IsScore`). For flexibility some definitions don't require `IsScore`.

Main prices:

* `rate`: exponential units, like Profile's `ρ`. Pairing be much less
  than one even on nonzero tensors (negative scores).
* `fee`: evaluated on **nonzero** tensors, the natural logarithm,
  i.e. MH's H⁎.

Scores are in nats. Beware `Profile.log` in bits.
`Profile.overhead` on a finite set of sites is the temperature/width
parameter, i.e. price in bits of one shared bit. So sharp (direct) sum
rules should use exponent inverse-overhead on exponential prices;
coarse sum incurs fee increment at most overhead × log (term count).

We formulate the sector supremum using all pure masks (and score lower
bounds on the mask's support) for simplicity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-! ### Scores -/

/-- Scores at a power. -/
abbrev total (s : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ := fun x => ∑ i, s (x i)

/-! ### Rates -/

open Filter Topology

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_CAT_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Nonpositive curvature: paths

Basic CAT(0) API for thermal geometry. No completeness or properness in
`Space`. Uses squared-distance comparison with no chosen parametrization
data in the typeclass. The path `chord` is uniquely determined. Also polarization and
projection onto complete geodesically convex subsets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

/-- CAT(0) comparison: squared distance is strongly convex on chords. -/
class Space (X : Type*) [MetricSpace X] : Prop where
  segment (a b : X) (t : I) : ∃ c : X, ∀ z : X,
    dist z c ^ 2 ≤ (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2

variable {X Y : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y]

/-- Constant speed geodesic parametrization. -/
def chord (a b : X) (t : I) : X :=
  (Space.segment a b t).choose

variable {a b z : X} {t : I}

def halfTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] theorem coe_halfTime : (halfTime : ℝ) = 1 / 2 := rfl
@[simp] theorem symm_halfTime : σ halfTime = halfTime := by ext; simp <;> norm_num

/-- Closed under geodesic segments. -/
def Geoconvex (s : Set X) : Prop :=
  ∀ ⦃a : X⦄, a ∈ s → ∀ ⦃b : X⦄, b ∈ s → ∀ t, chord a b t ∈ s

/-- Polarization on two directed chords. -/
def cross (a b c d : X) : ℝ :=
  (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2

omit [Space X] in
@[simp] theorem cross_self (a b : X) : cross a b a b = dist a b ^ 2 := by
  simp only [cross, dist_self, dist_comm b a]
  ring

end OAI.NumberTheory.Transcendence.Schanuel.CAT
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_Cube_Grid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset
open scoped Classical BigOperators

abbrev Vec := EuclideanSpace ℝ (Fin 2)

/-- Half-open grid. -/
def grid (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => range n

/-- Closed grid. -/
def box (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) := grid ι (n+1)

/-- Unit direction, with arbitrary step length. -/
def step {ι : Type} (i : ι) (k : ℕ) : ι → ℕ := fun j => if j = i then k else 0

variable {ι : Type}

variable [Fintype ι] {m n : ℕ} {x y : ι → ℕ}

lemma mem_grid : x ∈ grid ι n ↔ ∀ i, x i < n := by simp [grid]

lemma mem_box : x ∈ box ι n ↔ ∀ i, x i ≤ n := by simp [box, mem_grid]

lemma zero_grid (hn : 0 < n) : (0 : ι → ℕ) ∈ grid ι n := mem_grid.mpr fun _ => hn

lemma zero_box (n : ℕ) : (0 : ι → ℕ) ∈ box ι n := zero_grid n.succ_pos

lemma card_grid (ι : Type) [Fintype ι] (n : ℕ) :
    #(grid ι n) = n ^ Fintype.card ι := by simp [grid]

section Positions

variable (v : ι → Vec)

/-- Position for a grid with `n` steps per axis. -/
def pos (n : ℕ) (x : ι → ℕ) : Vec := ∑ i, ((x i : ℝ) / n) • v i

def extent : ℝ := ∑ i, ‖v i‖

end Positions

section Cells

variable {b : ℕ}

/-- Cell index with bin length `b`. -/
def cell (b : ℕ) (x : ι → ℕ) : ι → ℕ := fun i => x i / b

end Cells

/-! ### Parameters for the two meshes -/

/-- A dyadic length. -/
structure Batch where
  n : ℕ
  pow : ∃ k : ℕ, n = 2^k
  two_le : 2 ≤ n

variable (r b : Batch)

/-- Reciprocal length. -/
def Batch.h : ℝ := (r.n:ℝ)⁻¹

/-- Side in cells for the anchor grid (we allow an extra cell). -/
def Batch.side : ℕ := r.n*r.n

/-- Side in steps for the tile grid. A cell has `b.n` steps per side. -/
def N : ℕ := r.side * b.n

/-- Smoothing length (for the lower bound). -/
def L : ℕ := r.n * b.n

/-- Trimmed side, after removing a strip to allow smoothing. -/
def core : ℕ := N r b - L r b

lemma Batch.pos : 0 < r.n := by have := r.two_le; omega

lemma Batch.pos_real : 0 < (r.n:ℝ) := Nat.cast_pos.mpr r.pos

lemma Batch.one_le : 1 ≤ (r.n:ℝ) := by exact_mod_cast r.pos

lemma Batch.hpos : 0 < r.h := inv_pos.mpr r.pos_real

lemma Batch.h_le : r.h ≤ 1 := inv_le_one_of_one_le₀ r.one_le

lemma Batch.side_pos : 0 < r.side := Nat.mul_pos r.pos r.pos

lemma Batch.n_mul_h : (r.n:ℝ) * r.h = 1 := mul_inv_cancel₀ r.pos_real.ne'

lemma N_pos : 0 < N r b := Nat.mul_pos r.side_pos b.pos

def Batch.of (k : ℕ) : Batch where
  n := 2^(k+1)
  pow := ⟨k+1, rfl⟩
  two_le := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by positivity)

open Filter Topology

/-! ### Sites

The boundary (anchors plus remote test points) depends only on `r` and
will be fixed before `b` gets large. -/

abbrev BP (ι : Type) [Fintype ι] (n : ℕ) := ↥(box ι n)

def boxZero : BP ι n := ⟨0, zero_box _⟩

instance boxPointNonempty : Nonempty ↥(box ι n) := ⟨boxZero⟩

def clip (n : ℕ) (x : ι → ℕ) : BP ι n :=
  if h : x ∈ box ι n then ⟨x,h⟩ else boxZero

lemma val_clip (hx : x ∈ box ι n) : (clip n x).val = x := by simp [clip, hx]

@[simp] lemma clip_val (x : BP ι n) : clip n x.val = x :=
  Subtype.ext (val_clip x.property)

variable (ι)
abbrev Cell (r : Batch) := BP ι r.side
abbrev Corner := BP ι 1
abbrev Boundary (r : Batch) := BP ι (r.side+1) ⊕ Option ι
abbrev Hidden (r b : Batch) := BP ι (N r b)
abbrev Tile (r b : Batch) := ↥(grid ι (N r b))
abbrev Sites (r b : Batch) := Boundary ι r ⊕ Hidden ι r b
variable {ι}

def anchor (x : ι → ℕ) : Boundary ι r := .inl (clip _ x)

def far (i : ι) : Boundary ι r := .inr (some i)

/-- Reference placement. -/
def refPos (v : ι → Vec) : Boundary ι r → Vec
  | .inl x => pos v r.side x.val
  | .inr (some i) => (r.n:ℝ) • v i
  | .inr none => EuclideanSpace.single 0 1

variable {r b}

lemma ref_anchor (v : ι → Vec) (hx : x ∈ box ι (r.side+1)) :
    refPos r v (anchor r x) = pos v r.side x := by
  simp [anchor, refPos, val_clip hx]

lemma ref_unit (r) (v : ι → Vec) :
    dist (refPos r v (anchor r 0)) (refPos r v (.inr none)) = 1 := by
  rw [ref_anchor _ (zero_box ..)]
  simp [pos, refPos]

/-- Legs of the corner label. -/
def pins (c : Cell ι r) (z : Corner ι) : Boundary ι r :=
  anchor r (c.val + z.val)

abbrev Posts (b : Batch) (c : Cell ι r) :=
  Corner ι ⊕ {x : Hidden ι r b // cell b.n x.val = c.val}

/-- Legs of a full scaffold label. -/
def span (b) (c : Cell ι r) : Posts b c → Sites ι r b
  | .inl z => .inl (pins c z)
  | .inr x => .inr x.val

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_Cube_Displacement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset CAT
open scoped Classical BigOperators RealInnerProductSpace unitInterval

variable {ι : Type} [Fintype ι]

namespace Frame

variable {v : ι → Vec} {r b : Batch} {t : ℝ} {X : Type} [MetricSpace X]
variable {x : ι → ℕ}
  (i j : ι)

def reach (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  ‖v i‖ + t * extent v + t*t

def err (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  t * (reach v i t + reach v i t) + t * (extent v)^2

-- Include a constant to absorb the large offset.
def trend (v : ι → Vec) (r b : Batch) (i : ι) (x : ι → ℕ) : ℝ :=
  r.h * ‖(r.n:ℝ) • v i‖^2 - 2*⟪pos v (N r b) x, v i⟫

def time (r b : Batch) : I :=
  ⟨r.h / N r b, by
    have hp : (1:ℝ) ≤ N r b := by exact_mod_cast N_pos r b
    exact ⟨div_nonneg r.hpos.le (by positivity),
      div_le_one_of_le₀ (r.h_le.trans hp) (by positivity)⟩⟩

variable [Space X]

def lossBound (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  Real.sqrt ((‖v i‖ + t)^2 + (reach v i t)^2 - 2*‖v i‖^2 + 4*err v i t)

def pairBound (v : ι → Vec) (i j : ι) (t : ℝ) : ℝ :=
  let d := dist (v i) (v j)
  (d+t)^2 - d^2 + 2*t*(d+t) + 2*(d+t)*(lossBound v i t + lossBound v j t) +
    8*(err v i t + err v j t)

def billBound (v : ι → Vec) (t : ℝ) : ℝ :=
  (∑ i, lossBound v i t) + ∑ i, ∑ j, pairBound v i j t

@[fun_prop] lemma continuous_billBound (v : ι → Vec) : Continuous (billBound v) := by
  unfold billBound pairBound lossBound err reach
  fun_prop

end Frame

/-! ## Discrete regularization

We have values on a fine grid in a CAT(0) space. If these values satisfy
axis Lipschitz bounds for steps of some dyadic length `l` then we can
smooth them to obtain the same Lip bounds on steps of length 1 (on a
trimmed grid). We use only midpoints to smooth. In effect these are
dyadic means over cubes of translates; to get the needed coupling under
translations, the means can be taken recursively by averaging the two
submeans for offsets even and odd on one axis.
-/

section Regularize

variable {X : Type} [MetricSpace X] [Space X]

abbrev Mesh (ι X : Type) := (ι → ℕ) → X

def mid (f g : Mesh ι X) : Mesh ι X :=
  fun x => chord (f x) (g x) halfTime

/-- `g` obtained using pointwise midpoints of shifted inputs. -/
def Smooth (l : ℕ) (f g : Mesh ι X) : Prop :=
  ∀ P : Mesh ι X → Prop, (∀ y ∈ box ι l, P (fun x => f (x + y))) →
    (∀ u v, P u → P v → P (mid u v)) →
    P g

end Regularize

/-! ### Constructing frames given anchor data -/

section Setup

variable {X : Type} [MetricSpace X] {r b : Batch} {v : ι → Vec}

def tol (v : ι → Vec) (C h : ℝ) : ℝ :=
  h * (2*C + 2 + 4*extent v)

/-- Anchor and reference sites almost have their intended distances.
Ask for high precision to have plenty of control of the finest anchor increments. -/
def Net (v : ι → Vec) (A : Boundary ι r → X) : Prop :=
  ∀ a b, |dist (A a) (A b) - dist (refPos r v a) (refPos r v b)| ≤ r.h^3

def mark (r b : Batch) (x : ι → ℕ) : Boundary ι r :=
  anchor r (cell b.n x)

end Setup

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_WireGeometry_Defs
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

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_TensorPrice_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

open Filter Topology
open scoped Pointwise

/-- Entry test for an obstruction vector to be short. Precision in bits. -/
def ShortEntry (c : ℝ) (x : K) : Prop :=
  NumberField K → IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 2 ^ c

/-! ### Changing the sites and scale -/

/-! ### Main interface -/

/-! ### High-level API -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_SpectralBooks_Rigidity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Inner product rigidity

Two crossed placements force the dual parallelogram law (using differentiability
and convexity), and hence every compatible norm comes from an inner product.
See `ShiftedCrossingCost.innerProductSpace`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Shorten

/-! # Moving the two crossing centers at smooth unit vectors

The shifted crossing supplies a lower bound on the larger of the two placement costs.
Testing it on small displacements gives the manuscript's squared dual norm inequality.
-/

noncomputable section
open Filter Topology
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The limiting cost inequality for two shifted crossing factorizations, with arbitrary
centers on the two cuts. Each displayed cost accounts for one half of its symmetric placement. -/
@[expose] def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ∀ p m : E,
    t + u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))

end

end

end

section -- DualNorming

/-! # Norming by derivatives of the norm

The derivative of a norm at any nonzero differentiability point also occurs
at the normalization of that point. In finite dimension these derivatives
approximate the norm of every vector from below.
-/

open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of the norm at its differentiable unit vectors. -/
def smoothNormDerivatives (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] ℝ) :=
  {f | ∃ x : E, ‖x‖ = 1 ∧ HasFDerivAt (fun z : E => ‖z‖) f x}

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_SpectralBooks_Sector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Busemann convex sectors

For a pair of geodesic segments with equal basepoint, and with distances proportional
at equal times, the interpolating sector has seminorm geometry.
See `sectorMap_triangle_seminorm`.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- OAI/Geometry/HyperbolicGroups/Basic

/-- A constant-speed metric segment, parametrized on [0,1]. -/
def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y

def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y

end

section -- Sector

open Set

variable {X : Type*} [MetricSpace X]

/-- Metric characterization of the point at parameter `t` on a segment. -/
def SectorFraction (a b z : X) (t : ℝ) : Prop :=
  dist a z = t * dist a b ∧ dist z b = (1-t) * dist a b

/-- Busemann convexity in its metric-fraction form. -/
def SectorBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b a' b' z w : X, ∀ t ∈ Icc (0 : ℝ) 1,
    SectorFraction a b z t → SectorFraction a' b' w t →
    dist z w ≤ (1-t) * dist a a' + t * dist b b'

/-- Choose a metric segment in the geodesic space. -/
noncomputable def sectorSegment (g : IsGeodesic X) (a b : X) : ℝ → X := (g a b).choose

/-- Parameter domain of the sector with allowable radii `D`. -/
def sectorDomain (D : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ D}

/-- The manuscript's sector map. At the origin the parameter `0/0` is zero. -/
noncomputable def sectorMap (g : IsGeodesic X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  sectorSegment g (a (p.1+p.2)) (b (p.1+p.2)) (p.2/(p.1+p.2))

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_WireGeometry_Realize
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

open Set OAI.NumberTheory.Transcendence.Shared.SpectralBooks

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_WireGeometry_Comparison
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

open Set Filter Topology OAI.NumberTheory.Transcendence.Shared.SpectralBooks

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

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_Cube_Geodesic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

open Tensor Tensor.WireGeometry TensorPrice Set Filter Topology
open scoped Classical unitInterval

variable {K S T : Type} [Field K]

/-! ### Compactness construction of geodesic hulls
Variation of the construction in WireGeometry.Realize, keeping prices.
-/

inductive Term (S : Type)
| leaf (s : S)
| join (a b : Term S) (t : I)

open Term

def Term.height : Term S → ℕ
  | .leaf _ => 0
  | .join a b _ => max a.height b.height + 1

/-! ### Joint convexity of price -/

end OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_Cube_Scaffold
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Scaffold

Labels per bin, covering boundary pins as well as hidden sites,
repeated. On top of the expense of pin-only labels (β, or close),
an extension can spend some excess; but if the excess is moderate then
every hidden site is close to its bin's pin. This is the role of the
repetition.

Also here: preparation of the neighborhood and device.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Finset Filter Topology
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] (r b : Batch)

/-- Surface scale. -/
def J (ι : Type) [Fintype ι] (r b : Batch) := N r b ^ (Fintype.card ι - 1)

/-- Total label count divided by J. -/
def budget (ι : Type) [Fintype ι] (r : Batch) := Fintype.card (Cell ι r) * r.side

lemma J_pos (ι : Type) [Fintype ι] (r b : Batch) : 0 < J ι r b := pow_pos (N_pos ..) _

lemma tiles [Nonempty ι] : Fintype.card (Tile ι r b) = N r b * J ι r b := by
  unfold Tile
  rw [Fintype.card_coe, card_grid, J, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]

abbrev Slots (ι : Type) [Fintype ι] (r b : Batch) :=
  Cell ι r × Fin (r.side * J ι r b)

variable (K ι)

variable {K ι r b}

namespace Challenge

lemma eventually_abs {A : Type*} [TopologicalSpace A] (x : A) {f : A → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - f x| ≤ ε :=
  (hf.tendsto x).eventually (Metric.closedBall_mem_nhds _ hε)

end Challenge

/-! ### Smoothing controls prices -/

variable {X : Type}

/-- Fill in hidden positions. -/
def fill (b) (A : Boundary ι r → X) (g : Mesh ι X) : Sites ι r b → X :=
  Sum.elim A (fun x => g x.val)

open CAT

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_TensorHeight_FiniteGeneration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite generation and grouping words into blocks
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Multiplicative
variable {M : Type*} [CommMonoid M]

/-- Nonnegative-weight lines of a finitely generated inventory. -/
def cut (w : M →* Multiplicative ℤ) (P : Submonoid M) : Submonoid M where
  carrier := {x ∈ P | 0 ≤ toAdd (w x)}
  one_mem' := ⟨P.one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, k⟩
    exact ⟨P.mul_mem hx hy, by rw [map_mul, toAdd_mul]; exact add_nonneg h k⟩

variable {A : Type*}

/-- A scheme for extending evidence from letters to words, with two
parameters: available tokens (of type A), and a bit overhead.
The same tokens may be reused; the bit overhead adds. -/
structure Batch (P : M → Set A → ℝ → Prop) : Prop where
  mono {x s t b c} : P x s b → s ⊆ t → b ≤ c → P x t c
  one : P 1 ∅ 0
  mul {s x y b c} : P x s b → P y s c → P (x*y) s (b+c)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_TensorHeight_Local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local and global estimates

For the height obstruction we use all Archimedean embeddings, charging
log Frobenius norm there, and just one extra column, dyadic, charging
(integral) levels of entrywise divisibility, localized away from odd
denominators. All rates in bits.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor
variable {K : Type} [Field K]

/-- Archimedean and dyadic columns. -/
abbrev LocalIndex (K : Type) [Field K] := Option (K →+* ℂ)

/-- At most 2^a in dyadic absolute value, using coarse integer thresholds. -/
def DyadicBound (a : ℝ) (x : K) : Prop :=
  ∃ (k : ℤ), k ≤ a ∧ ∃ d : ℕ, Odd d ∧ IsIntegral ℤ (x * 2 ^ k * d)

section

variable [NumberField K]

/-- Mean tax, averaging Archimedean with dyadic. -/
def tax (u : LocalIndex K → ℝ) : ℝ :=
  (∑ σ : K →+* ℂ, (u (some σ) + u none)) / (2 * Fintype.card (K →+* ℂ))

end

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Log-Frobenius (or dyadic divisibility) bound. -/
def LocalBound (t : LocalIndex K) (v : X → K) (a : ℝ) : Prop :=
  match t with
  | none => ∀ x, DyadicBound a (v x)
  | some σ => ∑ x, ‖σ (v x)‖ ^ 2 ≤ ((2:ℝ) ^ a) ^ 2

/-- Integral throughout. -/
def IntegralEntries (v : X → K) := ∀ x, IsIntegral ℤ (v x)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_TensorPrice_Duality
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dual bounds for words of tensors
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

section ShortEntry

variable {x y : K} {a b : ℝ}

lemma ShortEntry.mono (h : ShortEntry a x) (g : a ≤ b) : ShortEntry b x :=
  fun k => ⟨(h k).1, fun σ => ((h k).2 σ).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) g)⟩

lemma ShortEntry.mul (h : ShortEntry a x) (g : ShortEntry b y) : ShortEntry (a+b) (x*y) :=
  fun k => ⟨(h k).1.mul (g k).1, fun σ => by
    rw [map_mul,norm_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul ((h k).2 σ) ((g k).2 σ) (norm_nonneg _) (by positivity)⟩

lemma ShortEntry.one : ShortEntry 0 (1 : K) := fun _ => ⟨isIntegral_one,by simp⟩

lemma ShortEntry.zero (a) : ShortEntry a (0 : K) :=
  fun _ => ⟨isIntegral_zero,fun _ => by simp only [map_zero,norm_zero] <;> positivity⟩

end ShortEntry

/-! ### Alphabet combinatorics -/

/-! ### Product of tickets -/

/-! ### Exact-cost tickets -/

/-! ### Descending support on positive words -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Separation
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

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_TensorPrice_Menu
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: the menu semiring.

`Menu` is a bundled finite live set
of objects (zeros harmless; live = at least one nonzero).
We connect to the earlier tropical duality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

namespace Menu

lemma finite_pow {α : Type*} [Monoid α] {s : Set α} (hs : s.Finite) (n : ℕ) :
    (s ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ n ih => rw [pow_succ]; exact ih.mul hs

end Menu

/-! ### Unbundling tropical prices

A nonzero singleton sub-menu achieves the menu price: throw
away zero, then induct on the remaining possibilities.
-/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Dual_Separation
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

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_TensorPrice_Square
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

open Tensor Tensor.WireGeometry
open scoped Classical

open Filter Topology
open scoped Pointwise

namespace Square

abbrev S := Fin 4

end Square

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_ThermalPrice_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

section
variable {X Y : Type}

/-- Euclidean length -/
def eu [Fintype X] (x : X → ℂ) : ℝ := ‖WithLp.toLp 2 x‖

end

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_ThermalPrice_Height
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Bridge theorem and its height input
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped BigOperators

/-- Dyadic smallness, using integral levels. -/
def DyadicNormBound {F X : Type} [Field F] (E : X → F) (b : ℝ) : Prop :=
  ∃ (k : ℤ) (d : ℕ), Odd d ∧ (2 : ℝ) ^ (-k) ≤ b ∧
    ∀ i, IsIntegral ℤ (E i * 2 ^ (-k) * d : F)

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_Batcher
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

section

namespace OAI.NumberTheory.Transcendence.Batcher

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

section Network

/-- A contiguous block of records in the network. -/
abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α

theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Read the first half of a block. -/
def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩

/-- Read the second half of a block. -/
def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩

/-- Write the two halves of a block. -/
def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩

@[simp] theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]

@[simp] theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]

@[simp] theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega

variable {α : Type*} [LinearOrder α]

/-- Value written at the smaller index of a comparator. -/
def lower (up : Bool) (x y : α) : α := if up then min x y else max x y

/-- Value written at the larger index of a comparator. -/
def upper (up : Bool) (x y : α) : α := if up then max x y else min x y

/-- One merge phase. The two recursive calls are parallel disjoint blocks. -/
def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))

/-- Sort a block, with ascending order requested by `true`. -/
def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))

end Network

/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

section Pulse

/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)

end Pulse

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

section Correct

/-- The Boolean block with `k` ones in the specified order. -/
def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)

end Correct

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

section Routing

/-- The comparator partner of an array index in a layer with stride `2^j`. -/
def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j

@[simp] theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  Nat.xor_xor_cancel_right x (2 ^ j)

/-- A comparator partner is a valid position in the same power-of-two array. -/
theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)

end Routing

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

section Layers

variable {α : Type*}

/-- Read an aligned block of `2^k` records from the global array. -/
def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)

variable [LinearOrder α]

/-- A layer with stride `2^j`. The direction function is shared by the
positions of each block being merged. -/
def comparatorLayer (j : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (i : ℕ) : α :=
  let p := partner j i
  if i < p then lower (direction i) (x i) (x p) else upper (direction i) (x p) (x i)

/-- Strides in a phase are applied from `2^(k-1)` down to one. -/
def runStrides : ℕ → (ℕ → Bool) → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | k + 1, direction, x => runStrides k direction (comparatorLayer k direction x)

/-- Even-numbered blocks in phase `a` are ascending. -/
def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)

@[simp] theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]

/-- Execute phases one through `a`, choosing the comparator directions
from the global block numbers. -/
def runPhases : ℕ → (ℕ → α) → (ℕ → α)
  | 0, x => x
  | a + 1, x => runStrides (a + 1) (phaseDirection (a + 1)) (runPhases a x)

end Layers

/-! ## Explicit-layer API -/

variable {α : Type*} [LinearOrder α]

structure Layer (b : ℕ) where
  j : Fin b
  a : ℕ

variable {b : ℕ}

def xorBit (j : Fin b) (i : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨partner j i, partner_lt i.isLt j.isLt⟩

def Layer.minSel (l : Layer b) (i : ℕ) : Bool :=
  (i.testBit l.j == i.testBit l.a)

def advance (x : Wires b α) (l : Layer b) : Wires b α :=
  fun i =>
    let a := x i
    let b := x (xorBit l.j i)
    if l.minSel i then min a b else max a b

def firstBlock (b : ℕ) {σ : Type*} (x : ℕ → σ) : Wires b σ := fun i => x i

def strides (b a : ℕ) : (k : ℕ) → k ≤ b → List (Layer b)
  | 0, _ => []
  | k+1, h => ⟨⟨k,h⟩,a⟩ :: strides b a k (by omega)

@[simp] theorem length_strides (a k : ℕ) (h : k ≤ b) :
    (strides b a k h).length = k := by
  induction k <;> simp [strides, *]

def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Layer b)
  | 0, _ => []
  | a+1, h => phases b a (by omega) ++ strides b (a+1) (a+1) h

theorem length_phases (a : ℕ) (h : a ≤ b) :
    (phases b a h).length ≤ a ^ 2 := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases,List.length_append,length_strides]
    apply (Nat.add_le_add_right (ih (by omega)) _).trans
    rw [pow_two,pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

def layers (b : ℕ) : List (Layer b) := phases b b le_rfl

theorem length_layers (b : ℕ) : (layers b).length ≤ b ^ 2 := length_phases _ _

def logbook (x : Wires b α) (i : Fin ((layers b).length + 1)) : Wires b α :=
  ((layers b).take i).foldl advance x

@[simp] theorem logbook_first (x : Wires b α) : logbook x 0 = x := by simp [logbook]

theorem logbook_succ (x : Wires b α) (i : Fin (layers b).length) :
    logbook x i.succ = advance (logbook x i.castSucc) ((layers b).get i) := by
  simp only [logbook, Fin.val_succ, Fin.val_castSucc,
    List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
  rfl

end OAI.NumberTheory.Transcendence.Batcher
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_Compound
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

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_SpectralBooks_Fermion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/Fermion

/-! # The energy grading of integral fermionic states -/

namespace Fermion

open Finset

abbrev State := Finset ℕ

/-- Twice the fermionic energy; each occupied mode `i` costs `2*i+1`. -/
def weight (S : State) : ℕ := ∑ i ∈ S, (2*i + 1)

theorem mode_lt_weight {S : State} {i : ℕ} (hi : i ∈ S) : i < weight S := by
  have h := Finset.single_le_sum (f := fun j : ℕ ↦ 2*j+1) (fun _ _ ↦ Nat.zero_le _) hi
  unfold weight
  omega

theorem card_le_weight (S : State) : S.card ≤ weight S := by
  simpa only [weight, sum_const, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := S) (f := fun _ : ℕ ↦ 1) (g := fun j ↦ 2*j+1)
      (fun i _ ↦ by omega)

/-- The finite list of all states below an integer bound on doubled energy.
A negative bound gives the empty list. -/
def states (B : ℤ) : Finset State := ((range B.toNat).powerset).filter (fun S ↦ (weight S : ℤ) ≤ B)

@[simp] theorem mem_states {S : State} {B : ℤ} : S ∈ states B ↔ (weight S : ℤ) ≤ B := by
  simp only [states, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h i hi
  apply mem_range.mpr
  exact (mode_lt_weight hi).trans_le (by omega)

abbrev Label (H : ℕ) := ↥((states H).erase ∅)

@[simp] theorem empty_mem_states_nat (H : ℕ) : ∅ ∈ states (H : ℤ) := by
  simp [weight]

theorem label_weight_le {H : ℕ} (i : Label H) : weight i.val ≤ H := by
  have h := mem_states.mp (Finset.mem_of_mem_erase i.property)
  exact_mod_cast h

end Fermion

end

section -- Fermion/FermionFactor

/-!
# Factoring the coefficients of the integral crossing identity

The two orders of the field product factor through different energy cutoffs.
A shared index records the cardinality and doubled energy of the second block,
the multiplier monomial, and the intermediate state. This gives an explicit
cubic polynomial overhead.
-/

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

abbrev ModeMatrix := State → ℤ → State → State → ℤ

def order (w v : ℕ) := (w+v)/2 - 1

def multiplier (L a : ℕ) : ℤ := (-1)^a * (L.choose a : ℤ)

abbrev PlusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H+2*s))
abbrev MinusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H-2*s))

/-- The integral coefficient of the field supercommutator, with both sums
over their allowed intermediate energies. The multiplier vanishes for `a>L`. -/
def CoefficientIdentity (C : State → State → ℤ) (Y : ModeMatrix) : Prop :=
  ∀ (H E : ℕ) (s : ℤ) (i j : Label H) (_ : i.val.card = j.val.card)
    (α β : ↥(states (E : ℤ))),
    let L := order (weight i.val) (weight j.val)
    C i.val j.val * (if α = β then 1 else 0) =
      ∑ a : Fin (H+1), multiplier L a *
        ((∑ k : PlusStates H E s,
            Y i.val (-s-1-L+a) α.val k.val * Y j.val (s-a) k.val β.val) -
          (-1)^(i.val.card*j.val.card) * ∑ k : MinusStates H E s,
            Y j.val (s-a) α.val k.val * Y i.val (-s-1-L+a) k.val β.val)

/-- A pair of integral factorizations on the two transverse flattenings. -/
structure Factors (I A P M : Type*) where
  plusLeft : I → A → P → ℤ
  plusRight : I → A → P → ℤ
  minusLeft : I → A → M → ℤ
  minusRight : I → A → M → ℤ

def Factors.entry {I A P M : Type*} [Fintype P] [Fintype M] (F : Factors I A P M)
    (i j : I) (α β : A) : ℤ :=
  (∑ k, F.plusLeft i α k * F.plusRight j β k) +
    ∑ k, F.minusLeft i β k * F.minusRight j α k

abbrev BlockTag (H : ℕ) := Fin (H+1) × Fin (H+1)

abbrev Channel (H : ℕ) (K : Type*) := BlockTag H × (Fin (H+1) × K)

/-- Multiplying in the first label removes the unimodular pairing without
altering the size of either channel. -/
def Factors.rowMap {I A P M : Type*} [Fintype I] (F : Factors I A P M) (B : Matrix I I ℤ) :
    Factors I A P M where
  plusLeft i α k := ∑ l, B i l * F.plusLeft l α k
  plusRight := F.plusRight
  minusLeft i β k := ∑ l, B i l * F.minusLeft l β k
  minusRight := F.minusRight

end Fermion

end

end

section -- Fermion/Pascal

/-! # Pascal minors in the integral fermion pairing -/

namespace Fermion

open Matrix Finset

/-- Minor on increasing lists of occupied modes, extended by zero when the
lists have different cardinalities. -/
noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I J : Finset ℕ) : ℤ :=
  if h : J.card = I.card then
    (Matrix.of fun i j : Fin I.card ↦ f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det
  else 0

/-- Exterior minor of the lower-triangular Pascal matrix. -/
noncomputable def pascalMinor := stateMinor (fun i j ↦ (i.choose j : ℤ))

/-- Sign contributed by interleaving the fermions and differentiating the
first field of each contracted pair. -/
def pairingSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card.choose 2 + ∑ i ∈ I, i)

/-- Integral coefficient of the fully contracted fermion fields. -/
noncomputable def pairing (I J : Finset ℕ) : ℤ :=
  pairingSign I * stateMinor (fun i j ↦ ((i+j).choose i : ℤ)) I J

end Fermion

end

section -- Fermion/WickModes

/-! # Integer matrix elements of the normal-ordered fermion fields

In a normal product the first differentiated field can create on the output
state, or pass through the remaining fields and delete on the input state.
This recurrence computes every coefficient using only finite sums of integers.
-/

namespace Fermion

open Finset
open scoped BigOperators

/-- Sign for creation or deletion in the ordered basis of finite mode sets. -/
def wedgeSign (r : ℕ) (S : State) : ℤ := (-1) ^ (S.filter (· < r)).card

/-- Hasse coefficient of the negative Laurent monomial with exponent `-r-1`. -/
def negativeChoose (r j : ℕ) : ℤ := (-1) ^ j * ((r+j).choose j : ℤ)

/-- Coefficients of the normal product for an ordered list of Hasse derivatives.
The row is the output state and the column is the input state. -/
def listMode : List ℕ → ℤ → State → State → ℤ
  | [], b, α, β => if b = 0 ∧ α = β then 1 else 0
  | j :: l, b, α, β =>
      (∑ r ∈ α, (r.choose j : ℤ) * wedgeSign r α *
        listMode l (b-r+j) (α.erase r) β) +
      (-1) ^ l.length * ∑ r ∈ β, negativeChoose r j * wedgeSign r β *
        listMode l (b+r+1+j) α (β.erase r)

/-- The coefficient of `z^b` in the field indexed by the increasing mode list `I`. -/
def blockMode (I : State) := listMode (I.sort (· ≤ ·))

def listWeight (l : List ℕ) := (l.map (fun r ↦ 2*r+1)).sum

end Fermion

end

section -- Fermion/FermionCutoff

/-!
# Finite truncations of the fermionic coefficient identity

For each multiplier monomial the matrix product in one order uses an
intermediate state of doubled energy at most `E+H+2s`. The reversed order
uses at most `E+H-2s`. These estimates apply directly to the integral field
coefficients, including cutoffs below zero.
-/

namespace Fermion

open Finset Filter
open scoped BigOperators

/-- The entrywise field identity after a sufficiently large finite cutoff
on occupied modes. The threshold may depend on the specific coefficients. -/
def TruncatedIdentity : Prop :=
  ∀ (i j α β : State) (_ : i.Nonempty) (_ : i.card = j.card) (s : ℤ),
    let L := order (weight i) (weight j)
    ∀ᶠ N : ℕ in atTop,
      pairing i j * (if α = β then 1 else 0) =
        ∑ a ∈ range (L+1), multiplier L a *
          ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
            (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
              blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

end Fermion

end

section -- Fermion/WickPolynomial

/-! # Laurent polynomial entries of mixed normal products

Evaluate the first formal variable at one and the second at the Laurent indeterminate.
For fixed input and output states, a creation at the left can use only an output mode,
and a deletion at the right can use only an input mode. The resulting Laurent polynomial
does not depend on the truncation once these two states fit inside the cutoff.
-/

noncomputable section
namespace Fermion

open LaurentPolynomial

/-- A field is labeled by the choice of variable and its divided derivative order. -/
abbrev FieldLabel := Bool × ℕ

/-- The first variable is set to one, and the second is the Laurent indeterminate. -/
def fieldExponent (side : Bool) (d : ℤ) : ℤ := if side then d else 0

def creationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (r.choose f.2 : ℤ) * T (fieldExponent f.1 ((r : ℤ) - f.2))

def annihilationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (negativeChoose r f.2) * T (fieldExponent f.1 (-(r : ℤ) - 1 - f.2))

/-- The mixed two-block normal product between basis states, as a finite polynomial. -/
def mixedNormal : List FieldLabel → State → State → LaurentPolynomial ℤ
  | [], α, β => if α = β then 1 else 0
  | f :: l, α, β =>
    (∑ r ∈ α, creationCoeff f r * C (wedgeSign r α) * mixedNormal l (α.erase r) β) +
    (-1) ^ l.length * ∑ r ∈ β,
      annihilationCoeff f r * C (wedgeSign r β) * mixedNormal l α (β.erase r)

/-- The only possible Laurent exponent of a monochromatic normal product. -/
def modeDegree (l : List ℕ) (α β : State) : ℤ :=
  ((weight α : ℤ) - weight β - listWeight l) / 2

end Fermion

end

end

section -- Fermion/FermionBalanced

/-! # Energy conservation in the truncated crossing identity -/

namespace Fermion

open Finset
open scoped BigOperators

/-- The finite supercommutator entry, including its binomial multiplier. -/
noncomputable def truncatedRhs (i j α β : State) (s : ℤ) (N : ℕ) : ℤ :=
  let L := order (weight i) (weight j)
  ∑ a ∈ range (L+1), multiplier L a *
    ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
      (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
        blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_SpectralBooks_Energy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic state counts and dimensions

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- EnergyStates

/-! # Finite fermionic energy states and their partition function

Modes have energies `i + 1/2` and may each be occupied at most once. Expanding the
product over modes gives the sum of Boltzmann weights over finite states.
-/

open Finset Real

noncomputable section

/-- Energy of a state with occupied modes `s`. -/
def fermionEnergy (s : Finset ℕ) : ℝ := ∑ i ∈ s, ((i : ℝ) + 1 / 2)

/-- All the states of energy at most the real threshold `H`. -/
def fermionStates (H : ℝ) : Finset (Finset ℕ) := Fermion.states ⌊2 * H⌋

/-- The cumulative state count `D(H)` of the crossing construction. -/
def fermionCount (H : ℝ) : ℕ := (fermionStates H).card

/-- Logarithm of the partition function written as a sum over modes. -/
def fermionLogPartition (a : ℝ) : ℝ :=
  ∑' i : ℕ, Real.log (1 + Real.exp (-a * ((i : ℝ) + 1 / 2)))

end

end

section -- EnergyPartition

/-! # The free-energy limit of the fermionic partition function

The midpoint sum on modes of energy `i + 1/2` lies between the left and right sums
for a decreasing integrable profile. Their difference is its first summand.
-/

noncomputable section

section

open MeasureTheory Real Set Filter Topology

/-- Free energy contributed by a single mode at scaled energy `x`. -/
def fermionProfile (x : ℝ) : ℝ := log (1 + exp (-x))

/-- The coefficient of the reciprocal inverse temperature in the log partition function. -/
def fermionFreeEnergy : ℝ := ∫ x in Ioi (0 : ℝ), fermionProfile x

end

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_SpectralBooks_Wick
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Abstract Wick expansion, reversal and CAR

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/WickFields

/-! # Normal-ordered fields and single contractions

The creator and annihilator parts of each field take values in an associative
algebra. Commuting an annihilator through a normal product produces one term
for each removed field, with a sign determined by its position.
-/

namespace Fermion

open scoped BigOperators

variable {α k E : Type*} [CommRing k] [Ring E] [Algebra k E]

/-- Normal ordering puts the creator part of the first field on the left and
its annihilator part on the right, crossing every remaining field. -/
def normal (k : Type*) [CommRing k] [Algebra k E] (C A : α → E) : List α → E
  | [] => 1
  | f :: r => C f * normal k C A r + (-1 : k) ^ r.length • (normal k C A r * A f)

def contractions (C A : α → E) (κ : α → α → k) (x : α) (r : List α) : E :=
  ∑ j : Fin r.length, ((-1 : k) ^ j.val * κ x r[j.val]) • normal k C A (r.eraseIdx j.val)

end Fermion

end

section -- Fermion/WickOrder

/-! # Partial matchings in the product of two normal-ordered fermion words

A matching either retains the first field of the left word, or pairs it with
one remaining field of the right word and erases that field. The matched
scalar is central, and its sign counts the intervening fields.
-/

namespace Fermion

open scoped BigOperators

variable {α : Type*}

/-- Partial bipartite matchings of the positions of two words. -/
def Matching : List α → List α → Type
  | [], _ => Unit
  | _ :: l, r => Matching l r ⊕ Σ j : Fin r.length, Matching l (r.eraseIdx j.val)

instance matchingFintype : (l r : List α) → Fintype (Matching l r)
  | [], _ => inferInstanceAs (Fintype Unit)
  | _ :: l, r => by
    letI := matchingFintype l r
    letI (j : Fin r.length) := matchingFintype l (r.eraseIdx j.val)
    exact inferInstanceAs (Fintype (_ ⊕ Σ _ : Fin r.length, _))

namespace Matching

/-- All unmatched fields, in their original order across both blocks. -/
def residual : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | x :: _, _, .inl m => x :: residual m
  | _ :: _, _, .inr ⟨_, m⟩ => residual m

/-- The product of all scalar kernels, with the sign from bringing each matched
pair together in the order first-field then second-field. -/
def weight {k : Type*} [CommRing k] (κ : α → α → k) :
    {l r : List α} → Matching l r → k
  | [], _, _ => 1
  | _ :: _, _, .inl m => weight κ m
  | x :: l, r, .inr ⟨j, m⟩ =>
    ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) * weight κ m

end Matching

variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E]

/-- Evaluate each signed matching on an arbitrary function of its residual word. -/
def wickSum (κ : α → α → k) (H : List α → E) (l r : List α) : E :=
  ∑ p : Matching l r, p.weight κ • H p.residual

end Fermion

end

section -- Fermion/WickReversal

/-! # Interchanging the two blocks of a Wick matching -/

namespace Fermion.Matching

variable {α : Type*}

/-- Keep a new first field of the right block unpaired. -/
def skipCol (x : α) : {l r : List α} → Matching l r → Matching l (x :: r)
  | [], _, _ => ()
  | _ :: _, _, .inl p => .inl (skipCol x p)
  | _ :: _, _, .inr ⟨j, p⟩ => .inr ⟨j.succ, skipCol x p⟩

/-- Insert a pair joining the row at position `j` to a new right-hand field `x`. -/
def pairAt (x : α) : {l r : List α} → (j : Fin l.length) →
    Matching (l.eraseIdx j.val) r → Matching l (x :: r)
  | [], _, j, _ => Fin.elim0 j
  | _ :: _, _, ⟨0, _⟩, p => .inr ⟨0, p⟩
  | _ :: l, r, ⟨j+1, h⟩, p =>
    match (p : Matching (_ :: l.eraseIdx j) r) with
    | .inl q => .inl (pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q)
    | .inr ⟨k,q⟩ => .inr ⟨k.succ, pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q⟩

/-- The empty matching against a block of length zero. -/
def noCols : (l : List α) → Matching l []
  | [] => ()
  | _ :: l => .inl (noCols l)

/-- The same edges, with the left and right blocks exchanged. -/
def reverse : {l r : List α} → Matching l r → Matching r l
  | [], r, _ => noCols r
  | x :: _, _, .inl p => skipCol x (reverse p)
  | x :: _, _, .inr ⟨j,p⟩ => pairAt x j (reverse p)

end Fermion.Matching

end

section -- Fermion/WickResidual

/-! # Ordered unmatched fields under exchange of the two Wick blocks -/

namespace Fermion.Matching

variable {α : Type*}

/-- The fields of the left word that survive the contractions, in their original order. -/
def leftRest : {l r : List α} → Matching l r → List α
  | [], _, _ => []
  | x :: _, _, .inl p => x :: leftRest p
  | _ :: _, _, .inr ⟨_,p⟩ => leftRest p

/-- The fields of the right word that survive the contractions, in their original order. -/
def rightRest : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | _ :: _, _, .inl p => rightRest p
  | _ :: _, _, .inr ⟨_,p⟩ => rightRest p

end Fermion.Matching

end

section -- Fermion/WickReversalSign

/-! # Signs of Wick contractions under exchange of the blocks -/

namespace Fermion.Matching

variable {α k : Type*} [CommRing k]

/-- The number of contracted pairs. -/
def edges : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => edges p
  | _ :: _, _, .inr ⟨_,p⟩ => edges p + 1

@[simp] theorem edges_skipCol (x : α) {l r : List α} (p : Matching l r) :
    edges (skipCol x p) = edges p := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [skipCol, edges, ih]

@[simp] theorem edges_pairAt (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) : edges (pairAt x j p) = edges p + 1 := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · rfl
    · change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩ <;> simp [pairAt, edges, ih]

@[simp] theorem edges_noCols (l : List α) : edges (noCols l) = 0 := by
  induction l <;> simp [noCols, edges, *]

@[simp] theorem edges_reverse {l r : List α} (p : Matching l r) : edges (reverse p) = edges p := by
  induction l generalizing r with
  | nil => simp [reverse, edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [reverse, edges, ih]

@[simp] theorem weight_noCols (κ : α → α → k) (l : List α) : weight κ (noCols l) = 1 := by
  induction l <;> simp [noCols, weight, *]

end Fermion.Matching

end

section -- Fermion/WickReversalEquiv

/-! # Reversing a partial Wick matching twice -/

namespace Fermion.Matching

variable {α : Type*}

@[simp] theorem reverse_skipCol (x : α) (l r : List α) (p : Matching l r) :
    reverse (skipCol x p) = (.inl (reverse p) : Matching (x :: r) l) := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [skipCol, reverse, ih]; rfl
    · exact (congrArg (pairAt (l := x :: r) (r := l) y j.succ) (ih _ p)).trans rfl

@[simp] theorem reverse_pairAt (x : α) (l r : List α) (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    reverse (pairAt x j p) = (.inr ⟨j, reverse p⟩ : Matching (x :: r) l) := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨j, hj⟩ := j
    cases j with
    | zero => rfl
    | succ j =>
      change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩
      · simp only [pairAt, reverse, skipCol, ih]
        rfl
      · exact (congrArg (pairAt (l := x :: r) (r := l) y k.succ)
          (ih _ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ p)).trans rfl

@[simp] theorem reverse_reverse (l r : List α) (p : Matching l r) : reverse (reverse p) = p := by
  induction l generalizing r with
  | nil => exact Subsingleton.elim (α := Unit) _ _
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, reverse_skipCol, ih]; rfl
    · simp only [reverse, reverse_pairAt, ih]; rfl

/-- Interchanging blocks induces a bijection on all partial Wick matchings. -/
def reverseEquiv (l r : List α) : Matching l r ≃ Matching r l where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse l r
  right_inv := reverse_reverse r l

end Fermion.Matching

end

section -- Fermion/Fock

/-! # Finite fermion creation and annihilation matrices

The basis vectors are ordered subsets of the modes below a finite cutoff.
Inserting or erasing a mode has the sign of sorting it past the smaller occupied modes.
-/

namespace Fermion

open Finset
open scoped BigOperators

abbrev FockState (N : ℕ) := ↥((range N).powerset)

def FockState.erase {N : ℕ} (S : FockState N) (r : ℕ) : FockState N :=
  ⟨S.val.erase r, mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp S.property))⟩

def FockState.insert {N : ℕ} (S : FockState N) (r : Fin N) : FockState N :=
  ⟨Insert.insert r.val S.val, mem_powerset.mpr <|
    insert_subset (mem_range.mpr r.isLt) (mem_powerset.mp S.property)⟩

variable (K : Type*) [CommRing K] {N : ℕ}

/-- Exterior multiplication by the basis vector at mode `r`. -/
def creation (r : Fin N) : Matrix (FockState N) (FockState N) K := Matrix.of fun α β ↦
  if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0

/-- Contraction against the basis vector at mode `r`. -/
def annihilation (r : Fin N) : Matrix (FockState N) (FockState N) K := (creation K r).transpose

end Fermion

end

section -- Fermion/WickContraction

/-! # Scalar contractions between finite fermionic fields -/

namespace Fermion

/-- The scalar obtained when the annihilation part of one field crosses the
creation part of the other, with the modes truncated at `N`. -/
noncomputable def contractionPolynomial (N : ℕ) (f g : FieldLabel) : LaurentPolynomial ℤ :=
  ∑ r : Fin N, annihilationCoeff f r.val * creationCoeff g r.val

end Fermion

end

section -- Fermion/WickFinite

/-! # Finite exterior-algebra matrices for the Laurent fields -/

noncomputable section
namespace Fermion

/-- Creation part of a differentiated field with modes below `N`. -/
def creationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, creationCoeff f r.val • creation (LaurentPolynomial ℤ) r

/-- Annihilation part of a differentiated field with modes below `N`. -/
def annihilationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, annihilationCoeff f r.val • annihilation (LaurentPolynomial ℤ) r

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_SpectralBooks_Kernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/WickKernel

/-! # Integral expansions of the fermionic contraction kernel

After setting `z = 1` and `w = X`, the creation-deletion contraction
is the expansion of a power of `(1-X)⁻¹`. Forward and reversed products
expand at zero and infinity respectively. Multiplication by `1-X` is the
backward difference of their integer-indexed coefficient sequences.
-/

noncomputable section
namespace Fermion
open PowerSeries
open scoped PowerSeries

/-- Numerator from differentiating the two ends of the propagator. -/
def kernelNumerator (i j : ℕ) : ℤ := (-1)^i * ((i+j).choose i : ℤ)

/-- The forward expansion of `(1-X)^(-k)`, extended by zero at negative degrees. -/
def forwardKernel (k : ℕ) : ℤ → ℤ
  | .ofNat n => coeff n (invOneSubPow ℤ k).val
  | .negSucc _ => 0

/-- The expansion at infinity of the same rational function. -/
def reverseKernel (k : ℕ) (s : ℤ) : ℤ := (-1)^k * forwardKernel k (-s-k)

/-- On coefficient sequences this is multiplication by `1-X`. -/
def kernelDifference (f : ℤ → ℤ) (s : ℤ) := f s - f (s-1)

end Fermion

end

end

section -- Fermion/WickApproximation

/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators

def poleEmbed (rev : Bool) (k : ℕ) (P : Polynomial ℤ) : LaurentPolynomial ℤ :=
  if rev then LaurentPolynomial.C ((-1)^k) * (T (-(k:ℤ)) * invert P.toLaurent)
  else P.toLaurent

/-- Coefficientwise approximation of the order-`k` pole with numerator `c`.
The polynomial witnesses use the ordinary variable even in the reverse chart. -/
def PoleApprox (rev : Bool) (k : ℕ) (c : ℤ) (p : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∃ P : ℕ → Polynomial ℤ, (∀ N, p N = poleEmbed rev k (P N)) ∧
    ∀ n : ℕ, ∀ᶠ N in atTop, (P N).coeff n = c * forwardKernel k n

/-- A single kernel retaining precisely the first `n` nonnegative coefficients
in its chosen expansion variable. -/
def trimPole (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) : LaurentPolynomial ℤ :=
  if rev then ∑ t ∈ Finset.range n,
    LaurentPolynomial.C ((-1)^k * c * forwardKernel k (t:ℤ)) * T (-(t:ℤ)-k)
  else ∑ t ∈ Finset.range n, LaurentPolynomial.C (c * forwardKernel k (t:ℤ)) * T t

end Fermion

end

end

section -- Fermion/WickPoles

/-! # Pole orders of partial Wick contractions

A matched pair of derivative orders `i,j` contributes `i+j+1` poles.
Each unmatched field has strictly positive doubled energy, so a partial
matching of equal-size lists loses at least one pole.
-/

namespace Fermion

variable {α : Type*}

/-- Doubled energy of a list of possibly labeled differentiated fields. -/
def wordWeight (mode : α → ℕ) (l : List α) : ℕ := (l.map (fun x ↦ 2 * mode x + 1)).sum

theorem wordWeight_erase (mode : α → ℕ) (l : List α) (j : Fin l.length) :
    wordWeight mode (l.eraseIdx j.val) + (2 * mode l[j.val] + 1) = wordWeight mode l := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons x l ih =>
    cases j using Fin.cases with
    | zero => simp [wordWeight, Nat.add_comm]
    | succ k =>
      have h := ih k
      simp only [wordWeight, List.map_cons, List.sum_cons, Fin.val_succ,
        List.eraseIdx_cons_succ, List.getElem_cons_succ] at *
      omega

namespace Matching

/-- Total Laurent pole order for the pairs in a Wick matching. -/
def poleOrder (mode : α → ℕ) : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => poleOrder mode p
  | x :: _, r, .inr ⟨j, p⟩ => mode x + mode r[j.val] + 1 + poleOrder mode p

end Matching
end Fermion

end

section -- Fermion/WickClear

/-! # Clearing contraction kernels in a Laurent matrix entry

At a fixed degree, a Laurent polynomial residual uses finitely many
coefficients of the propagator. Clearing a pole of order `L` takes `L`
backward differences before this finite convolution.
-/

noncomputable section
namespace Fermion
open Filter LaurentPolynomial

/-- The coefficient action of a Laurent polynomial on a two-sided sequence. -/
def laurentAction (P : LaurentPolynomial ℤ) (f : ℤ → ℤ) (s : ℤ) : ℤ :=
  ∑ t ∈ P.coeff.support, f (s-t) * P.coeff t

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_SpectralBooks_Extraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Identity and coefficient extraction

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/WickNormalMatrix

/-! # Stabilization of normal products on finite Fock spaces -/

noncomputable section
namespace Fermion

open Finset LaurentPolynomial

/-- The increasing word of divided derivatives for a single block at one variable. -/
def fieldWord (side : Bool) (I : State) : List FieldLabel :=
  (I.sort (· ≤ ·)).map (Prod.mk side)

/-- The matrix of a normal block in the cutoff Fock space. -/
def fieldMatrix (N : ℕ) (side : Bool) (I : State) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (fieldWord side I)

end Fermion

end

end

section -- Fermion/WickDeterminant

/-! # The full contractions in the fermionic crossing identity

In a complete matching the first field must be contracted. Removing this
field and its partner is precisely the minor occurring in Laplace expansion.
The signs from moving past fields of the left block total a triangular number.
-/

namespace Fermion

open scoped BigOperators

variable {α k : Type*} [CommRing k]

/-- Scalar contribution of the Wick matchings with no unmatched fields. -/
def fullContractions (κ : α → α → k) (l r : List α) : k :=
  ∑ p : Matching l r, if p.residual.isEmpty then p.weight κ else 0

end Fermion

end

section -- Fermion/FermionLaurent

/-! # The equal-energy Laurent coefficient of the finite fermionic supercommutator -/

namespace Fermion

open Filter LaurentPolynomial

/-- The two truncated product expansions at a fixed equal-energy pair of
states. The states are held fixed while the occupied-mode cutoff goes to infinity. -/
def LaurentCrossingIdentity : Prop :=
  ∀ (i j a b : State), i.Nonempty → i.card = j.card → weight a = weight b → ∀ s : ℤ,
    ∀ᶠ N : ℕ in atTop, ∀ (α β : FockState N), α.val = a → β.val = b →
      (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
        pairing i j * (if a = b then 1 else 0)

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_Scale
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_BoundCore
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_Near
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_Clip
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DSL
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

abbrev Signals (σ : Type) := Set (σ → Bool)

/-- Available bits (constants are available free of charge). -/
def available (S : Signals σ) : Signals σ :=
  S ∪ Set.range (fun b _ => b)

/-- `Makes w S k D`: derive all bits D from S in at most k steps, combining up to
`max 4 w` bits per step. -/
inductive Makes (w : ℕ) : Signals σ → ℕ → Signals σ → Prop
  | stop {S : Signals σ} {k} {D} (h : D ⊆ available S) : Makes w S k D
  | step {S : Signals σ} {k} {D} {n : ℕ} (hn : n ≤ max 4 w)
      (A : Fin n → σ → Bool) (hA : ∀ i, A i ∈ available S) (f : (Fin n → Bool) → Bool)
      (h : Makes w (insert (fun x => f (A · x)) S) k D) : Makes w S (k+1) D

def Bit (w : ℕ) (S : Signals σ) (k : ℕ) (b : σ → Bool) : Prop := Makes w S k {b}

def Test (w : ℕ) (S : Signals σ) (k : ℕ) (P : σ → Prop) : Prop :=
  Bit w S k (fun x => decide (P x))

def Digits (w : ℕ) (S : Signals σ) (k : ℕ) (z : σ → ℤ) : Prop :=
  ∀ i, Bit w S k (fun x => (z x).testBit i)

/-- Binary presentation of a type of legal labels. -/
structure Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : Function.Injective val

attribute [instance] Codec.finite

/-- Raw bits. -/
def coords (I : Type) : Signals (I → Bool) :=
  Set.range fun i u => u i

namespace Codec

variable {β : Type} (c : Codec α)

def len : ℕ := Nat.card c.idx

/-- Encoder outputs. -/
def ofFn (x : σ → α) : Signals σ := Set.range fun i s => c.val (x s) i

def src : Signals α := c.ofFn id

/-- Cost per encoded bit of a label-valued function. -/
def Easy (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → α) : Prop :=
  ∀ i, Bit w S k (fun s => c.val (x s) i)

/-- Recognizable presentation at cost `k` and using at most `k` bits. -/
structure Fast (c : Codec α) (w k : ℕ) : Prop where
  len_le : c.len ≤ k
  test : Test w (coords c.idx) k (fun u => u ∈ Set.range c.val)

/-! ### Codecs -/

def word (I : Type) [Finite I] : Codec (I → Bool) where
  idx := I
  val := id
  inj := Function.injective_id

def bool : Codec Bool where
  idx := Unit
  val b _ := b
  inj _ _ h := congrFun h ()

def restrict (f : β → α) (hf : Function.Injective f) : Codec β where
  idx := c.idx
  val b := c.val (f b)
  inj := c.inj.comp hf

def equiv (e : β ≃ α) : Codec β :=
  c.restrict _ e.injective

def subtype (p : α → Prop) : Codec {a // p a} :=
  c.restrict _ Subtype.val_injective

def prod (d : Codec β) : Codec (α × β) where
  idx := c.idx ⊕ d.idx
  val p := Sum.elim (c.val p.1) (d.val p.2)
  inj _ _ h :=
    Prod.ext
      (c.inj (funext fun i => congrFun h (.inl i)))
      (d.inj (funext fun j => congrFun h (.inr j)))

def pi {I : Type} [Finite I] {A : I → Type} (d : ∀ i, Codec (A i)) :
    Codec (∀ i, A i) where
  idx := Σ i, (d i).idx
  val x ij := (d ij.1).val (x ij.1) ij.2
  inj _ _ h := funext fun i => (d i).inj (funext fun j => congrFun h ⟨i, j⟩)

def option : Codec (Option α) where
  idx := Unit ⊕ c.idx
  val x := Sum.elim (fun _ => x.isSome) (Option.elim x (fun _ => false) c.val)
  inj := by
    intro x y h
    have he : x.isSome = y.isSome := congrFun h (.inl ())
    cases x <;> cases y
    · rfl
    · cases he
    · cases he
    · exact congrArg some (c.inj (funext fun i => congrFun h (.inr i)))

def sum (d : Codec β) : Codec (α ⊕ β) :=
  (c.option.prod d.option).restrict
    (Sum.elim (fun x => (some x, none)) (fun x => (none, some x))) (by
      rintro (x|x) (y|y) <;> simp)

end Codec

theorem finBit_hi {m i : ℕ} (x : Fin m) (hi : Nat.clog 2 m ≤ i) :
    x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (x.isLt.trans_le ((Nat.clog_le_iff_le_pow (by decide)).mp hi))

def Codec.fin (m : ℕ) : Codec (Fin m) where
  idx := Fin (Nat.clog 2 m)
  val x i := x.val.testBit i
  inj x y h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    cases lt_or_ge i (Nat.clog 2 m) with
    | inl hi => exact congrFun h ⟨i, hi⟩
    | inr hi => rw [finBit_hi x hi, finBit_hi y hi]

def Codec.tiny (α : Type) [Finite α] : Codec α :=
  (Codec.fin (Nat.card α)).equiv (Finite.equivFin α)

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

def Codec.signed (n : ℕ) : Codec (Signed n) where
  idx := Fin (n+2)
  val z i := z.val.testBit i
  inj := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have eqm (i : ℕ) (hi : i < n+2) : x.testBit i = y.testBit i :=
      congrFun h ⟨i,hi⟩
    have hs : (x < 0) = (y < 0) := by
      have ht := eqm (n+1) (by omega)
      rw [testBit_hi hx (by omega), testBit_hi hy (by omega)] at ht
      simpa using ht
    have eq (i : ℕ) : x.testBit i = y.testBit i := by
      by_cases hi : i < n+2
      · exact eqm _ hi
      rw [testBit_hi hx (by omega), testBit_hi hy (by omega)]
      simp [hs]
    apply Subtype.ext
    change x = y
    cases x <;> cases y
    · exact congrArg _ (Nat.eq_of_testBit_eq eq)
    · rename_i x y; exact False.elim ((not_lt_of_ge (Int.natCast_nonneg x)) (hs.mpr (Int.negSucc_lt_zero _)))
    · rename_i x y; exact False.elim ((not_lt_of_ge (Int.natCast_nonneg y)) (hs.mp (Int.negSucc_lt_zero _)))
    · exact congrArg _ (Nat.eq_of_testBit_eq (fun i => by simpa [Int.testBit] using eq i))

theorem Codec.finite_dom (c : Codec α) : Finite α :=
  Finite.of_injective c.val c.inj

instance instFiniteSigned (n : ℕ) : Finite (Signed n) := (Codec.signed n).finite_dom

/-! ### Monotonicity and composition -/

variable {S D E : Signals σ} {w k : ℕ}

theorem available_sup (h : S ⊆ available D) : available S ⊆ available D := by
  rintro b (hb|hb)
  · exact h hb
  · exact .inr hb

theorem available_insert (A : Signals σ) (b : σ → Bool) :
    available (insert b A) = insert b (available A) := by
  ext
  simp only [available, Set.mem_union, Set.mem_insert_iff, or_assoc]

namespace Makes

theorem weaken (h : Makes w S k D) {w' k' : ℕ} {S' D' : Signals σ}
    (hw : w ≤ w') (hs : S ⊆ available S') (hk : k ≤ k')
    (hd : D' ⊆ D ∪ available S') : Makes w' S' k' D' := by
  induction h generalizing k' S' with
  | stop hd₀ =>
    exact .stop (hd.trans (Set.union_subset (hd₀.trans (available_sup hs)) (Set.Subset.refl _)))
  | step hn A hA f _ ih =>
    obtain _|k' := k'
    · omega
    apply step (hn.trans (max_le_max le_rfl hw)) A (fun i => available_sup hs (hA i)) f
    apply ih _ (Nat.le_of_succ_le_succ hk)
    · rw [available_insert]
      exact hd.trans (Set.union_subset_union_right _ (Set.subset_insert _ _))
    · rw [available_insert]
      exact Set.insert_subset_insert hs

theorem mono (h : Makes w S k D) {k' : ℕ} (hk : k ≤ k') : Makes w S k' D :=
  h.weaken le_rfl Set.subset_union_left hk Set.subset_union_left

theorem more (h : Makes w S k D) {S' : Signals σ} (hs : S ⊆ S') : Makes w S' k D :=
  h.weaken le_rfl (hs.trans Set.subset_union_left) le_rfl Set.subset_union_left

theorem sub (h : Makes w S k D) (he : E ⊆ D) : Makes w S k E :=
  h.weaken le_rfl Set.subset_union_left le_rfl (he.trans Set.subset_union_left)

theorem keep (h : Makes w S k D) : Makes w S k (S ∪ D) :=
  h.weaken le_rfl Set.subset_union_left le_rfl
    (Set.union_subset (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left)

theorem refl : Makes w S k S := .stop Set.subset_union_left

theorem trans {k' : ℕ} (h : Makes w S k D) (g : Makes w D k' E) : Makes w S (k + k') E := by
  induction h with
  | stop hs =>
    exact g.weaken le_rfl hs (Nat.le_add_left ..) Set.subset_union_left
  | step hn A hA f _ ih =>
    rw [Nat.succ_add]
    exact step hn A hA f (ih g)

theorem union (h : Makes w S k D) {k' : ℕ} (g : Makes w S k' E) : Makes w S (k + k') (D ∪ E) :=
  h.keep.trans (((g.more Set.subset_union_left).keep).sub
    (Set.union_subset_union_left _ Set.subset_union_right))

theorem bit (h : Makes w S k D) {b : σ → Bool} (hb : b ∈ D) : Bit w S k b :=
  h.sub (Set.singleton_subset_iff.mpr hb)

end Makes

/-! ### Monotonicity for per-bit forms

For each of `Bit`, `Test`, `Digits`, `Codec.Easy`, the same names:
`mono` in cost, `widen` in gate arity, `more` inputs, `const`, `congr`, `after`
(postcompose a derivation). -/

namespace Bit
variable {b : σ → Bool}

theorem mono (h : Bit w S k b) {k' : ℕ} (hk : k ≤ k') : Bit w S k' b :=
  Makes.mono h hk

theorem const (a : Bool) : Bit w S k (fun _ => a) :=
  Makes.stop (Set.singleton_subset_iff.mpr (.inr ⟨a, rfl⟩))

theorem congr (h : Bit w S k b) {b' : σ → Bool} (he : ∀ s, b s = b' s) :
    Bit w S k b' :=
  (funext he : b = b') ▸ h

theorem after (h : Bit w D k b) {j : ℕ} (g : Makes w S j D) : Bit w S (j+k) b :=
  g.trans h

theorem input (hb : b ∈ S) : Bit w S k b :=
  Makes.refl.bit hb

theorem coord {I : Type} (i : I) : Bit w (coords I) k (fun u => u i) :=
  input ⟨i, rfl⟩

theorem src (c : Codec α) (i : c.idx) : Bit w c.src k (fun a => c.val a i) :=
  input ⟨i, rfl⟩

end Bit

namespace Test
variable {P : σ → Prop}

theorem mono (h : Test w S k P) {k' : ℕ} (hk : k ≤ k') : Test w S k' P :=
  Bit.mono h hk

theorem const (p : Prop) : Test w S k (fun _ => p) := Bit.const _

theorem congr (h : Test w S k P) {Q : σ → Prop} (he : ∀ s, P s ↔ Q s) : Test w S k Q :=
  (funext (fun s => propext (he s)) : P = Q) ▸ h

theorem bit (h : Test w S k P) [DecidablePred P] :
    Bit w S k (fun s => decide (P s)) :=
  Bit.congr h (by intro; exact decide_eq_decide.mpr Iff.rfl)

end Test

theorem Bit.test {b : σ → Bool} (h : Bit w S k b) : Test w S k (fun s => b s = true) :=
  h.congr (by intro s; simp)

namespace Digits
variable {x : σ → ℤ}

theorem mono (h : Digits w S k x) {k' : ℕ} (hk : k ≤ k') : Digits w S k' x :=
  fun i => (h i).mono hk

theorem const (a : ℤ) : Digits w S k (fun _ => a) := fun _ => Bit.const _

end Digits

namespace Codec.Easy
variable {c : Codec α} {x : σ → α}

theorem mono (h : c.Easy w S k x) {k' : ℕ} (hk : k ≤ k') : c.Easy w S k' x :=
  fun i => (h i).mono hk

theorem const (a : α) : c.Easy w S k (fun _ => a) := fun _ => Bit.const _

end Codec.Easy

theorem Codec.Easy.id (c : Codec α) : c.Easy w c.src k id := Bit.src c

namespace Codec.Fast
variable {c : Codec α}

theorem mono (h : c.Fast w k) {k' : ℕ} (hk : k ≤ k') : c.Fast w k' :=
  ⟨h.len_le.trans hk, h.test.mono hk⟩

end Codec.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DSLLogic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: Boolean calculus

This file provides composition rules for `Bit` and `Test`, quantifiers over
a finite type (or finset), and the indexing rules (`pull`, `comp`, `extend`).
Case splits combine potentially partial witnesses (`by_cases`, `cover`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}

/-! ### Parallel derivations -/

theorem Makes.iUnion [Finite I] {D : I → Signals σ} (h : ∀ i, Makes w S k (D i)) :
    Makes w S (Nat.card I * k) (⋃ i, D i) := by
  let := Fintype.ofFinite I
  have aux (a : Finset I) : Makes w S (a.card * k) (⋃ i ∈ a, D i) := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact Makes.stop (Set.empty_subset _)
    | @insert i a hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simpa using (h i).union ih
  simpa [Nat.card_eq_fintype_card] using aux Finset.univ

theorem Makes.range [Finite I] {a : I → σ → Bool} (h : ∀ i, Bit w S k (a i)) :
    Makes w S (Nat.card I * k) (Set.range a) := by
  simpa only [Set.iUnion_singleton_eq_range] using Makes.iUnion h

theorem Codec.Easy.make {c : Codec α} {x : σ → α} (h : c.Easy w S k x) :
    Makes w S (c.len * k) (c.ofFn x) :=
  Makes.range h

theorem Makes.gateFin {D : Signals σ} (h : Makes w S k D) {n : ℕ} (hn : n ≤ max 4 w)
    (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit w S (k+1) (fun s => f (a · s)) :=
  h.trans (.step hn a (fun i => .inl (ha i)) f
    (.stop (Set.singleton_subset_iff.mpr (.inl (Set.mem_insert ..)))))

namespace Bit

variable {a b c : σ → Bool}

theorem map (h : Bit w S k a) (f : Bool → Bool) :
    Bit w S (k+1) (fun s => f (a s)) :=
  Makes.gateFin h (n:=1) (by omega) (fun _ => a) (by simp) (fun x => f (x 0))

theorem map₂ (h : Bit w S k a) (g : Bit w S l b) (f : Bool → Bool → Bool) :
    Bit w S (k+l+1) (fun s => f (a s) (b s)) :=
  (Makes.union h g).gateFin (n:=2) (by omega) ![a, b]
    (by simp [Fin.forall_fin_two]) (fun x => f (x 0) (x 1))

theorem map₃ (h : Bit w S k a) (g : Bit w S l b) (i : Bit w S m c)
    (f : Bool → Bool → Bool → Bool) :
    Bit w S (k+l+m+1) (fun s => f (a s) (b s) (c s)) :=
  ((Makes.union h g).union i).gateFin (n:=3) (by omega) ![a, b, c]
    (by simp [Fin.forall_fin_succ]) (fun x => f (x 0) (x 1) (x 2))

theorem not (h : Bit w S k a) : Bit w S (k+1) (fun s => !(a s)) := h.map _

theorem eq (h : Bit w S k a) (g : Bit w S l b) :
    Test w S (k+l+1) (fun s => a s = b s) :=
  (h.map₂ g (· == ·)).test.congr (by simp)

end Bit

namespace Test
variable {P Q : σ → Prop}

theorem map (h : Test w S k P) (f : Prop → Prop) : Test w S (k+1) (fun s => f (P s)) :=
  (h.bit.map (fun b => decide (f (b = true)))).test.congr (by simp)

theorem map₂ (h : Test w S k P) (g : Test w S l Q) (f : Prop → Prop → Prop) :
    Test w S (k+l+1) (fun s => f (P s) (Q s)) :=
  (h.bit.map₂ g.bit (fun b c => decide (f (b = true) (c = true)))).test.congr (by simp)

theorem not (h : Test w S k P) : Test w S (k+1) (fun s => ¬ P s) := h.map _

theorem and (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∧ Q s) := h.map₂ g (· ∧ ·)

theorem or (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∨ Q s) := h.map₂ g (· ∨ ·)

theorem ball (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∀ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const True : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).and (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega

theorem all [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∀ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using ball Finset.univ (fun i _ => h i)

end Test

/-! ### Change of indexing set -/

/-- Regulations for situations in `σ` reindexed along `f : τ → σ`. -/
def Signals.pull (S : Signals σ) (f : τ → σ) : Signals τ :=
  (fun b => b ∘ f) '' S

theorem Signals.pull_insert (a : σ → Bool) (f : τ → σ) :
    Signals.pull (insert a S) f = insert (a ∘ f) (S.pull f) := Set.image_insert_eq

theorem Signals.available_pull (S : Signals σ) (f : τ → σ) :
    available (S.pull f) = (available S).pull f := by
  unfold pull available
  rw [Set.image_union, ← Set.range_comp]
  rfl

theorem Signals.pull_range (a : I → σ → Bool) (f : τ → σ) :
    Signals.pull (Set.range a) f = Set.range (fun i => a i ∘ f) := by
  unfold pull
  rw [← Set.range_comp]
  rfl

theorem Codec.pull_src (c : Codec σ) (f : τ → σ) :
    c.src.pull f = c.ofFn f := Signals.pull_range ..

theorem Makes.pull {D : Signals σ} (h : Makes w S k D) (f : τ → σ) :
    Makes w (S.pull f) k (D.pull f) := by
  induction h with
  | stop hd =>
    apply stop
    rw [Signals.available_pull]
    exact Set.image_mono hd
  | step hn a ha gate _ ih =>
    rw [Signals.pull_insert] at ih
    refine step hn (fun i => a i ∘ f) ?_ gate ih
    rw [Signals.available_pull]
    exact fun i => ⟨_, ha i, rfl⟩

theorem Bit.pull {b : σ → Bool} (h : Bit w S k b) (f : τ → σ) :
    Bit w (S.pull f) k (fun t => b (f t)) :=
  (Makes.pull h f).bit ⟨b, rfl, rfl⟩

section Comp
variable {c : Codec τ} {y : σ → τ}

/-- Composition. -/
theorem Bit.comp {b : τ → Bool} (h : Bit w c.src k b) (g : c.Easy w S l y) :
    Bit w S (c.len*l + k) (fun s => b (y s)) := by
  have a := h.pull y
  rw [c.pull_src] at a
  exact a.after g.make

theorem Test.comp {P : τ → Prop} (h : Test w c.src k P) (g : c.Easy w S l y) :
    Test w S (c.len*l + k) (fun s => P (y s)) := Bit.comp h g

end Comp

section CompWord
variable [Finite I] {u : σ → I → Bool}

theorem Test.comp_word {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S l (u · i)) :
    Test w S (Nat.card I*l + k) (fun s => P (u s)) :=
  Test.comp (c := Codec.word I) h g

end CompWord

/-- Derivations on an image can be performed without a promise; some
totalization of their promised outputs is obtained. -/
theorem Makes.extend {D : Signals σ} (h : Makes w S k D) {f : σ → τ}
    {T : Signals τ} (hs : S ⊆ T.pull f) :
    ∃ E : Signals τ, Makes w T k E ∧ D ⊆ E.pull f := by
  induction h generalizing T with
  | stop hd =>
    refine ⟨_, stop (Set.Subset.refl _), hd.trans ?_⟩
    rw [← Signals.available_pull]
    exact available_sup (hs.trans Set.subset_union_left)
  | step hn a ha gate _ ih =>
    have hex (i) : a i ∈ (available T).pull f := by
      rw [← Signals.available_pull]
      exact available_sup (hs.trans Set.subset_union_left) (ha i)
    choose b hb he using hex
    rw [← funext he] at ih
    obtain ⟨E, hE, hsub⟩ :=
      ih (T := insert (fun y => gate (b · y)) T)
        (by rw [Signals.pull_insert]; exact Set.insert_subset_insert hs)
    exact ⟨E, step hn b hb gate hE, hsub⟩

theorem Bit.extend {f : τ → σ} {b : τ → Bool} (h : Bit w (S.pull f) k b) :
    ∃ a, Bit w S k a ∧ ∀ t, a (f t) = b t := by
  obtain ⟨_, hE, hsub⟩ := Makes.extend h (Set.Subset.refl _)
  obtain ⟨a, ha, he⟩ := hsub (Set.mem_singleton b)
  exact ⟨a, hE.bit ha, congrFun he⟩

theorem Test.extend {f : τ → σ} {P : τ → Prop} (h : Test w (S.pull f) k P) :
    ∃ Q, Test w S k Q ∧ ∀ t, Q (f t) ↔ P t := by
  obtain ⟨_, ha, he⟩ := h.bit.extend
  exact ⟨_, ha.test, by simp [he]⟩

theorem coords_pull_val (c : Codec α) : (coords c.idx).pull c.val = c.src :=
  Signals.pull_range ..

theorem Test.extend_src {c : Codec α} {P : α → Prop} (h : Test w c.src k P) :
    ∃ Q, Test w (coords c.idx) k Q ∧ ∀ x, Q (c.val x) ↔ P x :=
  Test.extend (by rwa [coords_pull_val])

/-! ### Decisions -/

theorem Bit.ite {P : σ → Prop} [DecidablePred P] {a b : σ → Bool}
    (h : Test w S k P) (g : Bit w S l a) (i : Bit w S m b) :
    Bit w S (k+l+m+1) (fun s => if P s then a s else b s) :=
  (h.bit.map₃ g i (fun d u v => if d then u else v)).congr (by simp)

theorem Test.ite {P : σ → Prop} [DecidablePred P] {A B : σ → Prop}
    (h : Test w S k P) (g : Test w S l A) (i : Test w S m B) :
    Test w S (k+l+m+1) (fun s => if P s then A s else B s) :=
  (Bit.ite h g.bit i.bit).test.congr (by intro s; by_cases t : P s <;> simp [t])

/-! ### Structured labels -/

namespace Codec

variable {c : Codec α} {d : Codec β} {x y : σ → α}

/-- Partial-domain test `R` over a fast codec can be enforced on arbitrary strings. -/
theorem Fast.test_exists (h : c.Fast w k) {R : α → Prop} (g : Test w c.src l R) :
    Test w (coords c.idx) (k+l+1) (fun u => ∃ a, c.val a = u ∧ R a) := by
  obtain ⟨Q,hQ,he⟩ := g.extend_src
  refine (h.test.and hQ).congr ?_
  rintro u
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    exact ⟨a,rfl,(he a).mp ha⟩
  · rintro ⟨a,rfl,ha⟩
    exact ⟨⟨a,rfl⟩,(he a).mpr ha⟩

theorem Fast.check (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S l (u · i)) :
    Test w S (c.len*l + k) (fun s => u s ∈ Set.range c.val) :=
  h.test.comp_word hu

theorem Fast.check_input (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => u s ∈ Set.range c.val) := by
  simpa using h.check u hu

@[simp] theorem len_word [Finite I] : (word I).len = Nat.card I := rfl

theorem fast_word (I : Type) [Finite I] : (word I).Fast w (Nat.card I) where
  len_le := le_rfl
  test := (Test.const True).congr (fun u => (iff_true_intro ⟨u,rfl⟩).symm)

@[simp] theorem len_bool : bool.len = 1 := by
  change Nat.card Unit = 1
  simp

theorem fast_bool : bool.Fast w 1 where
  len_le := len_bool.le
  test := (Test.const True).congr
    (fun u => (iff_true_intro ⟨u (),funext (by rintro ⟨⟩; rfl)⟩).symm)

/-! ### Repacking -/

@[simp] theorem len_restrict (f : β → α) (hf) : (c.restrict f hf).len = c.len := rfl
@[simp] theorem len_equiv (e : β ≃ α) : (c.equiv e).len = c.len := rfl
@[simp] theorem len_subtype (p : α → Prop) : (c.subtype p).len = c.len := rfl

theorem Fast.restrict (h : c.Fast w k) {f : β → α} {hf : Function.Injective f}
    (g : Test w c.src l (fun x => x ∈ Set.range f)) :
    (c.restrict f hf).Fast w (k+l+1) where
  len_le := h.len_le.trans (by omega)
  test := (h.test_exists g).congr (fun _ =>
    ⟨by rintro ⟨_,ha,⟨b,rfl⟩⟩; exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨_,hb,⟨b,rfl⟩⟩⟩)

theorem Fast.equiv (h : c.Fast w k) (e : β ≃ α) : (c.equiv e).Fast w k where
  len_le := h.len_le
  test := h.test.congr (fun _ =>
    ⟨fun ⟨a,ha⟩ => by
      obtain ⟨b,rfl⟩ := e.surjective a
      exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨e b,hb⟩⟩)

/-! ### Product -/

@[simp] theorem len_prod : (c.prod d).len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  rw [Nat.card_sum]
  rfl

theorem easy_prod_iff {z : σ → α × β} :
    (c.prod d).Easy w S k z ↔
      c.Easy w S k (fun s => (z s).1) ∧ d.Easy w S k (fun s => (z s).2) :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,
    by
      rintro ⟨h,g⟩ (i|j)
      · exact h i
      · exact g j⟩

theorem Easy.fst {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    c.Easy w S k (fun s => (z s).1) := (easy_prod_iff.mp h).1

theorem Easy.snd {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    d.Easy w S k (fun s => (z s).2) := (easy_prod_iff.mp h).2

theorem Fast.prod (h : c.Fast w k) (g : d.Fast w l) :
    (c.prod d).Fast w (k+l+1) where
  len_le := by rw [len_prod]; exact (Nat.add_le_add h.len_le g.len_le).trans (by omega)
  test := by
    apply ((h.check_input (fun u i => u (.inl i)) (fun _ => .coord _)).and
      (g.check_input (fun u j => u (.inr j)) (fun _ => .coord _))).congr
    intro u
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      refine ⟨(a,b), funext ?_⟩
      rintro (i|j)
      · exact congrFun ha i
      · exact congrFun hb j
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩

/-! ### Array -/

section Pi
variable {A : I → Type} {e : ∀ i, Codec (A i)}

@[simp] theorem len_pi [Fintype I] : (pi e).len = ∑ i, (e i).len := by
  change Nat.card (Σ i, (e i).idx) = _
  rw [Nat.card_sigma]
  rfl

variable [Finite I]

theorem easy_pi_iff {z : σ → ∀ i, A i} :
    (pi e).Easy w S k z ↔ ∀ i, (e i).Easy w S k (fun s => z s i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h ⟨i,j⟩ => h i j⟩

theorem Fast.pi (h : ∀ i, (e i).Fast w k) :
    (Codec.pi e).Fast w (Nat.card I * (k+1)) where
  len_le := by
    let := Fintype.ofFinite I
    rw [len_pi]
    calc
      _ ≤ ∑ _ : I, (k+1) := Finset.sum_le_sum fun i _ => (h i).len_le.trans (by omega)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  test := by
    apply (Test.all (fun i => (h i).check_input (fun u j => u ⟨i,j⟩)
      (fun _ => .coord _))).congr
    intro u
    constructor
    · intro ha
      choose a he using ha
      exact ⟨a, funext (fun ⟨i,j⟩ => congrFun (he i) j)⟩
    · rintro ⟨a,rfl⟩ i
      exact ⟨a i,rfl⟩

end Pi

/-! ### Option -/

@[simp] theorem len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [Nat.card_sum, len]

theorem Easy.isSome {z : σ → Option α} (h : c.option.Easy w S k z) :
    Bit w S k (fun s => (z s).isSome) := h (.inl ())

/-! ### Tagged sum -/

@[simp] theorem len_sum : (c.sum d).len = (1 + c.len) + (1 + d.len) := by
  exact (len_restrict (c := c.option.prod d.option) _ _).trans (by simp)

end Codec

/-! ### Array indexing on derived values -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DSLArithmetic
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
variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}

def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ :=
  Set.range (fun i : Fin n => fun s => (x s).testBit i)

/-- One derivation of all the low `n` bits of `x`. -/
def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ) : Prop :=
  Makes w S k (lowBits n x)

namespace Low

variable {x y : σ → ℤ}

theorem mono (h : Low w S k n x) (hk : k ≤ l) : Low w S l n x :=
  Makes.mono h hk

theorem after (h : Low w S k n x) {T : Signals σ} (g : Makes w T l S) :
    Low w T (l+k) n x :=
  Makes.trans g h

theorem congr (h : Low w S k n x) (he : ∀ s, x s = y s) : Low w S k n y :=
  (funext he : x = y) ▸ h

theorem empty : Low w S k 0 x :=
  Makes.stop (by rintro _ ⟨i,_⟩; exact i.elim0)

theorem input (hx : lowBits n x ⊆ S) : Low w S k n x :=
  Makes.stop (hx.trans Set.subset_union_left)

theorem bit (h : Low w S k n x) {i : ℕ} (hi : i < n) :
    Bit w S k (fun s => (x s).testBit i) :=
  Makes.bit h ⟨⟨i,hi⟩,rfl⟩

theorem of_bit (h : ∀ i < n, Bit w S k (fun s => (x s).testBit i)) :
    Low w S (n*k) n x := by
  simpa [Low, lowBits] using Makes.range (fun i : Fin n => h i i.isLt)

theorem cons {a : σ → Bool} (ha : Bit w S l a) (h : Low w S k n x) :
    Low w S (l+k) (n+1) (fun s => Int.bit (a s) (x s)) := by
  apply Makes.sub (Makes.union ha h)
  rintro _ ⟨⟨(_ | i),hi⟩,rfl⟩
  · left; exact Set.mem_singleton_iff.mpr (funext (fun s => Int.testBit_bit_zero ..))
  · right; exact ⟨⟨i,Nat.lt_of_succ_lt_succ hi⟩, funext (fun s => (Int.testBit_bit_succ ..).symm)⟩

theorem bodd (h : Low w S k (n+1) x) :
    Bit w S k (fun s => (x s).bodd) :=
  (h.bit (Nat.zero_lt_succ _)).congr (fun s => by
    simpa only [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2)

theorem div2 (h : Low w S k (n+1) x) :
    Low w S k n (fun s => (x s).div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ, funext (fun s => by
    simpa only [Fin.val_succ, Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2)⟩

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

theorem add_carry (h : Low w S k n x) (g : Low w S l n y)
    {a : σ → Bool} (ha : Bit w S m a) :
    Low w S (k+l+m+2*n) n (fun s => x s + y s + (a s).toNat) := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have h' : Low w T 0 (n+1) x :=
      input (Set.subset_union_left.trans Set.subset_union_left)
    have g' : Low w T 0 (n+1) y :=
      input (Set.subset_union_right.trans Set.subset_union_left)
    have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
    apply after _ ((Makes.union h g).union ha)
    exact ((cons (h'.bodd.map₃ g'.bodd ha' parity)
      (ih h'.div2 g'.div2 (h'.bodd.map₃ g'.bodd ha' carry))).congr
        (fun _ => ripple ..)).mono (by omega)

theorem lnot (h : Low w S k n x) :
    Low w S (k+n) n (fun s => (x s).lnot) := by
  have h' : Low w (lowBits n x) 0 n x := input Set.Subset.rfl
  apply after _ h
  exact (of_bit (fun _ hi => (h'.bit hi).not.congr
    (fun _ => (Int.testBit_lnot ..).symm))).mono (by omega)

theorem sub (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n) n (fun s => x s - y s) :=
  ((h.add_carry g.lnot (.const (k:=0) true)).congr
    (by intro s; cases y s <;> simp [Int.lnot] <;> omega)).mono (by omega)

end Low

/-! ### Signed arithmetic -/

namespace Digits

variable {x y : σ → ℤ}

theorem low (h : Digits w S k x) (n : ℕ) : Low w S (n*k) n x :=
  .of_bit (fun i _ => h i)

theorem of_small (h : ∀ i < n+2, Bit w S k (fun s => (x s).testBit i))
    (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  · exact h i hi
  apply (h (n+1) (by omega)).congr
  intro s
  rw [testBit_hi (hx s) (by omega), testBit_hi (hx s) (by omega)]

theorem of_low (h : Low w S k (n+2) x) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S k x :=
  of_small (fun _ => h.bit) hx

theorem sub (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) (fun s => x s - y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3)]
  exact of_low ((h.low _).sub (g.low _)) bd

theorem sign_test (h : Digits w S k x) (n : ℕ) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Test w S k (fun s => x s < 0) :=
  (h (n+1)).test.congr (fun s => by rw [testBit_hi (hx s) (by omega)]; simp)

theorem lt (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  have bd (s) : (x s - y s).natAbs ≤ 2^(n+1) :=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hx s) (hy s)).trans (by rw [pow_succ]; omega))
  exact ((h.sub g _ bd).sign_test _ bd).congr (fun _ => sub_neg)

theorem le (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  rw [Nat.add_comm k l]
  exact (g.lt h n hy hx).not.congr (fun _ => not_lt)

end Digits

namespace Codec

@[simp] theorem len_signed (n : ℕ) : (signed n).len = n+2 := by
  change Nat.card (Fin _) = _
  simp

end Codec

/-! ### Naturals -/

/-- Specialization of `Digits` to naturals. -/
def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℕ) : Prop :=
  Digits w S k (fun s => x s)

namespace NDigits

variable {x y : σ → ℕ}

theorem cast (h : NDigits w S k x) : Digits w S k (fun s => x s) := h

theorem testBit (h : NDigits w S k x) (i : ℕ) : Bit w S k (fun s => (x s).testBit i) := h i

theorem const (a : ℕ) : NDigits w S k (fun _ => a) := Digits.const _

theorem lt (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  simpa using h.cast.lt g.cast n (by simpa) (by simpa)

theorem le (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  simpa using h.cast.le g.cast n (by simpa) (by simpa)

end NDigits

/-! ### Unsigned words -/

namespace Codec

@[simp] theorem len_fin (m : ℕ) : (fin m).len = Nat.clog 2 m := by
  change Nat.card (Fin _) = _
  simp

@[simp] theorem len_tiny (α : Type) [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) :=
  len_fin _

end Codec

theorem testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) :
    (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]

theorem NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits (a s)) ↔
    ∀ i, Bit w S k (a · i) := by
  refine ⟨fun h i => (h.testBit i.val).congr (fun _ => testBit_ofBits_fin ..), fun h i => ?_⟩
  change Bit w S k (fun s => (Nat.ofBits (a s)).testBit i)
  simp only [Nat.testBit_ofBits]
  by_cases hi : i < n
  · simpa [hi] using h ⟨i,hi⟩
  · simpa [hi] using (Bit.const false : Bit w S k _)

namespace Codec

theorem ofBits_fin_val (x : Fin m) :
    Nat.ofBits (n:=Nat.clog 2 m) ((fin m).val x) = x.val :=
  (Nat.ofBits_testBit ..).trans
    (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.le_pow_clog (by decide) m)))

theorem range_fin (u : Fin (Nat.clog 2 m) → Bool) :
    u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m :=
  ⟨by rintro ⟨x,rfl⟩; rw [ofBits_fin_val]; exact x.isLt,
    fun h => ⟨⟨_,h⟩,funext (testBit_ofBits_fin u)⟩⟩

theorem fast_fin (m : ℕ) : (fin m).Fast w ((Nat.clog 2 m + 3)*3) where
  len_le := by rw [len_fin]; omega
  test := by
    have hu : NDigits w (coords (Fin (Nat.clog 2 m))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    exact (hu.lt (.const (k:=0) m) (Nat.clog 2 m)
      (fun u => (Nat.ofBits_lt_two_pow u).le)
      (fun _ => Nat.le_pow_clog (by decide) m)).congr (fun u => (range_fin u).symm)

/-! ### Signed words -/

theorem range_signed (u : Fin (n+2) → Bool) :
    u ∈ Set.range (signed n).val ↔
      Nat.ofBits u ≤ 2^n ∨ Nat.ofBits (fun i => !(u i)) < 2^n := by
  have h : (2:ℕ)^n < 2^(n+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · rintro ⟨⟨(a|a),ha⟩,rfl⟩
    · left
      change Nat.ofBits (fun i : Fin (n+2) => a.testBit i) ≤ _
      rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt ((show a ≤ 2^n from ha).trans_lt h)]
      exact ha
    · right
      have ha' : a < 2^n := ha
      change Nat.ofBits (fun i : Fin (n+2) => !!(a.testBit i)) < _
      simp only [Bool.not_not, Nat.ofBits_testBit, Nat.mod_eq_of_lt (ha'.trans h)]
      exact ha'
  · rintro (hu|hu)
    · exact ⟨⟨Nat.ofBits u,hu⟩,funext (testBit_ofBits_fin u)⟩
    · refine ⟨⟨.negSucc (Nat.ofBits (fun i => !(u i))),hu⟩, funext ?_⟩
      intro (i : Fin (n+2))
      change (!(Nat.ofBits (fun j => !(u j))).testBit i) = u i
      rw [testBit_ofBits_fin, Bool.not_not]

theorem fast_signed (n : ℕ) : (signed n).Fast w (7*n+37) where
  len_le := by rw [len_signed]; omega
  test := by
    have hu : NDigits w (coords (Fin (n+2))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    have hv : NDigits w (coords (Fin (n+2))) 1 (fun u => Nat.ofBits (fun i => !(u i))) :=
      NDigits.ofBits_iff.mpr (fun i => (Bit.coord (k:=0) i).not)
    have h : (2:ℕ)^n ≤ 2^(n+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hy := hu.le (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    have hn := hv.lt (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    exact ((hy.or hn).congr (fun u => (range_signed u).symm)).mono (by omega)

/-! ### Packing and ordering -/

variable (c : Codec α)

def pos : c.idx ≃ Fin c.len := Finite.equivFin _

def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits (fun i => c.val a (c.pos.symm i)), Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    have h :
        Nat.ofBits (fun i => c.val a (c.pos.symm i)) =
        Nat.ofBits (fun i => c.val b (c.pos.symm i)) := congrArg Fin.val e
    have h' := congrArg (Nat.testBit · (c.pos i)) h
    simpa only [testBit_ofBits_fin, Equiv.symm_apply_apply] using h'

def embedFin (hm : 2^c.len ≤ m) : α ↪ Fin m :=
  c.encNat.trans (Fin.castLEEmb hm)

abbrev order : LinearOrder α := LinearOrder.lift' c.encNat c.encNat.injective

end Codec

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DSLRealize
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
variable {S : Signals σ} {w k l m : ℕ}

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

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_Map
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Port maps

Basic API for the diagonal argument. A port map `G : Map V` is a multigraph on
`V`, with each vertex carrying four ports. Ports (`Port`) are numbered in cyclic
order 0–3 at each vertex. The datum of vertex plus port is a dart (`Dart V`).
The darts are paired by an involution `G.flip`, with the convention that a fixed
point denotes an unpaired port (stub).

All definitions here are combinatorial. Cf. the `PortGraph` API in
`OAI.LinearAlgebra.SpectralBooks`; we use fixed slots and no independent edge
type. Connectivity does not take into account the cyclic order.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

abbrev Port := Fin 4
abbrev Dart (V : Type) := V × Port

variable {I V W α β : Type}

abbrev onDart (f : V → W) (d : Dart V) : Dart W := (f d.1, d.2)

@[ext] structure Map (V : Type) where
  flip : Dart V → Dart V
  involutive : Function.Involutive flip

/-- Local environment of a vertex: its own label and the four peer labels with their ports.
Stub peers are flagged only implicitly, which works well with name-injective labels. -/
@[ext] structure Env (α : Type) where
  self : α
  nbr : Port → α × Port

def Env.map (f : α → β) (e : Env α) : Env β := ⟨f e.self, fun i => onDart f (e.nbr i)⟩

@[simp] theorem Env.self_map (f : α → β) (e : Env α) : (e.map f).self = f e.self := rfl

@[simp] theorem Env.nbr_map (f : α → β) (e : Env α) (i : Port) :
    (e.map f).nbr i = (f (e.nbr i).1, (e.nbr i).2) := rfl

def Env.equiv : Env α ≃ α × (Port → α × Port) where
  toFun e := (e.self, e.nbr)
  invFun p := ⟨p.1, p.2⟩

instance instFiniteEnv [Finite α] : Finite (Env α) := Finite.of_equiv _ Env.equiv.symm

namespace Map

variable (G : Map V)

@[simp] theorem flip_flip (d : Dart V) : G.flip (G.flip d) = d := G.involutive d

def env (L : V → α) (v : V) : Env α := ⟨L v, fun i => onDart L (G.flip (v, i))⟩

@[simp] theorem env_self (L : V → α) (v : V) : (G.env L v).self = L v := rfl

@[simp] theorem env_nbr (L : V → α) (v : V) (i : Port) :
    (G.env L v).nbr i = (L (G.flip (v, i)).1, (G.flip (v, i)).2) := rfl

def Adj (x y : V) := ∃ i, (G.flip (x, i)).1 = y

def Reach := Relation.ReflTransGen G.Adj

def Preconn := ∀ x y, G.Reach x y

theorem adj_flip (d : Dart V) : G.Adj d.1 (G.flip d).1 := ⟨d.2, rfl⟩

variable {G} {x y z : V}

theorem Adj.reach (h : G.Adj x y) : G.Reach x y := .tail .refl h

theorem reach_flip (G : Map V) (d : Dart V) : G.Reach d.1 (G.flip d).1 := (G.adj_flip d).reach

theorem Adj.symm (h : G.Adj x y) : G.Adj y x := by
  rcases h with ⟨i, rfl⟩
  simpa using G.adj_flip (G.flip (x, i))

@[refl] theorem Reach.refl (x : V) : G.Reach x x := Relation.ReflTransGen.refl

@[simp] theorem reach_refl (G : Map V) (x : V) : G.Reach x x := .refl x

theorem Reach.trans (h : G.Reach x y) (h' : G.Reach y z) : G.Reach x z :=
  Relation.ReflTransGen.trans h h'

theorem Reach.induct (h : G.Reach x y) {P : V → Prop} (base : P x)
    (step : ∀ (v : V) (i : Port), P v → P (G.flip (v, i)).1) : P y := by
  induction h with
  | refl => exact base
  | tail _ s ih =>
    rcases s with ⟨i, rfl⟩
    exact step _ i ih

theorem Reach.symm (h : G.Reach x y) : G.Reach y x :=
  h.induct (P := (G.Reach · x)) (.refl _) fun v i hv => (G.adj_flip (v, i)).symm.reach.trans hv

theorem Reach.map (h : G.Reach x y) {H : Map W} (f : V → W)
    (he : ∀ d, H.Reach (f d.1) (f (G.flip d).1)) :
    H.Reach (f x) (f y) :=
  h.induct (P := fun y => H.Reach (f x) (f y)) (.refl _) fun v i hv => hv.trans (he (v, i))

theorem Reach.const (h : G.Reach x y) (f : V → α)
    (hc : ∀ d, f d.1 = f (G.flip d).1) : f x = f y :=
  h.induct (P := fun y => f x = f y) rfl fun v i hv => hv.trans (hc (v, i))

def induce (G : Map V) (p : V → Prop) : Map (Subtype p) := by
  classical
  let f : Dart (Subtype p) → Dart (Subtype p) :=
    fun d => if h : p (G.flip (d.1, d.2)).1 then
      (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2)
    else d
  refine ⟨f, fun d => ?_⟩
  rcases d with ⟨⟨x, hx⟩, i⟩
  by_cases h : p (G.flip (x, i)).1 <;> simp [f, h, hx]

theorem induce_flip_of_pos (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2) := by
  simp [induce, h]

theorem induce_flip_of_neg (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : ¬p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = d := by
  simp [induce, h]

def Part (G : Map V) (p : V → I) : Prop :=
  ∀ i, (G.induce (p · = i)).Preconn

def rename (G : Map V) (e : V ≃ W) : Map W where
  flip d := onDart e (G.flip (e.symm d.1, d.2))
  involutive := fun d => by simp [onDart]

theorem rename_flip (G : Map V) (e : V ≃ W) (d : Dart W) :
    (G.rename e).flip d = onDart e (G.flip (e.symm d.1, d.2)) := rfl

theorem rename_flip_apply (G : Map V) (e : V ≃ W) (d : Dart V) :
    (G.rename e).flip (e d.1, d.2) = onDart e (G.flip d) := by simp [rename_flip]

theorem Preconn.rename (h : G.Preconn) (e : V ≃ W) : (G.rename e).Preconn := by
  intro x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  apply (h x y).map e
  intro d
  simpa [rename_flip, onDart] using (G.rename e).reach_flip (e d.1, d.2)

end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_Disk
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

abbrev Plane := ℚ × ℚ

def wedge (x y : Plane) : ℚ := x.1 * y.2 - x.2 * y.1

/-- Twice the signed area, starting from the origin. -/
def area : List Plane → ℚ
  | [] => 0
  | p :: l => area l + wedge p l.sum

def vertexArea (u : Dart V → Plane) (v : V) : ℚ :=
  area [u (v,0), u (v,1), u (v,2), u (v,3)]

def totalArea (u : Dart V → Plane) : ℚ := ∑ᶠ v, vertexArea u v

/-- Flow with given exposed darts (elsewhere, stubs have zero). -/
structure Flow {A : Type} [AddCommGroup A]
    (G : Map V) (boundary : List (Dart V)) (u : Dart V → A) : Prop where
  sum (v : V) : ∑ p, u (v,p) = 0
  neg (d : Dart V) (hd : d ∉ boundary) : u (G.flip d) = - u d

/-- Disk identity (used with boundary a duplicate-free list of stubs). -/
def Disk (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ u : Dart V → Plane, G.Flow boundary u → totalArea u = area (boundary.map u)

/-- Ability to lift boundary flows as if in a disk, to use when replacing a patch. -/
def OpenLift (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ l : List Plane, l.length = boundary.length → l.sum = 0 →
    ∃ u, G.Flow boundary u ∧ boundary.map u = l ∧ totalArea u = area l

/-- Closed port map of limited genus (at most k linear constraints
suffice to test that a flow pairs trivially with everything). -/
def Limited (G : Map V) (k : ℕ) : Prop :=
  ∃ test : (Dart V → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ u : Dart V → Plane,
    G.Flow [] u → test (fun d => (u d).1) = 0 → totalArea u = 0

/-- A connected disk with numbered terminals, using port zero at each. -/
structure Panel (G : Map V) {b : ℕ} (terminal : V → Option (Fin b)) : Prop where
  preconn : G.Preconn
  each (i : Fin b) : ∃! v, terminal v = some i
  stub (v : V) : terminal v ≠ none → G.flip (v,0) = (v,0)
  disk_of (r : Fin b → V) (hr : ∀ i, terminal (r i) = some i) :
    G.Disk (List.ofFn fun i => (r i,0))

namespace Panel

variable {G : Map V} {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal)

def root (i : Fin b) : V := (h.each i).exists.choose

theorem terminal_root (i : Fin b) : terminal (h.root i) = some i :=
  (h.each i).exists.choose_spec

theorem eq_root {v : V} {i : Fin b} (hv : terminal v = some i) : v = h.root i :=
  (h.each i).unique hv (h.terminal_root i)

theorem root_injective : Function.Injective h.root :=
  fun i j e => Option.some.inj (by rw [← h.terminal_root, ← h.terminal_root, e])

@[simp] theorem flip_root (i : Fin b) : G.flip (h.root i,0) = (h.root i,0) :=
  h.stub _ (by simp [h.terminal_root])

theorem disk : G.Disk (List.ofFn fun i => (h.root i,0)) :=
  h.disk_of _ h.terminal_root

end Panel

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DiskBasic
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

section Area

variable (x y z : Plane)

@[simp] theorem wedge_zero : wedge x 0 = 0 := by simp [wedge]
@[simp] theorem zero_wedge : wedge 0 x = 0 := by simp [wedge]
@[simp] theorem wedge_self : wedge x x = 0 := by simp [wedge, mul_comm]
@[simp] theorem wedge_neg : wedge x (-y) = -wedge x y := by simp [wedge] <;> ring
@[simp] theorem neg_wedge : wedge (-x) y = -wedge x y := by simp [wedge] <;> ring
theorem wedge_flip : wedge y x = -wedge x y := by unfold wedge; ring
theorem wedge_add : wedge x (y + z) = wedge x y + wedge x z := by simp [wedge] <;> ring
theorem add_wedge : wedge (x + y) z = wedge x z + wedge y z := by simp [wedge] <;> ring

variable (a b : List Plane)

@[simp] theorem area_nil : area [] = 0 := rfl
theorem area_cons : area (x::a) = area a + wedge x a.sum := rfl
@[simp] theorem area_singleton : area [x] = 0 := by simp [area_cons]
@[simp] theorem area_cons_zero : area (0::a) = area a := by simp [area_cons]

theorem area_append :
    area (a ++ b) = area a + area b + wedge a.sum b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.cons_append, area_cons, ih, List.sum_append, wedge_add,
      List.sum_cons, add_wedge]
    ring


theorem area_append_closed (h : a.sum + b.sum = 0) :
    area (a ++ b) = area a + area b := by
  rw [area_append]
  simp [eq_neg_of_add_eq_zero_left h]

@[simp] theorem area_reverse : area a.reverse = -area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.reverse_cons, area_append, ih, area_singleton, area_cons,
      List.sum_reverse, List.sum_singleton, wedge_flip]
    ring

theorem sum_map_neg : (a.map (-·)).sum = -a.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]

@[simp] theorem area_map_neg : area (a.map (-·)) = area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, area_cons, ih, area_cons, sum_map_neg]
    simp

@[simp] theorem area_append_zero : area (a ++ 0::b) = area (a ++ b) := by
  simp [area_append]

@[simp] theorem area_concat_zero : area (a ++ [0]) = area a := by simp [area_append]

@[simp] theorem area_replicate_zero (n : ℕ) : area (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

end Area

/-! ## Flow identities -/

section Flow

variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}

variable [IsAddTorsionFree A]

theorem Flow.zero (h : G.Flow b u) (d : Dart V) (hd : d ∉ b) (hs : G.flip d = d) :
    u d = 0 :=
  neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)

theorem sum_internal_zero [DecidableEq V] [Fintype V]
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    ∑ d ∈ b.toFinsetᶜ, u d = 0 := by
  refine Finset.sum_involution (fun d _ => G.flip d) ?_ ?_ ?_ (fun _ _ => G.flip_flip _)
  · intro d hd
    rw [hn d (by simpa using hd), add_neg_cancel]
  · intro d hd ne eq
    exact ne (neg_eq_self.mp (by simpa [eq] using (hn d (by simpa using hd)).symm))
  · simp only [Finset.mem_compl, List.mem_toFinset]
    intro d hd hm
    exact hd (by rwa [← G.flip_flip d, hs _ hm])


theorem sum_boundary_eq [Fintype V] (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    (b.map u).sum = ∑ v : V, ∑ p, u (v,p) := by
  classical
  rw [← Fintype.sum_prod_type, ← Finset.sum_add_sum_compl b.toFinset,
    sum_internal_zero hs hn, add_zero, List.sum_toFinset _ hb]

theorem Flow.boundary_sum [Finite V] (h : G.Flow b u) (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d) :
    (b.map u).sum = 0 := by
  let := Fintype.ofFinite V
  simp [sum_boundary_eq hb hs h.neg, h.sum]

end Flow

/-! ## Change of names -/

section Rename

variable {V W : Type} {G : Map V} {b : List (Dart V)} (e : V ≃ W)

theorem totalArea_eq [Fintype V] (u : Dart V → Plane) :
    totalArea u = ∑ v, vertexArea u v :=
  finsum_eq_sum_of_fintype _

theorem totalArea_comp (u : Dart W → Plane) :
    totalArea (u ∘ onDart e) = totalArea u :=
  finsum_comp_equiv e (f := vertexArea u)

theorem flow_rename_iff {A : Type} [AddCommGroup A] (u : Dart W → A) :
    (G.rename e).Flow (b.map (onDart e)) u ↔ G.Flow b (u ∘ onDart e) := by
  have hinj : Function.Injective (onDart e) :=
    fun _ _ h => by simpa [onDart] using congrArg (onDart e.symm) h
  constructor
  · intro h
    refine ⟨fun v => h.sum (e v), ?_⟩
    rintro ⟨v,p⟩ hd
    simp only [Function.comp_apply]
    rw [← rename_flip_apply]
    exact h.neg _ (mt (List.mem_map_of_injective hinj).mp hd)
  · intro h
    constructor
    · intro w
      obtain ⟨v,rfl⟩ := e.surjective w
      exact h.sum v
    · rintro ⟨w,p⟩ hd
      obtain ⟨v,rfl⟩ := e.surjective w
      rw [G.rename_flip_apply e (v,p)]
      exact h.neg (v,p) (fun hm => hd (List.mem_map_of_mem hm))

theorem Disk.rename (h : G.Disk b) : (G.rename e).Disk (b.map (onDart e)) := by
  intro u hu
  rw [← totalArea_comp e, List.map_map]
  exact h _ ((flow_rename_iff e u).mp hu)

theorem Panel.rename {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : (G.rename e).Panel (terminal ∘ e.symm) := by
  refine ⟨h.preconn.rename e, fun i => ⟨e (h.root i), ?_, ?_⟩, ?_, ?_⟩
  · simpa using h.terminal_root i
  · intro w hw
    rw [← h.eq_root hw, e.apply_symm_apply]
  · intro w hw
    rw [rename_flip]
    simp [onDart, h.stub (e.symm w) hw]
  · intro r hr
    have := (h.disk_of (e.symm ∘ r) hr).rename e
    simpa [List.map_ofFn, Function.comp_def, onDart] using this

end Rename

/-! ## Join

Given a family of maps with marked stubs, and a wiring of those stubs (an
involution of the combined stub set, again with fixed points allowed), join
the maps to a single map by connecting as indicated. -/

section Join

variable {I : Type} {V B : I → Type}
    (G : (i : I) → Map (V i))
    (stub : (i : I) → B i → Dart (V i))
    (hinj : ∀ i, Function.Injective (stub i))
    (hfix : ∀ i s, (G i).flip (stub i s) = stub i s)
    (φ : Sigma B → Sigma B)
    (hinv : Function.Involutive φ)

abbrev embedDart (i : I) : Dart (V i) → Dart (Sigma V) :=
  onDart (Sigma.mk i)

def embedStub (s : Sigma B) : Dart (Sigma V) :=
  embedDart s.1 (stub s.1 s.2)

def joinFlip (d : Dart (Sigma V)) : Dart (Sigma V) := by
  classical
  exact if h : (d.1.2,d.2) ∈ Set.range (stub d.1.1) then
    embedStub stub (φ ⟨d.1.1,h.choose⟩)
  else
    embedDart d.1.1 ((G d.1.1).flip (d.1.2,d.2))

include hinj in
theorem joinFlip_stub (s : Sigma B) :
    joinFlip G stub φ (embedStub stub s) = embedStub stub (φ s) := by
  classical
  have h := Set.mem_range_self (f := stub s.1) s.2
  unfold joinFlip
  split
  · change embedStub stub (φ ⟨s.1,h.choose⟩) = _
    rw [hinj _ h.choose_spec]
  · exact False.elim (by rename_i he; exact he h)

theorem joinFlip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) :=
  dite_eq_right hd

theorem dart_cases {P : Dart (Sigma V) → Prop}
    (h : ∀ i d, P (embedDart i d)) : ∀ d, P d :=
  fun d => h d.1.1 (d.1.2,d.2)

theorem stub_cases {P : Dart (Sigma V) → Prop}
    (hs : ∀ s, P (embedStub stub s))
    (ho : ∀ i d, d ∉ Set.range (stub i) → P (embedDart i d)) : ∀ d, P d :=
  dart_cases fun i d => by
    by_cases hd : d ∈ Set.range (stub i)
    · obtain ⟨s,rfl⟩ := hd
      exact hs ⟨i,s⟩
    · exact ho i d hd

def join : Map (Sigma V) where
  flip := joinFlip G stub φ
  involutive := by
    refine stub_cases stub ?_ ?_
    · intro s
      rw [joinFlip_stub G stub hinj, joinFlip_stub G stub hinj, hinv]
    · intro i d hd
      have he : (G i).flip d ∉ Set.range (stub i) := by
        rintro ⟨s,e⟩
        exact hd ⟨s, (G i).involutive.injective ((hfix i s).trans e)⟩
      rw [joinFlip_other _ _ _ _ _ hd, joinFlip_other _ _ _ _ _ he, flip_flip]

local notation "J" => join G stub hinj hfix φ hinv

theorem join_flip_stub (s : Sigma B) :
    (J).flip (embedStub stub s) = embedStub stub (φ s) :=
  joinFlip_stub G stub hinj φ s

theorem join_flip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    (J).flip (embedDart i d) = embedDart i ((G i).flip d) :=
  joinFlip_other G stub φ i d hd

theorem join_inner (i : I) {x y : V i} (h : (G i).Reach x y) : (J).Reach ⟨i,x⟩ ⟨i,y⟩ := by
  refine h.map _ ?_
  intro d
  by_cases hd : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := hd
    rw [hfix i s]
  · have := (J).reach_flip (embedDart i d)
    rw [join_flip_other _ _ _ _ _ _ _ _ hd] at this
    exact this

def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i,s⟩).1 = j

theorem join_reach_iff (conn : ∀ i, (G i).Preconn) (x y : Sigma V) :
    (J).Reach x y ↔ WiringReach φ x.1 y.1 := by
  constructor
  · have step : ∀ d, WiringReach φ d.1.1 ((J).flip d).1.1 := by
      refine stub_cases stub ?_ ?_
      · intro s
        rw [join_flip_stub]
        exact .tail .refl ⟨s.2,rfl⟩
      · intro i d hd
        rw [join_flip_other _ _ _ _ _ _ _ _ hd]
        exact .refl
    intro h
    exact h.induct (P := fun y => WiringReach φ x.1 y.1) .refl
      fun v p ih => Relation.ReflTransGen.trans ih (step (v,p))
  · obtain ⟨j,y⟩ := y
    change WiringReach φ x.1 j → _
    intro h
    induction h with
    | refl =>
      exact join_inner _ _ _ _ _ _ x.1 (conn x.1 x.2 y)
    | @tail i j _ e ih =>
      obtain ⟨s,rfl⟩ := e
      have k := (J).reach_flip (embedStub stub ⟨i,s⟩)
      rw [join_flip_stub] at k
      exact ((ih _).trans k).trans (join_inner _ _ _ _ _ _ _ (conn _ _ _))

theorem join_preconn_iff [∀ i, Nonempty (V i)] (conn : ∀ i, (G i).Preconn) :
    (J).Preconn ↔ ∀ i j, WiringReach φ i j :=
  ⟨fun h i j =>
    (join_reach_iff _ _ _ _ _ _ conn _ _).mp
      (h ⟨i,Classical.ofNonempty⟩ ⟨j,Classical.ofNonempty⟩),
   fun h x y => (join_reach_iff _ _ _ _ _ _ conn x y).mpr (h _ _)⟩

theorem totalArea_sigma [Fintype I] [∀ i, Finite (V i)]
    (u : Dart (Sigma V) → Plane) :
    totalArea u = ∑ i, totalArea (u ∘ embedDart i) := by
  let : ∀ i, Fintype (V i) := fun _ => Fintype.ofFinite _
  simp only [totalArea_eq]
  exact Fintype.sum_sigma _

end Join

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_GrammarSocket
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soup calculus for the tensor-network diagonal

We work with multisets ("soups") of local records with sockets. A soup
balances if the multiset of sockets is invariant under swap; this is
an additive constraint. A soup can be replayed by arranging its records
on a port graph respecting matches. In our applications, local certificates
imply injective sockets in every such arrangement.

This file gives:

* a presentation calculus via `Multiset.tab`, for working with multisets
  as families up to unique or nonunique reindexing;
* the equivalence of balancing and realizability;
* local environments as sockets.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

abbrev Socket (K : Type*) := K × K

variable {K K' X : Type*} {V W : Type}

/-- Swap-invariance of a multiset of sockets. -/
def InBal (s : Multiset (Socket K)) : Prop := s.map Prod.swap = s

/-- Read socket marking from records. -/
abbrev onPorts (sock : X → Port → K) (f : V → X) (d : Dart V) : K :=
  sock (f d.1) d.2

/-- Realization of the sockets by a graph. -/
def Map.Match (G : Map V) (s : Dart V → Socket K) : Prop :=
  ∀ d, s (G.flip d) = (s d).swap

@[simp] theorem inBal_zero : InBal (0 : Multiset (Socket K)) := rfl

theorem InBal.map {s : Multiset (Socket K)} (hs : InBal s)
    (f : Socket K → Socket K') (hf : ∀ k, f (Prod.swap k) = (f k).swap) :
    InBal (s.map f) := by
  have : Prod.swap ∘ f = f ∘ Prod.swap := funext fun k => (hf k).symm
  rw [InBal, Multiset.map_map, this, ← Multiset.map_map, hs]

theorem inBal_map {s : Multiset (Socket K)}
    (f : Socket K → Socket K') (hf : ∀ k, f (Prod.swap k) = (f k).swap)
    (hi : Function.Injective f) :
    InBal (s.map f) ↔ InBal s := by
  refine ⟨fun h => ?_, fun h => h.map f hf⟩
  have : Prod.swap ∘ f = f ∘ Prod.swap := funext fun k => (hf k).symm
  rw [InBal, Multiset.map_map, this, ← Multiset.map_map] at h
  exact Multiset.map_injective hi h

theorem InBal.filter {s : Multiset (Socket K)} (hs : InBal s)
    (p : Socket K → Prop) [DecidablePred p] (hp : ∀ k, p k.swap ↔ p k) :
    InBal (s.filter p) := by
  rw [InBal]
  symm
  calc s.filter p
    _ = (s.map Prod.swap).filter p := by rw [hs]
    _ = _ := by
      rw [Multiset.filter_map]
      exact congrArg _ (Multiset.filter_congr (p := p ∘ Prod.swap) (q := p) (fun k _ => hp k))

theorem inBal_count [DecidableEq K] {s : Multiset (Socket K)} :
    InBal s ↔ ∀ k, s.count k.swap = s.count k := by
  rw [InBal, Multiset.ext]
  have H (k : Socket K) := Multiset.count_map_eq_count' Prod.swap s Prod.swap_injective k.swap
  simp only [Prod.swap_swap] at H
  simp_rw [H]

theorem Map.Match.unique {s : Dart V → Socket K} {G H : Map V}
    (hG : G.Match s) (hH : H.Match s) (hi : Function.Injective s) : G = H := by
  ext d : 2
  exact hi ((hG d).trans (hH d).symm)

theorem Map.Match.rename {s : Dart V → Socket K} {G : Map V}
    (h : G.Match s) (e : V ≃ W) :
    (G.rename e).Match (s ∘ onDart e.symm) := by
  intro d
  simpa [Map.rename_flip, onDart] using h (onDart e.symm d)

variable {A : Type}

/-- Read-only overlap of local environments. -/
def Env.sock (e : Env A) (i : Port) : Socket (Dart A) := ((e.self,i), e.nbr i)

/-- Realizing environment sockets is the same as faithfully reporting peer labels. -/
theorem Map.match_env {G : Map V} {e : V → Env A} :
    G.Match (onPorts Env.sock e) ↔ ∀ v, e v = G.env (fun u => (e u).self) v := by
  constructor
  · intro h v
    apply Env.ext
    · rfl
    exact funext fun i => congrArg Prod.fst (h (v,i)).symm
  · intro h d
    dsimp only [onPorts]
    conv_lhs => rw [h]
    conv_rhs => rw [h d.1]
    simp [Env.sock]

theorem Map.match_env_of (G : Map V) (f : V → A) :
    G.Match (onPorts Env.sock (G.env f)) :=
  match_env.mpr fun _ => rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_GrammarKnit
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PatchCrossing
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PatchLocal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local rules and open partition functions

A rule per vertex and port matching by the map specify a summation.
Each vertex chooses one of finitely many states, which determines
its weight in the product, as well as its messages. Across each edge
the two message pairs must match, in opposite order.

An open map has certain designated stubs called legs. Its partition
function depends on the messages there. On stubs not designated, the
message must match itself.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Single-vertex rule. -/
structure LocalRule where
  state : Type
  [finite : Finite state]
  msg : state → Port → ℕ × ℕ
  wt : state → ℤ

attribute [instance] LocalRule.finite

/-- States encodable in `w` bits, payloads of at most `w` bits in each
direction, weights in {-1,0,1}. -/
structure LocalRule.Small (r : LocalRule) (w : ℕ) : Prop where
  card : Nat.card r.state ≤ 2^w
  fst (s : r.state) (p : Port) : (r.msg s p).1 < 2^w
  snd (s : r.state) (p : Port) : (r.msg s p).2 < 2^w
  wt (s : r.state) : |r.wt s| ≤ 1

variable {V I : Type}

def LocalRule.messages (r : V → LocalRule) (s : ∀ v, (r v).state) (d : Dart V) : ℕ × ℕ :=
  (r d.1).msg (s d.1) d.2

namespace Map

variable (G : Map V) (r : V → LocalRule) (leg : I → Dart V) (x : I → ℕ × ℕ)

structure Matched (m : Dart V → ℕ × ℕ) : Prop where
  flip (d : Dart V) (hd : d ∉ Set.range leg) : m (G.flip d) = (m d).swap
  leg (i : I) : m (leg i) = x i

open Classical in
/-- Open partition function on a finite map with designated legs. -/
def partition : ℤ :=
  ∑ᶠ s : ∀ v, (r v).state,
    if G.Matched leg x (LocalRule.messages r s) then ∏ᶠ v, (r v).wt (s v)
    else 0

end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PatchSpec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Patch rule

Every bounded-size patch with an arbitrary order on its designated legs
can be replaced by a short signed sum of disk patches of size linear
in the number of legs, with dyadic factors.

Ordinarily the replacement respects a narrow width cap; exceptionally,
at the edges of the exponent window, greater widths are permitted.
Unlike `CrossingRule`, `PatchRule` asks for exact equality. This is
convenient when composing many replacements.

This is a modular variant of the patch theorem in OpenAI,
*Exponential approximate stabilizer rank and Pauli tests for product
states*.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Patch

/-- Replacement summand with `s` legs. -/
structure Piece (s : ℕ) where
  n : ℕ
  size : n ≤ 3*s
  G : Map (Fin n)
  rule : Fin n → LocalRule
  leg : Fin s → Dart (Fin n)
  inj : Function.Injective leg
  fixed (i : Fin s) : G.flip (leg i) = leg i
  preconn : G.Preconn
  disk : G.Disk (List.ofFn leg)
  e : ℤ

namespace Piece

variable {s : ℕ}

/-- Integer-valued partition function, without the factor of `2^e`. -/
def eval (t : Piece s) : (Fin s → ℕ × ℕ) → ℤ :=
  t.G.partition t.rule t.leg

structure Bounds (t : Piece s) (K M L H w : ℕ) : Prop where
  lower : -(L:ℤ)*w ≤ t.e
  upper : t.e ≤ ((H:ℤ)+M)*w
  wide (v : Fin t.n) : (t.rule v).Small (1000*(K+1)*w)
  narrow : (-(L:ℤ)+M)*w < t.e → t.e < H*w → ∀ v, (t.rule v).Small (1000*w)

end Piece

/-- All patches of size ≤ K and width w expand within given budgets. -/
def CanExpand (K M L H w : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (_ : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (_ : ∀ v, (r v).Small w)
    {s : ℕ} (_ : 0 < s)
    (leg : Fin s → Dart V)
    (_ : Function.Injective leg)
    (_ : ∀ i, G.flip (leg i) = leg i),
    ∃ (c : ℕ) (t : Fin c → Piece s),
      c ≤ 2^(2*w) ∧
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x : Fin s → ℕ × ℕ, (G.partition r leg x : ℝ) =
        ∑ i, (2 : ℝ) ^ (t i).e * (t i).eval x

end Patch

def PatchRule : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, 0 < M ∧
    ∀ L H : ℕ, 2*M < L → 2*M < H →
      ∀ᶠ w in Filter.atTop, Patch.CanExpand K M L H w

/-- Assembly node supplying the patch rule from the crossing rule. -/
def CrossingImpliesPatch : Prop :=
  CrossingRule → PatchRule

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DSLGrid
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DSLLift
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_fin _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_signed _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_tiny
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

namespace Codec

variable {c : Codec α} {d : Codec β} {f : α → β} {p q : ℕ}

/-! ### Wiring into a larger word -/

variable {I : Type}

/-- Zero-padded wiring. -/
def patch (c : Codec α) (e : c.idx ↪ I) (x : α) : I → Bool :=
  Function.extend e (c.val x) (fun _ => false)

def intoFin (c : Codec α) {n : ℕ} (h : c.len ≤ n) : c.idx ↪ Fin n :=
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)

end Codec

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

variable {S D : Signals σ} {q : ℕ}

abbrev Script (k q : ℕ) := Fin k → Fin q → Bool

/-- Augment the input columns (bits, viewed as repeated words) with helper columns. -/
def view (c : Codec σ) (x : σ) (y : Script k q) : c.idx ⊕ Fin k → Fin q → Bool :=
  Sum.elim (fun i _ => c.val x i) y

/-! ### Short-address challenges -/

section

open Codec

abbrev scriptCodec (k q : ℕ) : Codec (Script k q) := pi fun _ => word _

def count (c : Codec σ) (k : ℕ) := Nat.card ((c.idx ⊕ Fin k) × (c.idx ⊕ Fin k))

theorem count_eq (c : Codec σ) (k : ℕ) : count c k = (c.len + k) ^ 2 := by
  simp [count, Nat.card_prod, Nat.card_sum, len, pow_two]

def width (c : Codec σ) (k q : ℕ) := Nat.clog 2 (count c k) + (q + q)

def pair (c : Codec σ) (k : ℕ) :
    Fin (count c k) ≃ (c.idx ⊕ Fin k) × (c.idx ⊕ Fin k) :=
  (Finite.equivFin _).symm

abbrev queryCodec (c : Codec σ) (k q : ℕ) :=
  (fin (count c k)).prod ((word (Fin q)).prod (word (Fin q)))

theorem len_query (c : Codec σ) (k q : ℕ) : (queryCodec c k q).len = width c k q := by
  have e (m) : (fin m).len = Nat.clog 2 m := Nat.card_fin _
  simp [queryCodec, e, width]

variable {c : Codec σ} {n : ℕ}

/-- The tests: one short-address request per pair of columns. -/
@[no_expose] def request (hn : width c k q ≤ n) (x : σ) (y : Script k q)
    (i : Fin (count c k)) : Fin n → Bool :=
  (queryCodec c k q).patch ((queryCodec c k q).intoFin ((len_query ..).le.trans hn))
    (i, view c x y (pair c k i).1, view c x y (pair c k i).2)

end
end JointPairs
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_Soup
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DiskCable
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

variable {a : ℕ} {V : s.pid → Type}
    {G : (p : s.pid) → Map (V p)}
    {terminal : (p : s.pid) → V p → Option (Fin (a + s.L*s.n))}
    (hp : ∀ p, (G p).Panel (terminal p))

def cableStub (p : s.pid) (ij : Fin s.L × Fin s.n) : Dart (V p) :=
  ((hp p).root (s.cableTerm a ij.1 ij.2),0)

theorem cableStub_injective (p : s.pid) : Function.Injective (s.cableStub hp p) :=
  fun _ _ e => s.cableTerm_injective a ((hp p).root_injective (congrArg Prod.fst e))

def joinCables : Map (Sigma V) :=
  Map.join G (s.cableStub hp) (s.cableStub_injective hp) (fun p _ => (hp p).flip_root _)
    s.cableFlip s.cableFlip_involutive


/-! A block of vectors summed over the entire width of a cable contributes
one linear test (on the horizontal component of the flow). With those
tests zero, the area decouples into contributions from the individual
cables, which cancel between the two ends. -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

theorem area_aux (x y c : Fin (n+1) → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn fun i => (x i, y i)) +
      (2*c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ)
      (fun i => hc i.succ)
    have hs : c (Fin.succ 0) - c 0 = x 0 := hc 0
    simp only [comp_apply] at ht
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    simp only [wedge, Prod.fst_sum, Prod.snd_sum]
    linear_combination ht - 2 * (∑ i, y (Fin.succ i)) * hs

theorem area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn fun i => (x i, y i)) = ∑ i, (2*c i + x i) * y i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  have := area_aux x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc)
  simpa [hy] using this

end Prefix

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

def single {α : Type} (a : α) (i : α) : ℚ :=
  if i = a then 1 else 0

theorem sum_single_port (d : Dart V) (v : V) :
    ∑ p, single d (v,p) = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [single, h]

theorem dot_single {α : Type} [Fintype α] (a : α) (w : α → ℚ) :
    ∑ i, w i * single a i = w a := by simp [single]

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

theorem range_single [NeZero b] (v : V) : ∃ z, n.B z = single v := by
  refine (n.conn (n.t 0).1 v).induct (P := fun w => ∃ z, n.B z = single w) ⟨_, n.B_endSpike _⟩ ?_
  rintro w p ⟨z,hz⟩
  exact ⟨z - n.spike (w,p), by rw [map_sub, hz, B_spike]; simp⟩

theorem B_surjective [Fintype V] [NeZero b] : Surjective n.B := by
  choose z hz using n.range_single
  intro f
  refine ⟨∑ v, f v • z v, ?_⟩
  ext
  simp [map_sum, hz, single]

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

theorem boundarySum {y : Dart V → ℚ} (hy : n.g.Flow n.boundary y) :
    ∑ i, y (n.t i) = 0 := by
  simpa [boundary, List.map_ofFn, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem

theorem outerFormula [NeZero b] (x y : Dart V → ℚ) (z : Fin b → ℚ)
    (hz : ∀ i, z (i+1) - z i = x (n.t i))
    (hy : n.g.Flow n.boundary y) :
    area (n.boundary.map fun d => (x d,y d)) = ∑ i, (2*z i + x (n.t i))*y (n.t i) := by
  rw [boundary, List.map_ofFn]
  exact area_formula _ _ _ hz (n.boundarySum hy)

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

theorem exact_discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ)
    (h : ∀ y, n.B y = 0 → n.discrepancy a w y = 0) :
    ∃ s : V → ℚ, (∀ i, a (n.t i) - w i = s (n.t i).1) ∧
      (∀ d, a d - a (n.g.flip d) = s d.1 - s (n.g.flip d).1) := by
  have k (y z : n.A) (e : n.B y = n.B z) :
      n.discrepancy a w y = n.discrepancy a w z := by
    rw [← sub_eq_zero, ← map_sub]; exact h _ (by simp [e])
  choose u hu using n.range_single
  refine ⟨fun v => n.discrepancy a w (u v), ?_, ?_⟩
  · intro i
    rw [← n.discrepancy_endSpike]; apply k
    rw [B_endSpike, hu]
  · intro d
    rw [← n.discrepancy_spike, ← map_sub]; apply k
    rw [B_spike, map_sub, hu, hu]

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

theorem surj_iff {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module ℚ U] [Module ℚ W] [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (f : U →ₗ[ℚ] W × ℚ) (hi : Injective f) :
    Surjective f ↔ finrank ℚ U = finrank ℚ W + 1 := by
  rw [← finrank_self ℚ, ← finrank_prod]
  exact ⟨fun h => (LinearEquiv.ofBijective f ⟨hi,h⟩).finrank_eq,
   fun h => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩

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

theorem finrank_restrict [Fintype V] (S : Submodule ℚ (Dart V → ℚ)) (P : Dart V → Prop)
    (h : Bijective (fun c : S => fun d : Subtype P => c.val d.val)) :
    finrank ℚ S = Nat.card (Subtype P) := by
  let f : S →ₗ[ℚ] (Subtype P → ℚ) := {
    toFun := fun c d => c.val d.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  rw [(LinearEquiv.ofBijective f h).finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorSpec
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A local certificate of small cuts: interface

A map is sparse up to `k` when simple minors have O(vertices + k) arcs.
If vertices have distinct bounded integer names we can partition them into
connected blocks such that, for a chosen shrink parameter `a`, across-block
darts are at most `(vertices + K * k) / a` and blocks have size at most `K`.
Importantly, this partition has a local certificate, i.e. is a function of
additional labels uniquely determined by radius-one tests. Label bits are
polylogarithmic in name space and shrink parameter; `K` polynomial in the
latter. A coarse version of this statement is `HasSeparator` below.

This will play the role of the genus-`g` canonically certified partition
in § "A uniquely certified surface separator" of *Exponential Approximate
Stabilizer Rank and Pauli Tests for Product States*, applicable both at the
bounded-patch scale and the intermediate (cutting-across-slabs) scale.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

namespace Map

variable {I V : Type}

open Classical in
/-- Arcs of a simple cluster graph on clusters in `s`. -/
def arcs (G : Map V) (p : V → I) (s : Finset I) : Finset (I × I) :=
  (s ×ˢ s).filter fun z => z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2

@[simp] theorem mem_arcs (G : Map V) (p : V → I) (s : Finset I) (z : I × I) :
    z ∈ G.arcs p s ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧
      ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2 := by
  simp [arcs, and_assoc]

def Sparse (G : Map V) (k : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] (p : V → I), G.Part p → ∀ s,
    (G.arcs p s).card ≤ 200 * (s.card + k)

def cross (G : Map V) (p : V → I) : ℕ :=
  Nat.card {d : Dart V // p d.1 ≠ p (G.flip d).1}

end Map

/-- The separator specification. -/
structure Cut {V I : Type} (G : Map V) (name key : V → I) (a K : ℕ) : Prop where
  part : G.Part key
  leader : ∀ v, ∃ w, key w = key v ∧ name w = key v
  small : ∀ i, Nat.card {v // key v = i} ≤ K
  bound : ∀ k, G.Sparse k → a * G.cross key ≤ Nat.card V + K * k

structure SepScheme (M a K : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  test : Env (Fin M × alphabet) → Prop
  key : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun v => (n v, c v)) v)
  cut {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n)
    (c : V → alphabet) (hc : ∀ v, test (G.env (fun v => (n v, c v)) v)) :
    Cut G n (fun v => key (c v)) a K

attribute [instance] SepScheme.finite


/-- Bounded-scale statement. -/
class HasSeparator : Prop where
  scheme (a : ℕ) : ∃ K e : ℕ, 0 < K ∧ ∀ M, ∃ S : SepScheme M a K,
    Nat.card S.alphabet ≤ (M + 2)^e

/-! ## Related local certificates -/

/-- Certifies connectivity and assigns unique names. -/
structure NameScheme (M : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+2)^10
  test : Env alphabet → Bool → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn) :
    ∃! c, ∀ v, test (G.env c v) (root v)
  sound {V : Type} [Finite V] (G : Map V) (root : V → Bool) (hr : ∃! v, root v = true)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) :
    G.Preconn ∧ Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) (v : V) :
    ∃ w, root w = true

attribute [instance] NameScheme.finite

/-- Provides every vertex the total of local contributions. -/
structure SumScheme (M B : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+B+2)^10
  test : Env alphabet → Bool → ℕ → Prop
  total : alphabet → ℕ

  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn)
    (wt : V → ℕ) (hw : ∀ v, wt v ≤ B) :
    ∃! c, ∀ v, test (G.env c v) (root v) (wt v)
  sound {V : Type} [Fintype V] (G : Map V) (root : V → Bool)
    (hr : ∃! v, root v = true) (wt : V → ℕ)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v) (wt v)) (v : V) :
    total (c v) = ∑ u, wt u

attribute [instance] SumScheme.finite

class HasNames : Prop where
  names (M : ℕ) : Nonempty (NameScheme M)
  sums (M B : ℕ) : Nonempty (SumScheme M B)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DiskSpec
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

class HasOpenLift : Prop where
  order {V : Type} [Finite V] (G : Map V) (conn : G.Preconn)
      (S : Dart V → Prop) (fixed : ∀ d, S d → G.flip d = d) :
    ∃ (k : ℕ) (stub : Fin k → Dart V), Function.Injective stub ∧
      (∀ d, d ∈ Set.range stub ↔ S d) ∧ G.OpenLift (List.ofFn stub)

class SparseGenus : Prop where
  sparse {V : Type} [Finite V] {G : Map V} {k : ℕ} :
    G.Limited k → G.Sparse k

structure PanelCert (M b : ℕ) [NeZero b] where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+b+2)^1000
  test : Env (Option (Fin b) × alphabet) → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hm : Nat.card V ≤ M) (h : G.Panel terminal) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun x => (terminal x,c x)) v)
  sound {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hr : ∃! v, terminal v = some 0)
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) :
    G.Panel terminal ∧ Function.Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) (v : V) :
    ∃ w, terminal w = some 0

attribute [instance] PanelCert.finite

class HasPanelCert : Prop where
  scheme (M b : ℕ) [NeZero b] : Nonempty (PanelCert M b)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

def mark (t : Option (Fin b)) (p : Port) := if p = 0 then t else none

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

def CountEq (r : Runs (Dart V) (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1

end Criterion

def count (P : Port → Prop) := Nat.card (Subtype P)

theorem count_le (P : Port → Prop) : count P ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p := P))

theorem sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun p => P (v,p)) = Nat.card (Subtype P) := by
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]

abbrev Tags (M b : ℕ) := Port → Runs.Label (8*M) b
abbrev Data (M b : ℕ) := Option (Fin b) × Fin M × Tags M b

def code (d : Dart (Data M b)) := key d.1.2.1 d.1.1 d.2

def nextLabel (e : Env (Data M b)) (p : Port) :=
  (e.nbr p).1.2.2 ((e.nbr p).2+1)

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

def root (t : Option (Fin b)) := decide (t = some 0)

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

omit [Fintype V] in
theorem root_unique : ∃! v, (root ∘ t) v = true := by simpa [root] using hr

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

end Proof

end PanelChecker

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DiskRouting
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
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type} {G : Map V}

/-- Bundle two scalar flows. -/
abbrev pair {α : Type} (x y : α → ℚ) (a : α) : Plane := (x a,y a)

structure Routing (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree (x : Dart V → ℚ) (d : Dart V) (hd : d ∈ l) : route x d = x d

  flow (x : Dart V → ℚ) (hb : (l.map x).sum = 0) : G.Flow l (route x)
  area_eq (x y : Dart V → ℚ) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))


namespace Route

abbrev Endo (V : Type) := (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)

/-- A partial merger of vertices on `s`. The boundary list `l` still
includes both darts of any internal edges not used for merging. -/
structure Partial (G : Map V) (s : Finset V) (l : List (Dart V)) (R : Endo V) : Prop where
  nodup : l.Nodup
  inside (d) : d ∈ l → d.1 ∈ s
  used (d : Dart V) : d.1 ∈ s → d ∉ l → (G.flip d).1 ∈ s ∧ G.flip d ≠ d
  agree (x) (d : Dart V) : d.1 ∉ s ∨ d ∈ l → R x d = x d
  neg (x) (d) : x (G.flip d) = - x d → R x (G.flip d) = - R x d
  sum (x) : (l.map x).sum = 0 → ∀ v ∈ s, ∑ p, R x (v,p) = 0
  areas (x y) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    ∑ v ∈ s, vertexArea (pair (R x) (R y)) v = area (l.map (pair x y))


end Route

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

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

def LowRank [Fintype I] (l : I → List I) (k : ℕ) : Prop :=
  ∃ r : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ (x y : I → I → ℚ),
    Skew x → Skew y → Balanced l x → Balanced l y → r x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0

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
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DiskWindow
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution in panels

Choose disjoint connected windows in a panel and list the cut darts of
each window in an order satisfying the `Map.OpenLift` property (availability
of such an order is dealt with elsewhere). We show the map resulting from
replacing such windows by disks with corresponding boundary again satisfies
the disk identity. We work with a named family of windows and fixed wiring.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

structure Window (b k : ℕ) where
  V : Type
  finite : Finite V
  nonempty : Nonempty V
  G : Map V
  conn : G.Preconn
  stub : Fin k → Dart V
  inj : Function.Injective stub
  fixed (s : Fin k) : G.flip (stub s) = stub s
  terminal : V → Option (Fin b)
  term_fixed (v : V) (h : terminal v ≠ none) : G.flip (v,0) = (v,0)
  sep (v : V) (h : terminal v ≠ none) : (v,0) ∉ Set.range stub

namespace Window
open Map

attribute [instance] finite nonempty

variable {b : ℕ}

section
variable {k : ℕ}

inductive Subs (old : Window b k) : Window b k → Prop
  | refl : Subs old old
  | replace (newW : Window b k)
      (emptyOld : ∀ v, old.terminal v = none)
      (emptyNew : ∀ v, newW.terminal v = none)
      (lift : old.G.OpenLift (List.ofFn old.stub))
      (disk : newW.G.Disk (List.ofFn newW.stub)) : Subs old newW


structure Admissible (W : Window b k) (x : Fin b → Plane)
    (u : Dart W.V → Plane) : Prop where
  sum (v : W.V) : ∑ p, u (v,p) = 0
  neg (d : Dart W.V) (hd : d ∉ Set.range W.stub)
      (hn : d.2 = 0 → W.terminal d.1 = none) : u (W.G.flip d) = -u d
  val (v : W.V) (t : Fin b) (ht : W.terminal v = some t) : u (v,0) = x t

theorem admissible_iff {W : Window b k} (h : ∀ v, W.terminal v = none)
    {x : Fin b → Plane} {u : Dart W.V → Plane} :
    W.Admissible x u ↔ W.G.Flow (List.ofFn W.stub) u := by
  refine ⟨fun hu => ⟨hu.sum, fun d hd => hu.neg d ?_ (fun _ => h _)⟩, ?_⟩
  · simpa using hd
  · intro hu
    refine ⟨hu.sum, fun d hd _ => hu.neg d ?_, ?_⟩
    · simpa using hd
    · simp [h]


theorem Subs.pull {old newW : Window b k} (h : Subs old newW)
    {x : Fin b → Plane} {u : Dart newW.V → Plane} (hu : newW.Admissible x u) :
    ∃ u', old.Admissible x u' ∧
      (∀ s, u' (old.stub s) = u (newW.stub s)) ∧ totalArea u' = totalArea u := by
  cases h with
  | refl => exact ⟨_, hu, fun _ => rfl, rfl⟩
  | replace _ h₁ h₂ lift disk =>
    have h := (admissible_iff h₂).mp hu
    rw [disk _ h]
    have hs := h.boundary_sum (List.nodup_ofFn.mpr newW.inj) (by simp [newW.fixed])
    obtain ⟨v, hv, he, ha⟩ := lift _ (by simp) hs
    refine ⟨v, (admissible_iff h₁).mpr hv, ?_, ha⟩
    rw [List.map_ofFn, List.map_ofFn] at he
    exact congrFun (List.ofFn_injective he)

theorem Subs.exists_iff {old newW : Window b k} (h : Subs old newW) (t : Fin b) :
    (∃ v, newW.terminal v = some t) ↔ (∃ v, old.terminal v = some t) := by
  cases h with
  | refl => rfl
  | replace _ h₁ h₂ => simp [h₁, h₂]

theorem Subs.unique {old newW : Window b k} (h : Subs old newW) {t : Fin b}
    (ht : ∀ v w, old.terminal v = some t → old.terminal w = some t → v = w) :
    ∀ v w, newW.terminal v = some t → newW.terminal w = some t → v = w := by
  cases h with
  | refl => exact ht
  | replace _ _ h₂ => simp [h₂]

end


variable {I : Type} {k : I → ℕ}
    (W : ∀ i, Window b (k i))
    (φ : (Σ i, Fin (k i)) → (Σ i, Fin (k i))) (hinv : Function.Involutive φ)

def glue : Map (Σ i, (W i).V) :=
  Map.join (fun i => (W i).G) (fun i => (W i).stub)
    (fun i => (W i).inj) (fun i => (W i).fixed) φ hinv

def terminals (v : Σ i, (W i).V) : Option (Fin b) :=
  (W v.1).terminal v.2

abbrev embedStub := Map.embedStub fun i => (W i).stub

theorem flip_stub (s : Σ i, Fin (k i)) :
    (glue W φ hinv).flip (embedStub W s) = embedStub W (φ s) :=
  Map.join_flip_stub ..

theorem flip_other (i : I) (d : Dart (W i).V) (hd : d ∉ Set.range (W i).stub) :
    (glue W φ hinv).flip (embedDart i d) = embedDart i ((W i).G.flip d) :=
  Map.join_flip_other _ _ _ _ _ _ _ _ hd

theorem flip_term (v : Σ i, (W i).V) (hv : terminals W v ≠ none) :
    (glue W φ hinv).flip (v,0) = (v,0) := by
  obtain ⟨i,v⟩ := v
  exact (flip_other W φ hinv i _ ((W i).sep v hv)).trans (by rw [(W i).term_fixed v hv])

theorem glue_preconn_iff :
    (glue W φ hinv).Preconn ↔ ∀ i j, WiringReach φ i j :=
  Map.join_preconn_iff _ _ _ _ _ _ (fun i => (W i).conn)

theorem flow_iff (r : Fin b → Σ i, (W i).V)
    (each : ∀ t, ∃! v, terminals W v = some t) (hr : ∀ t, terminals W (r t) = some t)
    (u : Dart (Σ i, (W i).V) → Plane) (x : Fin b → Plane) :
    ((glue W φ hinv).Flow (List.ofFn fun t => (r t, 0)) u ∧
      (fun t => u (r t,0)) = x) ↔
    ((∀ i, (W i).Admissible x (u ∘ embedDart (V := fun i => (W i).V) i)) ∧
      ∀ s, u (embedStub W (φ s)) = -u (embedStub W s)) := by
  have not_mem (i : I) (d : Dart (W i).V) :
      embedDart i d ∉ List.ofFn (fun t => (r t,0)) ↔
        (d.2 = 0 → (W i).terminal d.1 = none) := by
    rw [List.mem_ofFn]
    obtain ⟨v,p⟩ := d
    constructor
    · rintro h rfl
      cases he : (W i).terminal v with
      | none => rfl
      | some t =>
        have : r t = ⟨i,v⟩ := (each t).unique (hr t) he
        exact (h ⟨t, by rw [this]⟩).elim
    · rintro h ⟨t,he⟩
      have hp : p = 0 := congrArg Prod.snd he.symm
      have hv : r t = ⟨i,v⟩ := congrArg Prod.fst he
      have := hr t
      rw [hv, terminals, h hp] at this
      cases this
  constructor

  · rintro ⟨hu,rfl⟩
    constructor
    · intro i
      refine ⟨fun v => hu.sum ⟨i,v⟩, ?_, ?_⟩
      · intro d hd hn
        rw [Function.comp_apply, ← flip_other W φ hinv i d hd]
        exact hu.neg _ ((not_mem i d).mpr hn)
      · intro v t ht
        have : r t = ⟨i,v⟩ := (each t).unique (hr t) ht
        rw [this]
        rfl
    · rintro ⟨i,s⟩
      rw [← flip_stub W φ hinv]
      refine hu.neg _ ((not_mem i ((W i).stub s)).mpr fun hp => ?_)
      by_contra h
      exact (W i).sep _ h ⟨s, Prod.ext rfl hp⟩
  · rintro ⟨h,k1⟩
    refine ⟨⟨fun v => (h v.1).sum v.2, ?_⟩, funext fun t => (h _).val _ t (hr t)⟩
    refine Map.stub_cases (fun i => (W i).stub) ?_ ?_
    · intro s _
      rw [flip_stub]
      exact k1 s
    · intro i d hd hm
      rw [flip_other W φ hinv i d hd]
      exact (h i).neg _ hd ((not_mem i d).mp hm)

variable {W φ hinv}

/-- Simultaneously replacing windows preserves the panel condition. -/
theorem glue_subs [Finite I] {W' : ∀ i, Window b (k i)}
    (h : ∀ i, (W i).Subs (W' i))
    (hp : (glue W φ hinv).Panel (terminals W)) :
    (glue W' φ hinv).Panel (terminals W') := by
  have each (t : Fin b) : ∃! v, terminals W' v = some t := by
    obtain ⟨⟨i,v⟩,hv,hu⟩ := hp.each t
    obtain ⟨w, hw⟩ := ((h i).exists_iff t).mpr ⟨v,hv⟩
    refine ⟨⟨i,w⟩, hw, ?_⟩
    rintro ⟨j,y⟩ hy
    obtain ⟨x,hx⟩ := ((h j).exists_iff t).mp ⟨y,hy⟩
    have e : j = i := congrArg Sigma.fst (hu ⟨j,x⟩ hx)
    subst j
    congr 1
    exact (h i).unique (fun a b ha hb => by
      simpa using ((hu ⟨i,a⟩ ha).trans (hu ⟨i,b⟩ hb).symm)) y w hy hw
  refine ⟨(glue_preconn_iff ..).mpr ((glue_preconn_iff ..).mp hp.preconn),
    each, flip_term W' φ hinv, ?_⟩
  intro r hr u hu
  let x (t : Fin b) := u (r t,0)
  obtain ⟨hlocal, hwire⟩ := (flow_iff W' φ hinv r each hr u x).mp ⟨hu,rfl⟩
  choose v hadm hstub harea using fun i => (h i).pull (hlocal i)

  let u' (d : Dart (Σ i, (W i).V)) := v d.1.1 (d.1.2,d.2)
  have same (s : Σ i, Fin (k i)) : u' (embedStub W s) = u (embedStub W' s) := hstub s.1 s.2
  obtain ⟨hu', hx⟩ := (flow_iff W φ hinv hp.root hp.each hp.terminal_root u' x).mpr
    ⟨hadm, by simpa only [same] using hwire⟩
  calc
    totalArea u = totalArea u' := by
      let := Fintype.ofFinite I
      rw [totalArea_sigma, totalArea_sigma]
      exact Finset.sum_congr rfl (fun i _ => (harea i).symm)
    _ = _ := by
      rw [hp.disk u' hu', List.map_ofFn, List.map_ofFn, Function.comp_def, hx]
      rfl

end Window
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_GrammarProject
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_GrammarZipper
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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
open Map (embedDart)

/-- Type of stubs, given family of window arities. -/
abbrev Stubs (k : I → ℕ) := (i : I) × Fin (k i)

variable (w : ∀ i, Window b (k i))

/-- Vertices of a family of windows. -/
abbrev Vert := (i : I) × (w i).V
abbrev inc (i : I) : Dart (w i).V → Dart (Vert w) :=
  embedDart (V := fun i => (w i).V) i

end Window

namespace Grammar.Zipper

open Window

variable {T : Type} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)

abbrev Key (K : Type) := Dart (Vert w) ⊕ K

/-- Leader of a window. -/
def leader (t : T) : Vert w := ⟨t,Classical.ofNonempty⟩

open Classical in
/-- Regroup whole windows. -/
def pack (m : Multiset (Vert w)) : Multiset T :=
  (m.filter (fun r => leader w r.1 = r)).map Sigma.fst

section
open Classical

theorem count_pack (m : Multiset (Vert w)) (t : T) :
    (pack w m).count t = m.count (leader w t) := by
  induction m using Multiset.induction_on with
  | empty => simp [pack]
  | cons r m ih =>
    rw [pack, Multiset.filter_cons]
    split
    · rename_i h
      have he : leader w t = r ↔ t = r.1 :=
        ⟨fun e => congrArg Sigma.fst e, fun e => by rw [e, h]⟩
      simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.count_cons, he, ← ih]
      rfl
    · have he : leader w t ≠ r := by rintro rfl; contradiction
      rwa [zero_add, Multiset.count_cons_of_ne he]

end

/-! ### Presenting a family -/

end Grammar.Zipper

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_GrammarReset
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_GrammarExpand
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

def CanPatch (w : ℕ) := Patch.CanExpand p.K p.M p.L p.H (patchBits w)

/-! ## Updating local invariants -/

/-- Enough charge headroom on the old side to cleanly state the update. -/
def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w

/-! ## Joint use of local bounds -/

end Params

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_GrammarStep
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SoupFast
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_equiv _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_option _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_pi _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_prod _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_restrict _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_subtype _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_sum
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

namespace Codec

variable {C : Type} {σ : Type}

/--
A sparse charge-vector expression, with fixed arity. `dst` and `amount`
use a per-coordinate, per-bit cost as usual. `I` is a parameter so when
needed we can normalize it (see `Emits.pad`).
-/
structure Emissions (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) (I : Type) [Fintype I] where
  dst : I → σ → C
  amount : I → σ → ℤ
  dst_easy : ∀ i, c.Easy w S k (dst i)
  amount_easy : ∀ i, Digits w S k (amount i)
  small : ∀ i x, (amount i x).natAbs ≤ 2 ^ k
  spec : ∀ x, charge x = ∑ i, postAt (dst i x) (amount i x)

/-- Can emit sparse charges at cost budget `k`. -/
def Emits (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ k ∧
    Nonempty (c.Emissions w S k charge I)

end Codec

namespace Soup

variable {s : Scale}

/-- pid and its associated input bit. -/
def inputCodec (s : Scale) : Codec (s.pid × Bool) :=
  (Codec.word (Fin s.L)).prod Codec.bool

/-- Local description of a Soup. -/
structure FastData (A : Soup s) (w k : ℕ) where
  row : Codec A.Row
  key : Codec A.Key
  coord : Codec A.Coord
  row_fast : row.Fast w k
  key_fast : key.Fast w k
  coord_fast : coord.Fast w k
  key_easy : key.Easy w row.src k A.key
  threshold_easy : Bit w coord.src k A.threshold
  weight_easy : Digits w row.src k A.weight
  exp_small : ∀ r, (A.exp r).natAbs ≤ 2 ^ k
  exp_easy : Digits w row.src k A.exp
  charge_emits : coord.Emits w row.src k A.charge
  ext_emits : coord.Emits w (inputCodec s).src k (fun p => A.extCharge p.1 p.2)

def Fast (A : Soup s) (w k : ℕ) : Prop := Nonempty (A.FastData w k)

def FastA (A : Soup s) : Prop := A.Fast (s.B 1000) (s.B (10^200))

def FastB (A : Soup s) : Prop := A.Fast (s.B 30000) (s.B (10^600))

end Soup

/--
At all sufficiently large scales, any Soup meeting the phase-A
volume, key-sparsity and local complexity requirements can be
simultaneously approximated (mod 2) at every input by one meeting
the phase-B requirements.
-/
def PhaseB : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ A : Soup s, A.SmallA → A.FastA →
      ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x)

/-! ## Emission calculus -/

namespace Codec

variable {σ C : Type} {c : Codec C} {S : Signals σ}
  {w k : ℕ} {q : σ → C → ℤ}


namespace Emissions

variable {I : Type} [Fintype I]

/-- Increasing cost budget. -/
def mono (r : c.Emissions w S k q I) {k'} (h : k ≤ k') :
    c.Emissions w S k' q I where
  dst := r.dst
  amount := r.amount
  dst_easy i := (r.dst_easy i).mono h
  amount_easy i := (r.amount_easy i).mono h
  small i x := (r.small i x).trans (Nat.pow_le_pow_right (by decide) h)
  spec := r.spec

/-- Empty activity on arbitrary index set (if there is a destination). -/
def idle (a : C) : c.Emissions w S k (fun _ => 0) I where
  dst _ _ := a
  amount _ _ := 0
  dst_easy _ := .const _
  amount_easy _ := .const _
  small _ _ := Nat.zero_le _
  spec _ := by simp

/-- Concatenate emissions without changing the per-slot cost. -/
def add (r : c.Emissions w S k q I)
    {J : Type} [Fintype J] {q'} (r' : c.Emissions w S k q' J) :
    c.Emissions w S k (fun x => q x + q' x) (I ⊕ J) where
  dst := Sum.elim r.dst r'.dst
  amount := Sum.elim r.amount r'.amount
  dst_easy
    | .inl i => r.dst_easy i
    | .inr j => r'.dst_easy j
  amount_easy
    | .inl i => r.amount_easy i
    | .inr j => r'.amount_easy j
  small
    | .inl i => r.small i
    | .inr j => r'.small j
  spec x := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (r.spec x) (r'.spec x)

def reindex (r : c.Emissions w S k q I) {J : Type} [Fintype J] (e : J ≃ I) :
    c.Emissions w S k q J where
  dst j := r.dst (e j)
  amount j := r.amount (e j)
  dst_easy j := r.dst_easy (e j)
  amount_easy j := r.amount_easy (e j)
  small j := r.small (e j)
  spec x := (r.spec x).trans
    (e.sum_comp (fun i => postAt (r.dst i x) (r.amount i x))).symm

end Emissions

namespace Emits

/-- Uniform arity (add amount-zero slots if necessary). -/
theorem pad [Nonempty C] (h : c.Emits w S k q) :
    Nonempty (c.Emissions w S k q (Fin k)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  let e : Fin k ≃ I ⊕ Fin (k - Fintype.card I) :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hI])
  let r' := (r.add (Emissions.idle (Classical.ofNonempty (α := C)))).reindex e
  simpa using Nonempty.intro r'

end Emits
end Codec

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_Host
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
open Codec
variable (s : Scale)

/-- Information supplied to a local tensor in addition to incident cables. -/
abbrev Header := s.pid × Bool × s.Pin

abbrev Invoc := s.Header × s.Cables

abbrev pidCodec : Codec s.pid := word _
abbrev pinCodec : Codec s.Pin := fin _
abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
abbrev cablesCodec : Codec s.Cables := pi (fun _ => word _)
abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec

end Scale

namespace Host

variable {s : Scale}

/-- Uncurried. -/
def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c

/-- Local tensors are simple deterministic bounded signed tables. -/
structure Fast (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits (s.B 50) s.invocCodec.src (s.B (10^1200)) F.run

end Host

/-- Diagonalizing host specification. -/
def HostDiagonal : Prop :=
  ∀ s : Scale, ∃ F : Host s, F.Fast ∧
    ∀ S : Soup s, S.SmallB → S.FastB → ∃ x, F.val x = 1 + S.val x

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_HostNetwork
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

open Codec Batcher
variable {s : Scale} {α : Type} {b h : ℕ}

/-! ## Layout -/

abbrev Pos (b : ℕ) := Fin (2 ^ b)

abbrev Block (h : ℕ) (α : Type) := Pos h → α

abbrev blockCodec (h : ℕ) (c : Codec α) : Codec (Block h α) :=
  pi fun _ => c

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

theorem xorBit_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]

def slot (s : Scale) (h : ℕ) : (s.pid × Pos h) ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)

def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))

variable {σ : Type} {w k : ℕ} {S : Signals σ}

abbrev Dir (s : Scale) := Option (Fin s.L)

/-- Direction `none` looks at own processor. -/
def look (p : s.pid) : Dir s → s.pid := fun d => Option.elim d p (s.neighbor p)

abbrev star (x : s.pid → α) (p : s.pid) : Dir s → α := x ∘ look p

def partnerIndex (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some ⟨j.val-h, by omega⟩, i)

theorem fast_pi_fin {c : Codec α} (n : ℕ) (h : c.Fast w k) :
    (pi (fun _ : Fin n => c)).Fast w (n * (k+1)) := by
  simpa only [Nat.card_fin] using Fast.pi (fun _ : Fin n => h)

/-! ## Networks -/

structure Net (b : ℕ) (α : Type) where
  depth : ℕ
  dir : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block b α → Fin (depth+1) → Block b α
  zero (x) : run x 0 = x
  succ (x) (t : Fin depth) (i : Pos b) :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (xorBit (dir t) i))

namespace Net

def output (N : Net b α) (x : Block b α) : Block b α :=
  N.run x (Fin.last _)

variable (N : Net (s.L+h) α)

abbrev Trace := Fin (N.depth+1) → Block h α

abbrev traceCodec (c : Codec α) : Codec N.Trace :=
  pi (fun _ => blockCodec h c)

/-- The mathematically correct trace. -/
def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t i => N.run (flatten s h x) t (slot s h (p, i))

/-- Owner `p` starts with block `x`. `v` is a neighborhood of traces. -/
def Check (p : s.pid) (x : Block h α) (v : Dir s → N.Trace) : Prop :=
  (∀ i, v none 0 i = x i) ∧
    ∀ (t : Fin N.depth) (i : Pos h),
      let a := partnerIndex s h (N.dir t) i
      v none t.succ i =
        N.upd t (slot s h (p, i)) (v none t.castSucc i) (v a.1 t.castSucc a.2)

def last (v : N.Trace) : Block h α := v (Fin.last _)

/-! ### Verification costs

With accessor costs bounded by `k` and update result bit costs bounded by `j`
(under these costs), the following suffices to check correctness.
-/

def testCost (c : Codec α) (k j : ℕ) :=
  2^h * (c.len * (k+k+2) + 1) + N.depth * (2^h * (c.len * (k+j+2)+1) + 1) + 1

variable {c : Codec α}

theorem fast_trace (hc : c.Fast w k) :
    (N.traceCodec c).Fast w ((N.depth+1) * (2^h * (k+1) + 1)) :=
  fast_pi_fin _ (fast_pi_fin _ hc)

/-- Cheap update rule (at processor `p`). -/
def Quick (c : Codec α) (w : ℕ) (S : Signals σ) (p : σ → s.pid) (k j : ℕ) : Prop :=
  ∀ t i (f g : σ → α), c.Easy w S k f → c.Easy w S k g →
    c.Easy w S j (fun x => N.upd t (slot s h (p x, i)) (f x) (g x))

end Net

/-! ## Sorting -/

@[no_expose] def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  dir t := ((layers b).get t).j
  upd t i x y := if ((layers b).get t).minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun (logbook_succ x t) i

section
variable [LinearOrder α]

theorem sorter_depth (b : ℕ) (α : Type) [LinearOrder α] :
    (sorter b α).depth ≤ b ^ 2 :=
  length_layers _


/-- Local certificate that a distributed array is sorted. -/
def CheckSorted (p : s.pid) (x : Block h α) (v : Dir s → (sorter (s.L+h) α).Trace) : Prop :=
  (sorter (s.L+h) α).Check p x v ∧ ∀ i, (sorter (s.L+h) α).last (v none) i = x i

end

/-! ## Cyclic shift -/

/-- Predecessor with wraparound. -/
def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩

namespace Shift

open Classical

/-- A borrow enters bit `j` when all lower bits are zero. -/
def Owe (x j : ℕ) : Prop := ∀ t < j, x.testBit t = false

theorem owe_xor_iff (i : Pos b) (t : Fin b) {j : ℕ} (hj : j ≤ t.val) :
    Owe (xorBit t i) j ↔ Owe i j := by
  unfold Owe
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [xorBit_bit, (ha.trans_le hj).ne']

def source (t : ℕ) (i : Pos b) : Pos b :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)

theorem source_test (t : ℕ) (i : Pos b) {j : ℕ} (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩

theorem source_zero (i : Pos b) : source 0 i = i := by
  apply pos_ext; intro j hj
  simp [source_test _ _ hj]

theorem source_succ (t : Fin b) (i : Pos b) :
    source (t.val+1) i = if Owe i t then source t (xorBit t i) else source t i := by
  split
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj, xorBit_bit]
    rcases lt_trichotomy j t.val with h|h|h
    · simp [h, h.ne', show j < t.val+1 by omega, owe_xor_iff i t h.le]
    · subst j; simp [hi]
    · simp [h.ne, not_lt_of_ge h.le, show ¬ j < t.val+1 by omega]
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj]
    by_cases h : j = t.val
    · subst j; simp [hi]
    · simp only [show (j < t.val+1) = (j < t.val) by exact propext (by omega)]

end Shift

open Shift

open Classical in
@[no_expose] def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  dir t := t
  upd t i a y := if Owe i t then y else a
  run x t i := x (source t i)
  zero x := by funext i; simp [source_zero]
  succ x t i := by
    change x (source (t.val+1) i) = _
    rw [source_succ, apply_ite x]
    rfl

theorem shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := by unfold shift; rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_HostCargo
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

open Codec
variable (s : Scale)

/-- Bit length for amounts and labels. -/
def span := s.B (10^610)

/-- Log letters per site. -/
def ch := (peak-gap/20) * s.T

theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm

abbrev Label := Fin (span s) → Bool
abbrev labelCodec : Codec (Label s) := word _

/-- Address used to model a soup coordinate; includes threshold. -/
abbrev Box := Bool × Label s
abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)

/-- Address space; besides boxes, three specials (cardinality
and two directions of exponent) and a space for permission requests. -/
abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)

abbrev Amt := Signed (span s)
abbrev amtCodec : Codec (Amt s) := signed _

structure Letter where
  addr : Addr s
  amt : Amt s

def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)

variable {s}

def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false

def limit (d : Addr s) : ℤ := (threshold d).toNat

def charge (l : Letter s) (d : Addr s) : ℤ :=
  postAt l.addr l.amt.val d

/-- Our global condition on a collection of letter blocks. -/
def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop :=
  ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d

namespace Letter

def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)

instance instLinearOrder : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))

end Letter

instance instFiniteLetter (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom


namespace Cargo

abbrev b (s : Scale) := s.L + ch s
def accBits (s : Scale) := b s + span s
abbrev Acc (s : Scale) := Signed (accBits s)
abbrev accCodec (s : Scale) : Codec (Acc s) := signed _

abbrev Bundle (s : Scale) := Letter s × Acc s
abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)

/-- New segment? -/
def Cut (i : Pos (b s)) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr

open Classical

/-- The accumulator recurrence plus the test at segment end. -/
def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)

section Running
variable (a : Block (b s) (Letter s))

/-- Correct accumulator value on a sorted array. -/
def running (i : Pos (b s)) : Acc s :=
  ⟨∑ j, if j ≤ i then charge (a j) (a i).addr else 0, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simp [Pos, accBits, pow_add]
    · intro j _
      rw [charge, postAt_apply]
      split_ifs
      · exact (a j).amt.property
      all_goals exact Nat.zero_le _⟩

end Running

/-! ## Certificate -/

abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)

abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)

abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace

abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))

def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)

def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)

section
variable (x : s.pid → CargoBlock s)

def sorted := (sortNet s).output (flatten s _ x)

def totals := (flatten s _).symm (running (sorted x))

def message (z : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (z p)

def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)

end
end Cargo

/-! ## Complexity -/

theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)

section

variable (s) (w : ℕ)

theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..

set_option maxRecDepth 4000000 in
theorem fast_box : (boxCodec s).Fast w (s.B (10^611)) :=
  (fast_bool.prod (fast_label s w)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem fast_amt : (amtCodec s).Fast w (s.B (10^612)) :=
  (fast_signed (span s)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 8))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 37))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 8))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 8))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 8)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

namespace Cargo

set_option maxRecDepth 4000000 in
theorem fast_acc : (accCodec s).Fast w (s.B (10^613)) :=
  (fast_signed (accBits s)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.accBits s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.accBits s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 14)) (nat_lit 14) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.accBits s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.b s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.b s)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 37))) (@Nat.le_of_lt
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 15)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le

end Cargo
end

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_HostCodec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Host codec bounds

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale

open Codec

set_option exponentiation.threshold 6000

variable (s : Scale) {w : ℕ}

theorem pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin, Nat.clog_le_iff_le_pow (by decide)]
  rw [D, N, ← pow_mul, Nat.mul_comm s.L]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem fast_pidCodec : s.pidCodec.Fast w s.L :=
  (fast_word _).mono (by rw [Nat.card_fin])

set_option maxRecDepth 4000000 in
theorem fast_pinCodec : s.pinCodec.Fast w (s.B (10^8)) := by
  have h := s.pin_len
  rw [pinCodec, len_fin] at h
  exact (fast_fin _).mono ((@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (Nat.clog (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 12))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (Nat.clog (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (Nat.clog (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (Nat.clog (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3))) h (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3)))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 12))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 12))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 12)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000))))))

set_option maxRecDepth 4000000 in
theorem fast_headerCodec : s.headerCodec.Fast w (s.B (10^9)) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 3) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000))))))

end Scale

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_HostPacket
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

open Codec

variable (s : Scale)

/-- Weight in -1, 0, 1. -/
abbrev Weight := Signed 0

/-- Fixed arity of charge contributions per packet. -/
abbrev arity := s.B (10^600)
abbrev Notes := Fin (arity s) → Box s × Amt s
abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)

structure Payload where
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s

def payloadEquiv : Payload s ≃ Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.label, a.wt, a.special, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev payloadCodec : Codec (Payload s) :=
  ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ => amtCodec s).prod (notesCodec s)))).equiv (payloadEquiv s)

/-- Data to be tested by permissions. -/
abbrev Data := Option s.Header × Payload s

abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)

/-- Test cost (also length of script). -/
abbrev testBudget := s.B (10^700)

/-- Width for the permission test. -/
abbrev arityGate := s.B 30000

abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _

structure Packet where
  body : Payload s
  script : Script s

def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)

instance instFinitePacket : Finite (Packet s) := (packetCodec s).finite_dom
instance instLinearOrderPacket : LinearOrder (Packet s) := (packetCodec s).order

set_option maxRecDepth 4000000 in
theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (10^615)) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s
    (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 9)) (nat_lit 9) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat
    (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 8) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat
    (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))
    (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 6) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (nat_lit 0) (nat_lit 37) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 0)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 37)))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0)
    (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))))
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 5)) (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat
    (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s
    (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s
    (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s
    (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s
    (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1))
    (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))
    (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 700) (instOfNatNat (nat_lit 700))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 30000) (instOfNatNat (nat_lit 30000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 30000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

def requests := JointPairs.count (dataCodec s) (testBudget s)

/-- Log ordinary packets per site. -/
def qh := (peak-gap/10) * s.T

theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm

/-- One exterior (+ many ordinary) slots per site. -/
abbrev Seat := Option (Pos (qh s))

theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]

abbrev Plan := Seat s → Packet s

abbrev Plans := s.pid → Plan s

abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s

set_option maxRecDepth 4000000 in
theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat
    (nat_lit 15)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334))))))

variable {s}

def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b

def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)

def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none

/-- The ordinary packets. -/
def ordinary (u : Plan s) : Block (qh s) (Packet s) :=
  fun j => u (some j)

def queue (v : Plans s) := flatten s _ (ordinary ∘ v)

def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val

def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)

/-! ## Casting admissibility (except sorting) as cargo -/

def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩

abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)

/-- If our input bit is true, credit it enough to pay for any requests. -/
def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩

abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)

section

variable (x : s.Input) (i : s.Pin) (v : Plans s)

abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)

end

/-! ## Complexity -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_HostVerify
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

abbrev queueNet := sorter (s.L + qh s) (Packet s)

abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))

abbrev Star := Dir s → State s

abbrev Site := s.Header × Star s
abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)

variable {s}

abbrev States (s : Scale) := s.pid → State s

/-! ## Complexity of the local check -/

section
variable (s) (w : ℕ)

theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := sorter_depth ..

end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false

def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))

def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)

def hot (s : Scale) : s.Cables := fun _ _ => true

/-! ## Global cable compatibility -/

def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_Jobs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_HostSimulate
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

open Codec

variable {s : Scale}

/-- The soup satisfies the simulation budgets. -/
structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData (arityGate s) (arity s)

namespace Sim
variable {A : Soup s} (S : Sim A)

/-! ## Soup charges in notes -/

set_option maxRecDepth 4000000 in
def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (by 
                                          exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))) c)

section

variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))

set_option maxRecDepth 4000000 in
def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by 
                                            exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩)

end

def rowEm := Classical.choice S.data.charge_emits.pad
def extEm := Classical.choice S.data.ext_emits.pad

/-! ## Legal payloads -/

def unit : Weight := ⟨1, le_rfl⟩

def blank (s : Scale) : Payload s where
  label _ := false
  wt := unit
  special _ := zeroAmt
  notes _ := ((false, fun _ => false), zeroAmt)

def opposite (u : Amt s) : Amt s :=
  ⟨-u.val, by rw [Int.natAbs_neg]; exact u.property⟩

def three (u v : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then u else if j = 1 then v else opposite v

set_option maxRecDepth 4000000 in
def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (by 
                                                                               exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩

set_option maxRecDepth 4000000 in
def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by 
                                        exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r

def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row

def base (s : Scale) : s.pid := fun _ => false

set_option maxRecDepth 4000000 in
def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact le_trans S.small (by 
                               exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩

set_option maxRecDepth 4000000 in
def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  exact i.isLt.le.trans (by 
                              exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1) (nat_lit 0) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_two Bool.true (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (Nat.le_refl (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩

def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_MesoSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_fin _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_signed _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_tiny _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root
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

namespace Codec

def port : Codec Port := Codec.fin 4

def env {α : Type} (c : Codec α) : Codec (Env α) :=
  (c.prod (Codec.pi fun _ => c.prod port)).equiv Env.equiv

variable {σ α β : Type} {c : Codec α} {w k : ℕ} {S : Signals σ} {z : σ → Env α}

@[simp] theorem len_port : port.len = 2 := by
  change Nat.card (Fin (Nat.clog 2 4)) = _
  rw [Nat.card_fin]
  decide

@[simp] theorem len_env : c.env.len = c.len + 4 * (c.len + 2) := by
  simp [env, len_pi]

end Codec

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

structure MesoScheme (s : Scale)
    extends SepScheme s.mesoNames s.mesoShrink s.mesoSize where
  codec : Codec alphabet
  fast : codec.Fast s.mesoWidth s.mesoBudget
  key_easy : (Codec.fin s.mesoNames).Easy s.mesoWidth codec.src s.mesoBudget key
  test_easy : Test s.mesoWidth (((Codec.fin s.mesoNames).prod codec).env.src) s.mesoBudget test

class HasMeso : Prop where
  scheme (s : Scale) : Nonempty (MesoScheme s)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PatchNetwork
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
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

abbrev Signal := ℕ × ℕ

namespace Network

variable {V W : Type}

abbrev States (A : Network V) := ∀ v, (A.rule v).state

abbrev msg (A : Network V) : A.States → Dart V → Signal := LocalRule.messages A.rule

def weight (A : Network V) (s : A.States) : ℤ := ∏ᶠ v, (A.rule v).wt (s v)

structure Legal (A : Network V) (l : List (Dart V)) (s : A.States)
    (x : List Signal) : Prop where
  flip (d) (hd : d ∉ l) : A.msg s (A.graph.flip d) = (A.msg s d).swap
  boundary : l.map (A.msg s) = x

open Classical in
def eval (A : Network V) (l : List (Dart V)) (x : List Signal) : ℤ :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0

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

variable (A : Network V)

def rename (e : V ≃ W) : Network W :=
  ⟨A.graph.rename e, A.rule ∘ e.symm⟩

end Network
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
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

def Piece.small (t : Piece s) (b : ℕ) : Prop := ∀ v, (t.rule v).Small b

def Piece.term (t : Piece s) (x : Bdy w s) : ℝ := (2:ℝ)^t.e * (t.eval (encode x) : ℝ)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PatchCut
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PatchPolygon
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PatchInitial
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PatchUncross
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PatchStraighten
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
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PatchFinish
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

def Legal (x : Fin s → ℕ × ℕ) : Prop := ∀ i, Fits w (x i)

def Piece.masked (t : Piece s) : Piece s :=
  { t with rule := mask w t.rule t.leg }

end mask

end Patch

open Patch Filter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SocketCharge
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

variable {c : Codec K} {w : ℕ} {S : Signals X} {k : ℕ}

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PhaseALoom
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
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

structure Loom (s : Scale) where
  /-- Vertex label alphabet. -/
  R : Type
  [finite : Finite R]
  test : Env R → Prop
  mark : R → Bool
  label : R → s.pid × Bool
  /-- Charge dimensions (a small type). -/
  D : Type
  [finiteD : Finite D]
  charge : R → D → ℤ
  exp : R → ℤ
  weight : R → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1

namespace Loom

attribute [instance] finite finiteD

variable {s : Scale} (L : Loom s) {V : Type}

def Woven (G : Map V) (f : V → L.R) : Prop :=
  ∀ v, L.test (G.env f v)

def term (m : Multiset L.R) : ℝ :=
  (2 : ℝ) ^ (m.map L.exp).sum * (m.map L.weight).prod

structure Neat (G : Map V) (f : V → L.R) : Prop where
  woven : L.Woven G f
  inj : Function.Injective f
  unique : ∀ H, L.Woven H f → H = G
  preconn : G.Preconn
  sparse : G.Sparse (s.N * s.L)

/-! ## The corresponding soup

This soup is parameterized by the specific separator scheme and
the encoding of vertex labels as bounded names. -/

structure CutParams where
  sep : MesoScheme s
  name : L.R ↪ Fin s.mesoNames

namespace CutParams

variable {L} (P : CutParams L)

abbrev Alphabet := P.sep.alphabet

abbrev Color := L.R × P.Alphabet

def good (e : Env P.Color) : Prop :=
  L.test (e.map Prod.fst) ∧
    P.sep.test (e.map fun a => (P.name a.1, a.2))

abbrev Row := {e : Env P.Color // P.good e}

def base (r : P.Row) : L.R := r.val.self.1

def key (r : P.Row) : Fin s.mesoNames :=
  P.sep.key r.val.self.2

def sock (r : P.Row) := r.val.sock

end CutParams
abbrev Receipt (s : Scale) := Bool × (s.pid × Bool)

/-- One charge in each direction to enforce equality. -/
def ticket (j : ℤ) (a : s.pid × Bool) : Receipt s → ℤ :=
  postAt (true,a) j + postAt (false,a) (-j)

def money (r : L.R) : Receipt s → ℤ :=
  ticket (if L.mark r then 1 else 0) (L.label r)

namespace CutParams

variable {L} (P : CutParams L)

abbrev soup : Soup s where
  Row := P.Row
  Coord := Receipt s ⊕ (L.D ⊕ Socket (Dart P.Color))
  Key := Fin s.mesoNames
  charge r := Sum.elim (L.money (P.base r)) (Sum.elim (L.charge (P.base r)) (socketCharge P.sock r))
  extCharge p b := Sum.elim (ticket (-1) (p,b)) 0
  threshold _ := false
  exp := L.exp ∘ P.base
  weight := L.weight ∘ P.base
  weight_bound _ := L.weight_bound _
  cap := s.loomCap
  key := P.key

end CutParams

/-! ## Charges -/

theorem sum_money (m : Multiset L.R) :
    (m.map L.money).sum = ((((m.filter fun r => L.mark r).map L.label).map (ticket 1)).sum) := by
  rw [Multiset.map_map, sum_filter_post]
  congr 2
  funext r
  simp only [money, Function.comp_apply]
  split
  · rfl
  · simp [ticket]

theorem sum_ticket (m : Multiset (s.pid × Bool)) (j : ℤ) (b : Bool) (a : s.pid × Bool) :
    (m.map (ticket j)).sum (b,a) = (m.count a : ℤ) * (if b then j else -j) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
      Nat.cast_add, add_mul]
    cases b <;> by_cases e : a = t <;> simp [ticket, postAt, e, add_comm]

namespace CutParams

variable {L} (P : CutParams L)

theorem soup_charges (m : Multiset P.Row) :
    P.soup.charges m =
      Sum.elim ((m.map P.base).map L.money).sum
        (Sum.elim ((m.map P.base).map L.charge).sum (m.map (socketCharge P.sock)).sum) := by
  rw [Soup.charges, Multiset.map_map, Multiset.map_map]
  induction m using Multiset.induction_on with
  | empty => funext c; rcases c with _ | _ | _ <;> rfl
  | cons r m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    funext c; rcases c with _ | _ | _ <;> rfl

theorem soup_exponent (m : Multiset P.Row) :
    P.soup.exponent m = ((m.map P.base).map L.exp).sum := by
  rw [Multiset.map_map]
  rfl

/-! ## Correspondence of configurations -/

def label (r : P.Row) : P.Alphabet := r.val.self.2

def Certified (G : Map V) (f : V → L.R) (c : V → P.Alphabet) : Prop :=
  ∀ v, P.sep.test (G.env (fun u => (P.name (f u), c u)) v)

variable {P} {r : V → P.Row} {G : Map V} {f : V → L.R}

theorem of_match (hg : G.Match (onPorts P.sock r))
    (hf : ∀ v, P.base (r v) = f v) :
    (∀ v, (r v).val = G.env (fun u => (f u, P.label (r u))) v) ∧
      L.Woven G f ∧ P.Certified G f (P.label ∘ r) := by
  have he (v : V) : (r v).val = G.env (fun u => (f u, P.label (r u))) v := by
    simpa only [← hf] using! (Map.match_env (e := fun u => (r u).val)).mp hg v
  have hb (v : V) : P.good (G.env (fun u => (f u, P.label (r u))) v) := by
    rw [← he]
    exact (r v).property
  exact ⟨he, fun v => (hb v).1, fun v => (hb v).2⟩

end CutParams

/-! ## Sparsity -/

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PhaseABus
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Kit on a hypercube as a loom

Take a single compiled slab (a kit) for the local tensors of a host.
Unpack configurations of this kit placed at each processor. The goal
is one single loom for this large assembly.

* Vertex records are kit records stamped with a header (processor, input
  bit at that processor, pin).
* Besides carrying kit charges/exponents (with affine corrections), they
  mark inputs. We input the pid and bit via the root (terminal 0).
* The map weaves each kit, also matching across cables at terminals.
  In particular **cable data never needs to be named all at once**
  anywhere in this loom description.
* A configuration should describe a full "deal": a joint call (pin and
  wiring) and a kit configuration at each processor, satisfying the
  global cost gate.

This file implements the loom and bookkeeping on deals; correctness of
weaving is established separately.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

namespace Scale

variable (s : Scale)

abbrev headerLen := s.headerCodec.len

/-- Number of terminals each processor. -/
abbrev arity := s.headerLen + s.L*s.n

def headerBit (h : s.Header) (i : Fin s.headerLen) : Bool :=
  s.headerCodec.val h ((Finite.equivFin _).symm i)

def early (i : Fin s.headerLen) : Fin s.arity :=
  Fin.castAdd _ i

abbrev cable (i : Fin s.L) (j : Fin s.n) : Fin s.arity :=
  s.cableTerm s.headerLen i j

def ask (u : s.Invoc) : Fin s.arity → Bool :=
  Fin.addCases (s.headerBit u.1)
    (fun t => u.2 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)

@[simp] theorem ask_early (u : s.Invoc) (i : Fin s.headerLen) :
    s.ask u (s.early i) = s.headerBit u.1 i := by
  simp [ask, early]

@[simp] theorem ask_cable (u : s.Invoc) (i : Fin s.L) (j : Fin s.n) :
    s.ask u (s.cable i j) = u.2 i j := by
  rw [ask, cable, cableTerm, Fin.addCases_right, Equiv.symm_apply_apply]

theorem terminal_cases (t : Fin s.arity) :
    (∃ a, t = s.early a) ∨ ∃ i j, t = s.cable i j := by
  refine Fin.addCases (fun a => .inl ⟨a,rfl⟩) (fun b => .inr ?_) t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨i,j,rfl⟩

/-- Joint pin, wiring. -/
abbrev Call := s.Pin × s.Wiring

def header (x : s.Input) (c : s.Call) (p : s.pid) : s.Header :=
  (p, x p, c.1)

/-- Invocation at one processor. -/
def invoke (x : s.Input) (c : s.Call) (p : s.pid) : s.Invoc :=
  (s.header x c p, c.2.val p)

def query (x : s.Input) (c : s.Call) (p : s.pid) : Fin s.arity → Bool :=
  s.ask (s.invoke x c p)

def origin : s.pid := fun _ => false

/-- Exponent from the pin. -/
def shift (i : s.Pin) : ℤ := -(i.val : ℤ)

end Scale

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PhaseASpeed
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local descriptions through mesoscopic certification

A fast loom with small vertex labels and a cheap local test gives a
locally describable soup. The only changes are the separator certificate,
the peer environment, and socket charges. This is a bit-level check of
the costs.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Codec

set_option exponentiation.threshold 6000

abbrev Scale.loomBudget (s : Scale) := s.B (10^20)

namespace Loom

variable {s : Scale}

local notation "w" => s.mesoWidth
local notation "k" => s.loomBudget

structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast w k
  test : Test w row.env.src k L.test
  mark : Bit w row.src k L.mark
  label : (Soup.inputCodec s).Easy w row.src k L.label
  weight : Digits w row.src k L.weight
  exp : Digits w row.src k L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^k
  charge (d) : Digits w row.src k (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^k

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PhaseA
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

abbrev p := (10:ℕ)^1300
abbrev z := peak + 10^10

end PhaseA

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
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

namespace Sparse

variable {C : Type} {n b : ℕ}

/-- Summary of a packet list. -/
def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val

variable [LinearOrder C]

def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)

end Sparse

/-! ## Public summary coordinates -/

variable (s : Scale)

/-- Fan-in budget for local recognition before the recut. -/
abbrev width := s.B 1000
/-- Cost budget for local recognition before the recut. -/
abbrev fuel := s.B (10^200)

structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)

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

namespace Starter

variable {s} (A : Starter s)

abbrev Public := A.Coord ⊕ Extra

def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))

def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)

def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)

def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)

def hot : A.Public := .inr (some true)

/-- Test a public summary against the exterior data. -/
def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat

abbrev publicSum := Jobs.total A.publicRow

/-! ## Profiles -/

abbrev Packet := A.Public × Signed (amountFuel s)
abbrev Job := Capsule A.Key A.Packet (packetLimit s)
abbrev Profile := Finset A.Job

def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
def temperature (p : A.Profile) := A.net p A.hot

structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x (A.net p)

abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option

abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)

/-! ## Executions

At each job, a sorted vector of rows with this key, presenting
exactly this job's summary. The job packets themselves must be canonically
sorted (and have nonzero amounts). These checks are private to one job.
-/

abbrev Vec := Fin (block s) → Option A.Row

def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets

def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v

def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k

def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j

abbrev State (j : A.Job) := {v // A.Pass j v}

def emit (j : A.Job) (v : A.State j) := contents v.val

/-! ## Factorization of the starting value -/

def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)

end Starter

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SoupCalculus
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

variable {σ τ C : Type} {S : Signals σ}
variable {w k l m : ℕ}

namespace Codec.Emits

variable {c : Codec C} {q : σ → C → ℤ}

def evalCost (n k l : ℕ) := k * ((k+k+2) * (n*(l+k+2) + k + 3))

def zeroCost (n k : ℕ) := k * ((k+k+2) * (evalCost n k k + 2) + 1)

end Codec.Emits

/-! ### Case splits on tagged codecs -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PhaseBRows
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

variable {A : Starter s}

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorProgress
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

def vol (p : V → I) (i : I) : ℕ := ∑ v, if p v = i then 1 else 0

def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0

variable {G : Map V} {n p : V → I}

theorem vol_card (p : V → I) (i) : vol p i = Nat.card {v // p v = i} := by
  simp [vol, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem wt_symm (G : Map V) (p : V → I) (i j) : wt G p i j = wt G p j i :=
  Fintype.sum_equiv G.involutive.toPerm _ _ fun d => by
    change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
    rw [G.flip_flip]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2, h.2.1.symm, h.1⟩, fun h => ⟨h.2.2, h.2.1.symm, h.1⟩⟩

variable [Fintype I]

def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j

def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i

/-- Predicate isolating the sufficient properties of a round. -/
structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → load G p Q i < (1024 * Q) * wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → (1024 * Q) * wt G p i j ≤ load G p Q i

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

theorem Valid.preconn (h : Valid G root p) (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := (h.path x).reached
  obtain ⟨_, e', hy⟩ := (h.path y).reached
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm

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

/-! ## Names by intervals -/

def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  1 + ∑ j, if j < i then subpay G p s v j else 0

def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) : Prop :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i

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

theorem count [Fintype V] (c : V → Row M t u)
    (hr : ∃! x, root x = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (wt v)) (v : V) :
    (c v).2.2.val = ∑ u, wt u := by
  obtain ⟨hp, ht⟩ := checked (wt := wt) c fun v => (h v).1
  obtain ⟨r, er, _⟩ := id hr
  have const := (hp.preconn hr v r).const (fun x => (c x).2.2)
    (fun d => (h d.1).2.2 d.2)

  exact (congrArg Fin.val const).trans (((h r).2.1 er).trans (ht.root_val hp hr r er))

end Parent
end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorBlock
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root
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

end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)

def Ok (f : Fin M → Fin M) (i j : Fin M) : Prop :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

open Classical in
def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0

def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) : Prop :=
  volOf a = z none ∧ degOf a = z (some none) ∧
  (∀ k, Hit i k (degOf a) (targetsOf a k)
    (z (some (less k))) (z (some (mass k)))) ∧
  Pick i (targetsOf a) (fun k => loadOf Q a < 1024 * Q * z (some (eligible k))) a.1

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

/-! ## Local certificate -/

variable {G p}

variable {n : V → Fin M}

def expn := 1028 + 30 * 3074

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorGraded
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

/-- Current inputs. -/
structure Source (σ : Type) where
  b : Budget
  inputs : Signals σ

variable {σ α β I : Type}

structure Recognize (b : Budget) (n : ℕ) (c : Codec α) : Prop where
  fast : c.Fast b.w (b.fuel n)

structure Access (S : Source σ) (n : ℕ) (c : Codec α) (x : σ → α) : Prop where
  len : c.len ≤ S.b.fuel n
  easy : c.Easy S.b.w S.inputs (S.b.fuel n) x

structure Query (S : Source σ) (n : ℕ) (P : σ → Prop) : Prop where
  test : Test S.b.w S.inputs (S.b.fuel n) P

structure Amount (S : Source σ) (n : ℕ) (x : σ → ℕ) : Prop where
  bound : ∀ s, x s ≤ 2 ^ S.b.fuel n
  digits : Digits S.b.w S.inputs (S.b.fuel n) (fun s => (x s : ℤ))

variable {b : Budget} {S : Source σ} {n m l : ℕ}
variable {c : Codec α} {d : Codec β} {e : Codec I}

variable {P Q : σ → Prop}

class Numeric : Prop where
  fin (b : Budget) (k : ℕ) (hk : k ≤ 2 ^ b.fuel 0) :
    Recognize b 1 (Codec.fin k)
  val {σ : Type} {S : Source σ} {n k : ℕ} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val)
  add {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Amount S (n+1) (fun s => x s + y s)
  scale {σ : Type} {S : Source σ} {n : ℕ} {x : σ → ℕ} (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s)
  lt {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s < y s)
  le {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s ≤ y s)
  eq {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s = y s)

end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorFast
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorMeso
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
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
variable [Numeric]

variable (s : Scale)

abbrev base := (10:ℕ)^24

set_option maxRecDepth 4000000 in
def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (show 4096 ≤ s.B base by exact (by rename_i ec_h0; exact (@Nat.le_trans (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 4096))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000))))))).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]

abbrev Q := s.B (10^902)
abbrev depth := (10^905) * s.T

end Separator.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_AmplifierSpec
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_Labels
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_Grid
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_Table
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_TablePush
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Object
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Simulation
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Laws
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Crossing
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_WireGeometry_Crossing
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

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_WireGeometry_Kirsz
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


