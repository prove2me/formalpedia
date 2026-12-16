-- Prove2me | Definitions.hex_b1.hex_db.Def_OAIQ841OZ001
-- name    : OAIQ841OZ001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T10:50:06.588884+00:00
-- url     : https://prove2.me/theorems/b1db9205-dfc8-51d5-9cfa-5292dd8a189d
-- title:
--   Definitions bundle OAIQ841OZ001 of the split of OpenAI, Algebraic independence of odd zeta values
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2351 declarations of OpenAI's Lean: 1427 definitions, 94 inductive types or structures, 68 instances, 758 theorems and 4 other declarations. The definitions and types are `OAI.NumberTheory.Transcendence.Arc.jetCost`, `OAI.NumberTheory.Transcendence.Arith.Echelon.eqv`, `OAI.NumberTheory.Transcendence.Arith.Echelon.expense`, `OAI.NumberTheory.Transcendence.Arith.Echelon.interpolate`, `OAI.NumberTheory.Transcendence.Arith.Echelon.poles`, `OAI.NumberTheory.Transcendence.Arith.Echelon.select`, `OAI.NumberTheory.Transcendence.Arith.Emb`, `OAI.NumberTheory.Transcendence.Arith.Emb.Stage`, `OAI.NumberTheory.Transcendence.Arith.Emb.Stage.approx`, `OAI.NumberTheory.Transcendence.Arith.Emb.Stage.lift`, `OAI.NumberTheory.Transcendence.Arith.Emb.abv`, `OAI.NumberTheory.Transcendence.Arith.Emb.arch`, `OAI.NumberTheory.Transcendence.Arith.Emb.cHom`, `OAI.NumberTheory.Transcendence.Arith.Emb.comap`, `OAI.NumberTheory.Transcendence.Arith.Emb.contribution`, `OAI.NumberTheory.Transcendence.Arith.Emb.light`, `OAI.NumberTheory.Transcendence.Arith.Emb.limLinear`, `OAI.NumberTheory.Transcendence.Arith.Emb.localMean`, `OAI.NumberTheory.Transcendence.Arith.Emb.mean`, `OAI.NumberTheory.Transcendence.Arith.Emb.place`, `OAI.NumberTheory.Transcendence.Arith.FinPlace`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.abv`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.comap`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.deg`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.e`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.f`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.intHom`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.mathlib`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.place`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.step`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal`, `OAI.NumberTheory.Transcendence.Arith.Gauge.Auerbach`, `OAI.NumberTheory.Transcendence.Arith.Gauge.CompatibleDet`, `OAI.NumberTheory.Transcendence.Arith.Gauge.Detect`, `OAI.NumberTheory.Transcendence.Arith.Gauge.Framed`, `OAI.NumberTheory.Transcendence.Arith.Gauge.Good`, `OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean`, `OAI.NumberTheory.Transcendence.Arith.Gauge.IsGauge`, `OAI.NumberTheory.Transcendence.Arith.Gauge.IsSeminorm` and 1481 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Arc_Arithmetic`, `Transcendence_Arith_Adelic_Basic`, `Transcendence_Arith_Adelic_Defs`, `Transcendence_Arith_AlgHeight_Degree`, `Transcendence_Arith_AlgHeight_Orbit`, `Transcendence_Arith_AlgHeight_PowerSeries`, `Transcendence_Arith_Galois`, `Transcendence_Arith_Gauge_Absolute`, `Transcendence_Arith_Gauge_Basic`, `Transcendence_Arith_Gauge_Defs`, `Transcendence_Arith_Gauge_Det`, `Transcendence_Arith_Gauge_Exact`, `Transcendence_Arith_Gauge_Operations`, `Transcendence_Arith_Gauge_Pivot`, `Transcendence_Arith_Geometry_Transfer`, `Transcendence_Arith_Lcm`, `Transcendence_Arith_Local_Action`, `Transcendence_Arith_Local_Adic`, `Transcendence_Arith_Local_Basic`, `Transcendence_Arith_Local_Defs`, `Transcendence_Arith_Local_StdEmb`, `Transcendence_Arith_Place_Approx`, `Transcendence_Arith_Place_Budget`, `Transcendence_Arith_Place_Defs`, `Transcendence_Arith_Place_Infinity`, `Transcendence_Arith_Place_Padic`, `Transcendence_Arith_Place_Product`, `Transcendence_Arith_Place_Residue`, `Transcendence_Arith_Place_Value`, `Transcendence_Arith_SUnit`, `Transcendence_Arith_Scl_Pack`, `Transcendence_Arith_Scl_Rules`, `Transcendence_Arith_Scl_Simplex`, `Transcendence_Compiler_Actions`, `Transcendence_Compiler_Basic`, `Transcendence_Compiler_Core_Encode`, `Transcendence_Compiler_Core_Extract`, `Transcendence_Compiler_Core_Idle`, `Transcendence_Compiler_Core_Numeric`, `Transcendence_Compiler_Core_Pack`, `Transcendence_Compiler_Packing`, `Transcendence_Compiler_Samples`, `Transcendence_Compiler_Spec`, `Transcendence_Curves_Continuation_Accuracy`, `Transcendence_Curves_Continuation_Model`, `Transcendence_Curves_Continuation_Parameters`, `Transcendence_Curves_Continuation_Passage`, `Transcendence_Curves_Continuation_Spec`, `Transcendence_Curves_Cover_Branch`, `Transcendence_Curves_Cover_Descent`, `Transcendence_Curves_Cover_Splitting`, `Transcendence_Curves_Cover_Tame`, `Transcendence_Curves_GM_Basic`, `Transcendence_Curves_Integrals_FormalHol`, `Transcendence_Curves_Integrals_PoleGauge`, `Transcendence_Curves_Integrals_Shuffle`, `Transcendence_Curves_Integrals_Straight`, `Transcendence_Curves_Localization_Carrier`, `Transcendence_Curves_Localization_CarrierSpec`, `Transcendence_Curves_Localization_Cauchy`, `Transcendence_Curves_Localization_Defs`, `Transcendence_Curves_Localization_Geometry`, `Transcendence_Curves_Localization_ModerateSpec`, `Transcendence_Curves_Localization_Poly`, `Transcendence_Curves_Localization_Schottky`, `Transcendence_Curves_Localization_Trace`, `Transcendence_Curves_Localization_Trim`, `Transcendence_Curves_Localization_Uniformization`, `Transcendence_Curves_Localization_Weight`, `Transcendence_Curves_Patching`, `Transcendence_Curves_Paths_Covering`, `Transcendence_Curves_Paths_Cuts`, `Transcendence_Curves_Paths_Graph`, `Transcendence_Curves_Paths_Pieces`, `Transcendence_Curves_Paths_TopRealize`, `Transcendence_Curves_Punctured`, `Transcendence_Curves_RCost_LocalJet`, `Transcendence_Curves_Shrink`, `Transcendence_Curves_Taylor_Echelon`, `Transcendence_Curves_Taylor_Growth`, `Transcendence_Curves_Taylor_Lift`, `Transcendence_Curves_Taylor_RationalGrowth`, `Transcendence_Curves_Taylor_TransferProof`, `Transcendence_Curves_Taylor_UltraDisk`, `Transcendence_Deep_Et_Basis`, `Transcendence_Deep_Et_Strict`, `Transcendence_Deep_Gauss_Core`, `Transcendence_Deep_Gauss_Laurent`, `Transcendence_Deep_Gauss_Overfield`, `Transcendence_Deep_Lisse_Paths`, `Transcendence_Drive_Algebra`, `Transcendence_Drive_Defs`, `Transcendence_Drive_Deploy`, `Transcendence_Drive_Primitive`, `Transcendence_Drive_Scale`, `Transcendence_Drive_Spectator`, `Transcendence_Exponential_Transport_LoopDress`, `Transcendence_Fields_Automorphism`, `Transcendence_Geo_Betti_Frame`, `Transcendence_Geo_Betti_Path`, `Transcendence_Geo_Cx_Actions`, `Transcendence_Geo_Cx_Basic`, `Transcendence_Geo_Cx_Ops`, `Transcendence_Geo_Simplicial_Shuffle`, `Transcendence_Geo_TopSite_Local`, `Transcendence_Geo_TopSite_Reg`, `Transcendence_Groups_Affine_Defs`, `Transcendence_Groups_Affine_Twist`, `Transcendence_Groups_Hodge_Defs`, `Transcendence_Groups_RSys_Defs`, `Transcendence_Groups_RSys_Matrix`, `Transcendence_Groups_RSys_TateDefs`, `Transcendence_Lefschetz_Space`, `Transcendence_LinearAlgebra_SpanMap`, `Transcendence_MatrixApprox_Basic`, `Transcendence_MatrixApprox_Coords`, `Transcendence_MatrixApprox_Defs`, `Transcendence_MatrixApprox_Factor`, `Transcendence_MatrixApprox_Route`, `Transcendence_MixedTate_Actor_Transfer`, `Transcendence_MixedTate_Cell_Basic`, `Transcendence_MixedTate_Cell_CohNat`, `Transcendence_MixedTate_Cell_CohOps`, `Transcendence_MixedTate_Cell_Map`, `Transcendence_MixedTate_Hoffman_Action`, `Transcendence_MixedTate_Hoffman_Actor`, `Transcendence_MixedTate_Hoffman_Defs`, `Transcendence_MixedTate_Hoffman_Deletion`, `Transcendence_MixedTate_Hoffman_Independence`, `Transcendence_MixedTate_Hoffman_KZ`, `Transcendence_MixedTate_Hoffman_Lead`, `Transcendence_MixedTate_Hoffman_Lyndon`, `Transcendence_MixedTate_Hoffman_PolylogCoeff`, `Transcendence_MixedTate_Hoffman_PolylogDeriv`, `Transcendence_MixedTate_Hoffman_Reduction`, `Transcendence_MixedTate_Hoffman_Series`, `Transcendence_MixedTate_Hoffman_Spanning`, `Transcendence_MixedTate_Kalman`, `Transcendence_MixedTate_Kalman_Game`, `Transcendence_MixedTate_LoopD_Engine`, `Transcendence_MixedTate_LoopD_Transfer`, `Transcendence_MixedTate_LoopD_World`, `Transcendence_MixedTate_LoopD_WorldProof`, `Transcendence_MixedTate_TMatrix_Defs`, `Transcendence_Mobile_Basic`, `Transcendence_Mobile_Carry`, `Transcendence_Mobile_Costs`, `Transcendence_Mobile_Good`, `Transcendence_Mobile_Graph`, `Transcendence_Mobile_Ideal`, `Transcendence_Mobile_Scales`, `Transcendence_Mobile_Steps`, `Transcendence_Mobile_Transfer`, `Transcendence_MumfordTate_L_MatSeries`, `Transcendence_MumfordTate_L_Payload`, `Transcendence_MumfordTate_L_Tape`, `Transcendence_MumfordTate_L_TapeAlgebra`, `Transcendence_MumfordTate_L_TapeBounds`, `Transcendence_MumfordTate_Laurent_Puiseux`, `Transcendence_MumfordTate_M_RHPV`, `Transcendence_MumfordTate_M_RHRadial`, `Transcendence_PadicLogarithms_AffRep`, `Transcendence_PadicLogarithms_Consequences_GrossKuzmin`, `Transcendence_PadicLogarithms_PolyRep`, `Transcendence_Shared_AnalyticMatrix`, `Transcendence_Shared_Batcher`, `Transcendence_Shared_FieldDerivation`, `Transcendence_Shared_GenericPoint`, `Transcendence_Shared_Grid_Mv`, `Transcendence_Shared_Grid_Vandermonde`, `Transcendence_Shared_HullApprox`, `Transcendence_Shared_InHull`, `Transcendence_Shared_Matrix_Shift`, `Transcendence_Shared_PolyAction_Rect`, `Transcendence_Shared_PowBound`, `Transcendence_Shared_ProdRightComm`, `Transcendence_Shared_SpectralBooks_Energy`, `Transcendence_Shared_SpectralBooks_Extraction`, `Transcendence_Shared_SpectralBooks_Fermion`, `Transcendence_Shared_SpectralBooks_Kernel`, `Transcendence_Shared_SpectralBooks_Rigidity`, `Transcendence_Shared_SpectralBooks_Sector`, `Transcendence_Shared_SpectralBooks_Wick`, `Transcendence_Shared_TatePeriod`, `Transcendence_Shared_TaylorSeries`, `Transcendence_Shared_ZariskiCurve`, `Transcendence_Tensor_Diagonal_DSL`, `Transcendence_Tensor_Diagonal_DSLLogic`, `Transcendence_Tensor_Diagonal_Disk`, `Transcendence_Tensor_Diagonal_DiskWindow`, `Transcendence_Tensor_Diagonal_GrammarSocket`, `Transcendence_Tensor_Diagonal_Map`, `Transcendence_Tensor_Diagonal_PatchLocal`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Layout_Basic`, `Transcendence_Tensor_Price`, `Transcendence_Tensor_Price_Width`, `Transcendence_Tensor_Robust_BlockSpec`, `Transcendence_Tensor_Sensor_Gate`.
--
--   **Imports.** It imports the published bundle `Def_HoffmanBasis`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ841OZ004`, `OAIQ841OZ005`, `OAIQ841OZ006`, `OAIQ841OZ007` and `OAIQ841OZ026`; the statements `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_costSpecs`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_envelopeLeft`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_envelopeRight`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natNLe`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideHead`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideTail`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_chargeInv`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_negate`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_ratioLe`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_ceil`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_succ`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_neg_rule`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowTwo`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_rpow_rules`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_sub_rule`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_liftLe`, `OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_liftLt`, `OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841`, `OAI_NumberTheory_Transcendence_Arith_TransferLaws_assembled`, `OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled_s841`, `OAI_NumberTheory_Transcendence_Compiler_Samples_Resolves_mono`, `OAI_NumberTheory_Transcendence_Compiler_Samples_covered_of_hyperplanes`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_258`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_258_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_373`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_373_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_378`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_378_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_54`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_54_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_576`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_576_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_896`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_896_s841`, `OAI_NumberTheory_Transcendence_Shared_GenericPoint_Internal_enter`, `OAI_NumberTheory_Transcendence_Tensor_BlockObstruction_assembled`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_BoundCore_le_of_zeros`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_apply`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_comp`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq_const`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_optionMap`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_order_le`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_order_lt`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_some`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_add`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_comp`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_dense`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_mono`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_neg`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_optionElim`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sum`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sumElim`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_test_zero`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_comp`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_ite`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_neg`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_optionElim`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_prod_sign`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_mem_contents`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_prod_contents`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_total_contents` and `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Test_imp`; the proofs of `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_costSpecs`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_envelopeLeft`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_envelopeRight`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natNLe`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideHead`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideTail`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_chargeInv`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_negate`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_ratioLe`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_ceil`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_succ`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_neg_rule`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowTwo`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_rpow_rules`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_sub_rule`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_liftLe`, `OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841`, `OAI_NumberTheory_Transcendence_Arith_Scl_liftLt`, `OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841`, `OAI_NumberTheory_Transcendence_Arith_TransferLaws_assembled`, `OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled_s841`, `OAI_NumberTheory_Transcendence_Compiler_Samples_Resolves_mono`, `OAI_NumberTheory_Transcendence_Compiler_Samples_covered_of_hyperplanes`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_258`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_258_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_373`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_373_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_378`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_378_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_54`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_54_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_576`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_576_s841`, `OAI_NumberTheory_Transcendence_Shared_GenericPoint_Internal_enter`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_BoundCore_le_of_zeros`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_apply`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_comp`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq_const`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_optionMap`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_order_le`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_order_lt`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_some`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_add`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_comp`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_dense`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_mono`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_neg`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_optionElim`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sum`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sumElim`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_test_zero`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_comp`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_ite`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_neg`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_optionElim`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_prod_sign`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_mem_contents`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_prod_contents`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_total_contents`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Test_imp`, `OAI_NumberTheory_Transcendence_Tensor_WireGeometry_MetricResults_assembled` and `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled_s841`.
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
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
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
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.InfiniteSum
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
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
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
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
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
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
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.QuasiFinite.Basic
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
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructible
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Basic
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
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UnitInterval
import Definitions.hex_8d.hex_bb.Def_HoffmanBasis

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

section Krull

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem eventually_krull_apply_eq {x : E} (hx : IsAlgebraic F x)
    (g : Gal(E/F)) : ∀ᶠ h : Gal(E/F) in 𝓝 g, h x = g x := by
  let L := adjoin F {x}
  have : FiniteDimensional F L := adjoin.finiteDimensional hx.isIntegral
  have ht : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using
      (continuous_id'.const_mul g⁻¹).tendsto g
  filter_upwards [ht.eventually (L.fixingSubgroup_isOpen.mem_nhds (L.fixingSubgroup.one_mem))]
    with h hh
  have hfix : g.symm (h x) = x :=
    (L.mem_fixingSubgroup_iff _).mp hh x (mem_adjoin_simple_self F x)
  exact g.symm.injective (by rw [hfix, g.symm_apply_apply])

end Krull

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

section Instances

variable {L M : Type*} [Field L] [CharZero L] [Field M] [CharZero M]
  (S T : IntermediateField ℚ L) [NumberField S] [NumberField T]

instance numberField_bot : NumberField (⊥ : IntermediateField ℚ L) :=
  NumberField.of_module_finite ℚ _

end Instances

/-! ### Number fields inside `ℂ` -/

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Punctured
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

lemma exists_open_convex_of_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∃ t ⊆ s, IsOpen t ∧ Convex ℝ t ∧ a ∈ t ∧ b ∈ t := by
  have hc : IsCompact (segment ℝ a b) := Path.range_segment a b ▸
    isCompact_range (Path.segment a b).continuous
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_thickening_subset_open hs h
  exact ⟨_, hsub, Metric.isOpen_thickening, (convex_segment ..).thickening δ,
    Metric.self_subset_thickening hδ _ (left_mem_segment ..),
    Metric.self_subset_thickening hδ _ (right_mem_segment ..)⟩

lemma isOpen_segment_subset (hs : IsOpen s) :
    IsOpen {p : E × E | segment ℝ p.1 p.2 ⊆ s} := by
  refine isOpen_iff_mem_nhds.mpr fun _ hp => ?_
  obtain ⟨t, hsub, ho, hc, ha, hb⟩ := exists_open_convex_of_segment_subset hs hp
  exact mem_of_superset ((ho.prod ho).mem_nhds ⟨ha,hb⟩) fun p hp =>
    (hc.segment_subset hp.1 hp.2).trans hsub

lemma eventually_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∀ᶠ c in 𝓝 b, segment ℝ a c ⊆ s :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_segment_subset hs).eventually_mem h)

end segments

/-! ## Punctured line -/

/-! ## Direct paths -/

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}

/-! ## Quantitative geometry -/

/-- Basic sizes for the punctures, in terms of one parameter `R`. -/
structure Geometry (A : Finset ℂ) (R : ℝ) : Prop where
  large : 100 ≤ R
  card_le : (A.card : ℝ) ≤ R
  norm_le {a : ℂ} : a ∈ A → ‖a‖ ≤ R / 4
  sep {a b : ℂ} : a ∈ A → b ∈ A → a ≠ b → 4 / R ≤ dist a b

/-! ## Localization packet -/

/-- A generous polynomial overhead in the basic geometry parameter. -/
def overhead (R : ℝ) : ℝ := R ^ 200

/-- Radius of a larger core, for testing growth. -/
def testRadius (R X : ℝ) : ℝ := Real.exp (overhead R * X)

section
variable {M : Type*}

/-- `P` is a polynomial function of degree at most `n`,
in the sense of an ordinary linear combination of monomials. -/
def Poly [AddCommMonoid M] [Module ℂ M] (n : ℕ) (P : ℂ → M) : Prop :=
  ∃ f : ℕ → M, ∀ z, P z = ∑ i ∈ Finset.range (n + 1), z ^ i • f i

end

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]

attribute [simp] mat_inv inv_mat

/-- Inverse change of coordinates. -/
def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv

/-- Change coordinates on the output and input of a linear map. -/
def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv

end Coord

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_TaylorSeries
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor series (formal) of a holomorphic function

`OAI.NumberTheory.Transcendence.taylorSeries x f` is a `PowerSeries ℂ`, the series whose
evaluation at `z - x` is supposed to give `f z`. This is the same
convention as `HasFPowerSeriesAt`, in the case of scalar-valued functions
of one variable. This file establishes the connection with that Mathlib
API, and the basic algebra, differentiation, order, Cauchy bounds etc.
We provide e.g. `taylorSeries_mul` for multiplicativity on `AnalyticAt`
functions and also a bundled algebra morphism `taylorSeriesHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter PowerSeries Metric
open scoped Topology

/-- Taylor series at a point. Canonical interpretation for analytic functions. -/
def taylorSeries (x : ℂ) (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial

variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}

lemma coeff_taylorSeries (x f) (n : ℕ) :
    coeff n (taylorSeries x f) = iteratedDeriv n f x / n.factorial :=
  coeff_mk ..

@[simp] lemma constantCoeff_taylorSeries (x f) :
    constantCoeff (taylorSeries x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries]
  simp

@[simp] lemma coeff_one_taylorSeries (x f) :
    coeff 1 (taylorSeries x f) = deriv f x := by
  simp [coeff_taylorSeries]

lemma taylorSeries_congr (h : f =ᶠ[𝓝 x] g) : taylorSeries x f = taylorSeries x g := by
  ext
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq]

@[simp] lemma taylorSeries_const (x c) :
    taylorSeries x (fun _ => c) = C c := by
  ext n
  cases n <;> simp [coeff_taylorSeries, coeff_C, iteratedDeriv_const]

@[simp] lemma taylorSeries_zero (x) : taylorSeries x 0 = 0 :=
  (taylorSeries_const x 0).trans (map_zero _)
@[simp] lemma taylorSeries_one (x) : taylorSeries x 1 = 1 :=
  (taylorSeries_const x 1).trans (map_one _)

@[simp] lemma taylorSeries_id (x) :
    taylorSeries x id = X + C x := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_id, map_add, coeff_X, coeff_C]
  match n with
  | 0 | 1 | _ + 2 => simp

@[simp] lemma taylorSeries_fun_id (x) :
    taylorSeries x (fun z => z) = X + C x := taylorSeries_id x

@[to_fun taylorSeries_fun_add]
lemma taylorSeries_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f + g) = taylorSeries x f + taylorSeries x g := by
  ext
  simp only [coeff_taylorSeries, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, map_add, add_div]

@[to_fun taylorSeries_fun_mul]
lemma taylorSeries_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f * g) = taylorSeries x f * taylorSeries x g := by
  -- As in UpperHalfPlane.qExpansion_mul
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]

@[to_fun taylorSeries_fun_pow]
lemma taylorSeries_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (f ^ n) = taylorSeries x f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, taylorSeries_mul (hf.pow n) hf, ih, pow_succ]

lemma taylorSeries_deriv (x f) :
    taylorSeries x (deriv f) = PowerSeries.derivative ℂ (taylorSeries x f) := by
  ext n
  rw [coeff_taylorSeries, coeff_derivative, coeff_taylorSeries, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_succ]
  field_simp

@[to_fun taylorSeries_fun_inv]
lemma taylorSeries_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x f⁻¹ = (taylorSeries x f)⁻¹ := by
  apply left_inv_eq_right_inv _ (PowerSeries.mul_inv_cancel _ (by simpa))
  rw [← taylorSeries_mul (hf.inv hn) hf, ← taylorSeries_one x]
  refine taylorSeries_congr ?_
  filter_upwards [hf.continuousAt.eventually_ne hn] with _ h using inv_mul_cancel₀ h

@[to_fun taylorSeries_fun_div]
lemma taylorSeries_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (f / g) = taylorSeries x f * (taylorSeries x g)⁻¹ := by
  rw [div_eq_mul_inv, taylorSeries_mul hf (hg.inv hn), taylorSeries_inv hg hn]

@[to_fun taylorSeries_fun_prod]
lemma taylorSeries_prod {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∏ i ∈ s, f i) = ∏ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      taylorSeries_mul h.1 (s.analyticAt_prod h.2), ih h.2]

@[to_fun taylorSeries_fun_sum]
lemma taylorSeries_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∑ i ∈ s, f i) = ∑ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylorSeries_add h.1 (s.analyticAt_sum h.2), ih h.2]

open scoped NNReal ENNReal

/-! ## Composition -/

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- Number of input jets processed to produce `m` output jets. -/
def len (m : ℕ) : ℕ → ℕ
  | 0 => m
  | t+1 => 2 * len m t

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Adelic_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

-- Kept local; one may re-enable in client code.
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
attribute [local instance] primes_fact

/-- Algebraic closure of the corresponding completion of ℚ.
Reduces to `ℂ`/`PadicAlgCl` when the place has constructor form. -/
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val

/-- Completed algebraic closure; reduces to `ℂ`/`PadicComplex`.
As usual with Mathlib's completion, watch out for diamonds for `SMul ℚ` and
`Algebra ℤ`. E.g., `eval₂` with `Int.castRingHom` may work better than `aeval`
for integer coefficients. -/
abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]

section
variable (p : Option Nat.Primes)

instance instNontriviallyNormedFieldClosureAt : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
instance instNontriviallyNormedFieldCompletedAt : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance

instance instCharZeroClosureAt : CharZero (closureAt p) := by cases p <;> infer_instance
instance instCharZeroCompletedAt : CharZero (completedAt p) := by cases p <;> infer_instance

instance instIsAlgClosedClosureAt : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
instance instIsAlgClosedCompletedAt : IsAlgClosed (completedAt p) := by cases p <;> infer_instance

instance instCompleteSpaceCompletedAt : CompleteSpace (completedAt p) := by cases p <;> infer_instance

instance instNormedAlgebraClosureAtCompletedAt : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance

lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance

end

/-- Embeddings into algebraic closures of completions of ℚ. -/
structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom

def abv : AbsoluteValue K ℝ := NumberField.place v.hom

@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl

lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

/-- For losses at archimedean places only. -/
def arch (c : ℝ) : ℝ := if v.base = none then c else 0

@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]

lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl

def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩

section
variable (f : K →+* L) (w : Emb L)

@[simp] lemma base_comap : (w.comap f).base = w.base := rfl

@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl

@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl

end

/-- The domain of monotonicity we use: place costs dominated by summable functions
on rational places. -/
def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base

end Emb

end

namespace Emb

/-! ## A linear summation functional -/

open Filter Topology

section
variable {ι : Type*} (l : Filter ι) [l.NeBot]

lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)

def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose

lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h

lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx

end

/-! ## Restricting embeddings -/

open scoped BigOperators

section

variable {E F A : Type*} [Field E] [Field F] [Field A]

/-- An embedding into an algebraically closed field extends across an algebraic extension. -/
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩

lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]

lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]

end

/-! ## Local mean via finite subextensions -/

variable (K : Type*) [Field K] [CharZero K]

structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field

namespace Stage

variable {K}

instance instNumberFieldSubtypeMemIntermediateFieldRatField (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd

instance instNonempty : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩

instance instPreorder : Preorder (Stage K) := Preorder.lift field

instance instIsDirectedOrder : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩

lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)

variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]

def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose

lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x

variable [CharZero A]

def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm

lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩

lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)

end Stage

variable [Algebra.IsAlgebraic ℚ K]

/-- Averaging over all embeddings at a fixed rational place.

For each finite subextension we average over one lift of each of its embeddings.
Pass to an ultrafilter limit over finite subextensions, giving a mean on bounded
functions. Extend linearly without any requirements to all functions.
-/
def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))

variable {K} {p : Option Nat.Primes}

lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)

/-- The local mean agrees with the usual probability on embeddings of any number
field in K. -/
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm

/-! ## Global mean -/

/-- Contribution at the rational place p. -/
@[expose] def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))

lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl

variable (K) in
/-- A linear functional summing local means whenever these are summable. -/
def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))

lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)

end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light.mono (hg : light g) (h : ∀ v, |f v| ≤ |g v|) : light f := by
  obtain ⟨G, hG, hb⟩ := hg
  exact ⟨G, hG, fun v ↦ (h v).trans (hb v)⟩

lemma light.comp_base {g : Option Nat.Primes → ℝ} (hg : Summable g) :
    light (fun v : Emb K ↦ g v.base) :=
  ⟨_, hg.abs, fun _ ↦ le_rfl⟩

lemma light_zero : light (fun _ : Emb K ↦ (0 : ℝ)) := light.comp_base summable_zero

lemma light.add (hf : light f) (hg : light g) : light (fun v ↦ f v + g v) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  exact ⟨_, hF.add hG, fun v ↦
    (abs_add_le _ _).trans (add_le_add (hF' v) (hG' v))⟩

lemma light.neg (hf : light f) : light (fun v ↦ -f v) :=
  hf.mono fun _ ↦ (abs_neg _).le

lemma light.sub (hf : light f) (hg : light g) : light (fun v ↦ f v - g v) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma light.bounded (hf : light f) : ∃ C, ∀ v, |f v| ≤ C := by
  obtain ⟨F, hF, hb⟩ := hf
  exact ⟨_, fun v ↦ (hb v).trans ((le_abs_self _).trans
    (hF.abs.le_tsum _ (fun _ _ ↦ abs_nonneg _)))⟩

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

section

variable {f g : (K →+* closureAt p) → ℝ}

lemma localMean_abs_le {b : ℝ} (h : ∀ σ, |f σ| ≤ b) : |localMean K p f| ≤ b :=
  abs_le.mpr (localMean_mem_Icc (fun σ ↦ abs_le.mp (h σ)))

@[simp] lemma localMean_const (a : ℝ) : localMean K p (fun _ ↦ a) = a :=
  let h := localMean_mem_Icc (p := p) (K := K) (f := fun _ ↦ a) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  le_antisymm h.2 h.1

end

variable {f g : Emb K → ℝ}

lemma light.hasSum (hf : light f) : HasSum (fun p ↦ contribution p f) (mean K f) := by
  obtain ⟨F, hF, hb⟩ := hf
  have hs : Summable (fun p ↦ contribution p f) :=
    hF.of_norm_bounded (fun p ↦ localMean_abs_le (fun σ ↦ hb ⟨p, σ⟩))
  rw [mean_eq_of_hasSum hs.hasSum]
  exact hs.hasSum

lemma contribution_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ contribution p f := by
  obtain ⟨c, hc⟩ := hf.bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (b := c) (fun σ ↦
    ⟨h ⟨p, σ⟩, (le_abs_self _).trans (hc ⟨p, σ⟩)⟩)).1

lemma mean_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean K f :=
  hf.hasSum.nonneg (fun _ ↦ contribution_nonneg hf h)

lemma mean_mono (hf : light f) (hg : light g) (h : ∀ v, f v ≤ g v) :
    mean K f ≤ mean K g := by
  rw [← sub_nonneg, ← map_sub]
  exact mean_nonneg (hg.sub hf) (fun v ↦ sub_nonneg.mpr (h v))

lemma mean_eq_of_supported (p : Option Nat.Primes) (h : ∀ v, v.base ≠ p → f v = 0) :
    mean K f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := by
  rw [← contribution_apply]
  refine mean_eq_of_hasSum (hasSum_single p (fun q hq ↦ ?_))
  rw [contribution_apply, show (fun σ ↦ f ⟨q, σ⟩) = 0 from funext (fun _ ↦ h _ hq), map_zero]

/-! Linearity lemmas in lambda style -/

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_Degree
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree for families of algebraic numbers

The tuples need not be finite so long as their range is, allowing for example
families of all coefficients of sparse polynomials.

In applications over subfields of ℂ one may find
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`
helps align `Algebra ℚ` instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

variable {ι κ : Type*}

section

variable {α β γ : Type*} {x : ι → α}

lemma finiteRange_map (hx : (Set.range x).Finite) (f : α → β) :
    (Set.range (fun i ↦ f (x i))).Finite := by
  rw [← Function.comp_def, Set.range_comp]
  exact hx.image _

lemma finiteRange_map_iff {f : α → β} (hf : Function.Injective f) :
    (Set.range (fun i ↦ f (x i))).Finite ↔ (Set.range x).Finite := by
  refine ⟨fun h ↦ ?_, fun hx ↦ finiteRange_map hx _⟩
  rw [← Function.comp_def, Set.range_comp] at h
  exact h.of_finite_image hf.injOn

lemma finiteRange_option (hx : (Set.range x).Finite) (a : α) :
    (Set.range (fun i ↦ Option.elim i a x)).Finite := by
  rw [Option.range_elim]
  exact hx.insert _

end

open IntermediateField

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}

/-- The field generated by the family over ℚ. -/
def jointField (x : ι → K) : IntermediateField ℚ K := adjoin ℚ (Set.range x)

lemma mem_jointField (x : ι → K) (i : ι) : x i ∈ jointField x :=
  subset_adjoin ℚ _ ⟨i, rfl⟩

/-- The family considered as living in its own field. -/
def jointRep (x : ι → K) (i : ι) : jointField x := ⟨x i, mem_jointField x i⟩

@[simp] lemma coe_jointRep (x : ι → K) (i : ι) : (jointRep x i : K) = x i := rfl

lemma finiteRange_jointRep (h : (Set.range x).Finite) :
    (Set.range (jointRep x)).Finite :=
  (finiteRange_map_iff Subtype.val_injective).mp h

lemma jointField_map (f : K →ₐ[ℚ] L) (x : ι → K) :
    jointField (fun i ↦ f (x i)) = (jointField x).map f := by
  rw [jointField, ← Function.comp_def, Set.range_comp]
  exact (adjoin_map ℚ _ _).symm

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]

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

lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)

lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)

lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)

@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)

lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)

open Filter

lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩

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

lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)

lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le

lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]

lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Place_Padic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

instance instNonempty : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩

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

end PPlace

namespace FinPlace

open scoped nonZeroDivisors

theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩

open IsDedekindDomain

lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]

lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))

end FinPlace

namespace PPlace

variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)

lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Place_Product
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.localMean_const
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj

@[to_additive]
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]

lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx

lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]

end Place

open Function

section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}

lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))

lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl

lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))

lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)

end

namespace Emb

attribute [local instance] primes_fact

/-- Place induced by an embedding. -/
def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place

@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)

@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)

lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff

lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim

variable {E : Type*} [Field E]

lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp

variable [CharZero E] [Algebra.IsAlgebraic ℚ E]

lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)

lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)

end Emb

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/

section
noncomputable section


open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

variable (v : Place K)

/-- Local sup of a tuple (intended for finite range). -/
def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)

@[simp] lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]

variable {x : ι → K}

lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i

lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr

lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)

lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩

lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))

lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))

lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)

lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]

lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i

lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])

lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm

lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]

lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring

end Place

variable {x : ι → K}

namespace Emb

variable {E : Type*} [Field E]

lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

end Emb

lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_PowerSeries
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height of polynomial expressions in power series

If a family of power series has joint affine height through degree n at most
A + Bn, applying integer polynomials of degree d costs (apart from archimedean
overheads) dA + Bn times the appropriate harmonic factor on the second term:
instead of d separate charges for a full through-degree-n list, sort the
orders of the participating coefficients. Their sum is at most n.

Includes local and global versions.
-/

section
noncomputable section

open Finset

namespace OAI.NumberTheory.Transcendence.Arith

open Real

variable {ι κ K : Type*}

open Emb
variable [Field K]

/-- The joint coefficients through degree n (inclusive). -/
def jetCoeffs (n : ℕ) (x : ι → PowerSeries K) : ι × Fin (n+1) → K :=
  fun t => PowerSeries.coeff t.2 (x t.1)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

end rank

section small

variable [NormedField K]

theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le

theorem norm_add_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1) := by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _ := by
      simpa only [mul_add, mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le

theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]

theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)

end small

section near

variable [NormedField K] [Fintype n]

namespace Near

variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}

theorem error_arithmetic (a b e f d : ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2 := by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_L_Tape
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic jet programs (§L.3 of paper 1)

This file defines the matrix of a program of "sandwiches" over a commutative
ring. The program is specified by length multipliers, centers (one chain per
sandwich), and a sequence of power series matrices called stations. All
bases are explicit. With a memory factor we take the order jet-state-memory
and say explicitly how to view the same matrix in the layout for a sensor.

Convention: Represent a finite jet wherever it is based by the **global**
coefficients of the unique polynomial representative in the length bound.
Thus the forward step in continuation shortens a polynomial by taking its
remainder mod `(X-x)^m`.

Here and throughout the jet theory matrices act on columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open scoped Kronecker

/-! ## Sequences of matrices -/

variable {K L X Y : Type}



/-! ## Polynomial operations -/

/-- Polynomial re-expansion. `q` coefficients at the old center →
first `p` coefficients at the new center, displacement `x`. -/
def shiftMatrix [Semiring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j => (j.val.choose i.val : K) * x ^ (j.val - i.val)

/-- Apply a power series matrix to vector polynomials, reading the
output through length `p`. -/
def conv [Semiring K] (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin p × Y) (Fin q × X) K :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val
    then PowerSeries.coeff (i.1.val - j.1.val) (F i.2 j.2)
    else 0

/-! ## The tape -/

/-! ## Memory layout -/

def layout {I J P Q : Type}
    (A : Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)


/-! ## Functoriality -/

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Factor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rank factorizations

* Factor a matrix through scalars indexed by any finite set of sufficient size
  (`LowRank.factor`, and `LowRank.factor_small` controlling the factors).
* Select a maximal minor; both corresponding row and column expansions
  have coefficients bounded by 1.
* Rank lower bound witness: a two-sided operation producing an identity.
* The `basisMap` for an index function and extensions by zero.
* Applications to block diagonals.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q K : Type*} {A : Matrix m n K}

section basisMap

section

variable (K) [Zero K] [One K]

open Classical in
/-- Matrix sending basis vector `j` to basis vector `f j`. -/
def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f

theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, one_apply, id_eq]
  congr

@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, one_apply]; rfl

end

section

variable [Semiring K]

theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [mul_apply, basisMap_apply]

theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [mul_apply, basisMap_apply]

theorem submatrix_eq [Fintype m] [Fintype n] (A : Matrix m n K) (f : p → m) (g : q → n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g := by
  rw [mul_basisMap, basisMap_transpose_mul]; rfl

theorem basisMap_comp (K : Type*) [Semiring K] [Fintype n] (f : n → m) (g : p → n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g := by
  rw [mul_basisMap]
  rfl

variable {f : m → p}

theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, one_apply, hf.eq_iff]

variable [Fintype m]

theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]

end

end basisMap

theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X : Matrix p n K, B * X = A := by
  constructor
  · intro h
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff] at h
    change ∀ i, ∃ x, B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ, Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X, rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

section rank

variable [Field K] [Fintype n] [Fintype p]

theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩

end rank

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

variable (G : Coord m n K)

@[simp] theorem symm_mat : G.symm.mat = G.inv := rfl
@[simp] theorem symm_inv : G.symm.inv = G.mat := rfl
@[simp] theorem symm_symm : G.symm.symm = G := rfl

variable (K) in
/-- Coordinate change attached to a bijection; sends basis vector
`i` to basis vector `e i`. -/
@[simps]
def perm (e : n ≃ m) : Coord m n K where
  mat := basisMap K e
  inv := basisMap K e.symm
  mat_inv := by intro; rw [← basisMap_comp]; simp
  inv_mat := by intro; rw [← basisMap_comp]; simp

variable (K m) in
def refl : Coord m m K := perm K (.refl _)

@[simp]
theorem perm_symm (e : n ≃ m) : (perm K e).symm = perm K e.symm := rfl

@[simp] theorem refl_mat [DecidableEq m] : (refl K m).mat = 1 := basisMap_id _
@[simp] theorem refl_inv [DecidableEq m] : (refl K m).inv = 1 := basisMap_id _
@[simp] theorem refl_symm : (refl K m).symm = refl K m := rfl

variable (H : Coord p q K)

@[simp] theorem refl_change (A : Matrix m n K) :
    (refl K m).change (refl K n) A = A := by
  classical
  simp [change]

theorem change_mul_mat (A : Matrix n q K) :
    G.change H A * H.mat = G.mat * A := by
  classical
  rw [change, Matrix.mul_assoc, inv_mat, Matrix.mul_one]

theorem change_eq_iff_comm (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ G.mat * A = B * H.mat := by
  classical
  constructor
  · rintro rfl; rw [change_mul_mat]
  · intro h; rw [change, h, Matrix.mul_assoc, mat_inv, Matrix.mul_one]

@[simp]
theorem change_one [DecidableEq m] [DecidableEq n] :
    G.change G 1 = 1 := by simp [change]

theorem change_mul (J : Coord r s K) (A : Matrix n q K) (B : Matrix q s K) :
    G.change J (A * B) = G.change H A * H.change J B := by
  rw [change_eq_iff_comm, Matrix.mul_assoc, change_mul_mat, ← Matrix.mul_assoc _ _ B,
      ← Matrix.mul_assoc, change_mul_mat]

@[simp] theorem change_zero : G.change H 0 = 0 := by simp [change]

variable [Semiring L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

@[simps]
def map (σ : F) : Coord m n L where
  mat := G.mat.map σ
  inv := G.inv.map σ
  mat_inv := by intro; rw [← Matrix.map_mul, mat_inv, Matrix.map_one] <;> simp
  inv_mat := by intro; rw [← Matrix.map_mul, inv_mat, Matrix.map_one] <;> simp

end

section

variable [CommSemiring K]

def toLinearEquiv (G : Coord m n K) : (n → K) ≃ₗ[K] (m → K) :=
  LinearEquiv.ofLinearMap G.mat.mulVecLin G.inv.mulVecLin
    (by classical rw [← mulVecLin_mul, mat_inv, mulVecLin_one])
    (by classical rw [← mulVecLin_mul, inv_mat, mulVecLin_one])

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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_Arithmetic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cutting an arc

* Galois covariance and height of `sandwich` and its cut version `square`.
* Estimates and transport support for `square`.

This uses the harmonic cost bound on height after polynomial operations
on power series: it is crucial not to lose a full factor of the degree.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Arith Curves.Continuation
open scoped Kronecker

variable {ι J : Type}
  [DecidableEq ι]
  [Fintype ι]
  [DecidableEq J]
  [Fintype J]
  {k c n a m d : ℕ}
  [NeZero n]

def jetCost (c d m : ℕ) : ℝ :=
  (d : ℝ) + d + m + ((d : ℝ)*c + c * m * (1 + Real.log d))

end OAI.NumberTheory.Transcendence.Arc
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_Orbit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of conjugate families

One often has a good bound on the orbit of the **range** of a family under Galois,
but only a much worse bound on the orbit of the tuple itself (= joint degree).

* `affineHeight_allConjugates`: height bound for *all conjugates jointly*, paying
  only the size of the orbit of the range.
* `Emb.abv_le_conjugateRanges`: local size bound with the same loss.
* `ncard_conjugateRanges_le`: an easy way to bound this loss by a subgroup index.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open IntermediateField

variable {K ι : Type*} [Field K] [CharZero K] {x : ι → K}

/-- Galois orbit of a tuple. -/
def conjugateTuples (x : ι → K) : Set (ι → K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ fun i ↦ g (x i))

/-- Galois orbit of the **range** of a tuple. -/
def conjugateRanges (x : ι → K) : Set (Set K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ Set.range (fun i ↦ g (x i)))

/-- All the conjugate tuples, jointly. -/
def allConjugates (x : ι → K) (p : Gal(K/ℚ) × ι) : K :=
  p.1 (x p.2)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic gauges

Elementary norm and determinant-cost formalism common to

* the adelic estimates in the growing-cover argument (Paper 1 §R),
* the Minkowski arguments for number fields (in particular Paper 6).

We work on finite-dimensional vector spaces over a field with a system
of absolute values and product formula. Two important instances:

* places of a number field (local degrees, natural logs);
* all local embeddings of an algebraic extension of ℚ, using an integration
  functional, to avoid fixing fields of definition.

Both norms and local determinant costs are defined on the space over the
base field itself, **without** extending scalars to completions.

No inner products, lattices, or measures on the vector spaces are needed to
define the costs here. This is a technical adaptation for proofs of estimates
and is not how targets such as subspace-theorem conclusions are defined.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

/-- A family of absolute values; `P` determines `K`. -/
class System (P : Type*) (K : outParam (Type*)) [outParam (Field K)] where
  /-- Normalized absolute values. -/
  abv : P → AbsoluteValue K ℝ
  /-- Mark the archimedean places. -/
  IsArch : P → Prop
  nonarch (v : P) : ¬ IsArch v → IsNonarchimedean (abv v)
  /-- Weighted sum (or integral); used on light functions only. -/
  mean : (P → ℝ) → ℝ
  /-- Class of functions on which we integrate. -/
  light : (P → ℝ) → Prop

export System (abv IsArch mean)

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Class of functions on which we integrate. -/
abbrev Light (f : P → ℝ) : Prop := System.light f

/-- A cost paid at infinity only. -/
def arch (v : P) (c : ℝ) : ℝ := if IsArch v then c else 0

/-- The mean is positive and linear (on light functions). Product formula.
Only needed in proofs, not definitions; in particular local results do not
require this class. -/
class Laws (P : Type*) {K : outParam (Type*)} [outParam (Field K)] [outParam (System P K)] : Prop where
  light_arch (c : ℝ) : Light fun v : P => arch v c
  light_log (x : K) : Light fun v : P => log (abv v x)
  light_of_le {f g : P → ℝ} (hg : Light g)
    (h : ∀ v, |f v| ≤ |g v|) : Light f
  light_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    Light fun v => f v + g v
  light_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    Light fun v => c * f v
  mean_arch (c : ℝ) : mean (fun v : P => arch v c) = c
  product_formula (x : K) : mean (fun v : P => log (abv v x)) = 0
  mean_mono {f g : P → ℝ} (hf : Light f) (hg : Light g)
    (h : ∀ v, f v ≤ g v) : mean f ≤ mean g
  mean_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    mean (fun v => c * f v) = c * mean f

/-! ## Gauges -/

/-- Unbundled seminorm, at a place. The norms and absolute values are
written as functions; there is no change to any global instances on `V`
or the field when varying the place `v`. -/
structure IsSeminorm (v : P) (g : V → ℝ) : Prop where
  nonneg (x) : 0 ≤ g x
  add_le (x y) : g (x + y) ≤ g x + g y
  smul (a : K) (x) : g (a • x) = abv v a * g x
  nonarch : ¬ IsArch v → IsNonarchimedean g

/-- Local gauge: a seminorm for which all linear forms are bounded.
In particular a norm; plain nondegeneracy would not suffice (over an
incomplete base field). -/
structure IsGauge (v : P) (g : V → ℝ) : Prop extends IsSeminorm v g where
  bound (f : V →ₗ[K] K) : ∃ C : ℝ, ∀ x, abv v (f x) ≤ C * g x

/-- Global gauge: family of seminorms with a light bound for each
element and each linear form. Equivalently in finite dimension with `Laws`, the
norms are comparable to the sup norm in fixed coordinates, up to
`exp` of a light cost. -/
structure Good (g : P → V → ℝ) : Prop where
  seminorm (v) : IsSeminorm v (g v)
  upper (x) : ∃ E, Light E ∧ ∀ v, g v x ≤ exp (E v)
  lower (f : V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x, abv v (f x) ≤ exp (E v) * g v x

/-- Height (projective convention; natural log). -/
def height (g : P → V → ℝ) (x : V) : ℝ := mean fun v => log (g v x)

variable {ι : Type*}

/-- Local determinant cost with respect to basis `b`, evaluated on
a candidate frame `a`. -/
def frameCost [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b a : Basis ι K V) : ℝ :=
  (∑ i, log (g (a i))) - log (abv v (b.det a))

/-- Local determinant cost with respect to basis `b`. -/
def logDet [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b : Basis ι K V) : ℝ :=
  ⨅ a, frameCost v g b a

/-- The global cost ("λ"). We will prove it can be computed in any
basis. Choice of determinant cost convention at infinity can introduce
`O(n log n)` errors; this definition need not be zero in sup-norm
coordinates.
Intended on finite-dimensional spaces only. -/
def cost (g : P → V → ℝ) : ℝ :=
  if _ : FiniteDimensional K V then mean fun v => logDet v (g v) (Module.finBasis K V)
  else 0

/-! ## Constructions -/

/-- Coordinate sup norm. For empty index sets, relies on Mathlib's
convention that the empty `ℝ` supremum is zero. -/
def sup (v : P) (x : ι → K) : ℝ := ⨆ i, abv v (x i)

/-- Pullback of coordinate sup norm. -/
def test (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : ℝ := sup v (f x)

/-- A quotient gauge, for a surjective map. -/
def quotient (g : V → ℝ) (p : V →ₗ[K] W) (y : W) : ℝ :=
  sInf (g '' {x | p x = y})

/-- Product (sup) gauge on finitely many copies. -/
def copies (g : V → ℝ) (x : ι → V) : ℝ := ⨆ i, g (x i)

/-- Projective tensor gauge, by universal property: the largest
seminorm here bounded on simple tensors by product of norms. -/
def tensor (v : P) (g : V → ℝ) (h : W → ℝ) (z : V ⊗[K] W) : ℝ :=
  sSup { a | ∃ r, IsSeminorm v r ∧ (∀ x y, r (x ⊗ₜ y) ≤ g x * h y) ∧ r z = a }

/-- Every nonzero subspace is detected by some linear form; the bound
is required **only on that subspace**. This condition is stable under
passing to subspaces. -/
def Detect (g : P → V → ℝ) (E : P → ℝ) : Prop :=
  ∀ S : Submodule K V, S ≠ ⊥ →
    ∃ f : V →ₗ[K] K, (∃ x ∈ S, f x ≠ 0) ∧
      ∀ v, ∀ x ∈ S, abv v (f x) ≤ exp (E v) * g v x

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Absolute
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges over algebraic extensions
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

instance instSystemEmb : System (Emb K) K where
  abv := Emb.abv
  IsArch v := v.base = none
  nonarch := Emb.isNonarchimedean
  mean := Emb.mean K
  light := Emb.light

@[simp] theorem abv_emb (v : Emb K) : abv v = v.abv := rfl

@[simp] theorem isArch_emb (v : Emb K) : IsArch v ↔ v.base = none := Iff.rfl

@[simp] theorem arch_emb (v : Emb K) (c : ℝ) : arch v c = v.arch c := by
  simp [arch, Emb.arch]

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.numberField_bot
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Basic gauge calculus
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

@[simp] lemma arch_zero (v : P) : arch v 0 = 0 := by simp [arch]

@[gcongr] lemma arch_mono (v : P) {a b : ℝ} (h : a ≤ b) : arch v a ≤ arch v b := by
  unfold arch
  split <;> [exact h; exact le_rfl]

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

/-- Handy packaging. -/
structure HasMean (f : P → ℝ) (m : ℝ) : Prop where
  light : Light f
  eq : mean f = m

/-! ## Local seminorms -/

/-! ## Local gauges -/

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Det
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.numberField_bot
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local and global determinant cost

* tests (bounds for the determinant of linear forms),
* change of basis and reindexing,
* height bounds and monotonicity,
* pivoting; existence of near-Auerbach bases.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}

/-! ## Evaluation matrices and determinant bounds -/

/-- Matrix testing `x` against `f` (vectors as columns). -/
def evalMatrix {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) : Matrix ι κ L :=
  Matrix.of fun i j => f i (x j)

@[simp]
theorem evalMatrix_apply {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) (i j) :
    evalMatrix f x i j = f i (x j) := rfl

variable [Fintype ι] [DecidableEq ι]

/-! ## Local lower bound -/

section

variable {g : V → ℝ}

@[simp]
theorem frameCost_self (v : P) (g : V → ℝ) (b : Basis ι K V) :
    frameCost v g b b = ∑ i, log (g (b i)) := by simp [frameCost, Basis.det_self]

end

/-! ## Change of basis -/

/-! ## Monotonicity -/

/-! ## Global cost -/

/-! ## Zero and rank one -/

/-! ## The standard sup gauge -/

/-! ## Pivoting -/

open Function (update)

/-- An Auerbach-type estimate, with deterioration factor contained in `ε`. -/
def Auerbach (v : P) (g : V → ℝ) (a : Basis ι K V) (ε : ℝ) : Prop :=
  ∀ x i, abv v (a.repr x i) * g (a i) ≤ exp ε * g x

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Operations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-! ## Contractions -/

/-- Apply a linear form on the left. -/
def evalLeft (f : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap.comp (f.rTensor W)

/-- Apply a linear form on the right. -/
def evalRight (f : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)

@[simp]
theorem evalLeft_tmul (f : V →ₗ[K] K) (x : V) (y : W) :
    evalLeft f (x ⊗ₜ y) = f x • y := by simp [evalLeft]

@[simp]
theorem evalRight_tmul (f : W →ₗ[K] K) (x : V) (y : W) :
    evalRight f (x ⊗ₜ y) = f y • x := by simp [evalRight]

/-! ## Descent to a tensor of quotients -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Exact
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost and exact sequences

For induced gauges (restriction and quotient), the cost of the middle term
is at most the sum of costs, and conversely up to a dimension loss at infinity
(affecting only the archimedean places). The latter uses a pivot exchange argument.

Applications include the `Detect` lower bound and its stability under tensor product.

We also prove the cost formulas for tensor product, dual and copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open Function (Exact Injective Surjective)

variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}

section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}

/-! ## Compatible determinants -/

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Determinants compatible across a short exact sequence. -/
def CompatibleDet (i : U →ₗ[K] V) (p : V →ₗ[K] W) (b : Basis ι K U) (c : Basis κ K W)
    (d : Basis (ι ⊕ κ) K V) : Prop :=
  ∀ (x : ι → U) (y : κ → V), d.det (Sum.elim (i ∘ x) y) = b.det x * c.det (p ∘ y)

/-! ## Upper bound -/

/-! ## Lower bound -/

end

/-! ## Global estimates -/

/-! ## Detection -/

variable {g : P → V → ℝ} {h : P → W → ℝ} {E F : P → ℝ}

/-! ## Tensor detection -/

/-! ## Tensor and related cost formulas -/

variable [Fintype ι] [DecidableEq ι]

/-- Gauges with reference determinant `t` in nearly Auerbach frames. -/
def Framed (v : P) (g : V → ℝ) (b : Basis ι K V) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Basis ι K V, ∃ w : ι → ℝ,
    (∀ i, g (a i) ≤ exp (ε + w i)) ∧
    (∀ x i, abv v (a.repr x i) ≤ exp (ε - w i) * g x) ∧
    (∑ i, w i) - log (abv v (b.det a)) = t

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Pivot
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Pivot bases for a test gauge

A pivot basis consists of vectors mapped to an echelon basis of the test image.
We give an exchange lemma: update one pivot row, changing the basis by rank one.
Applications include

* a Plücker-type bound (all test entries of any pivot basis),
* existence of a small pivot basis locally,
* clipping arguments (controlling costs and rank).

Compare also the existing minor and interpolation lemmas in
`OAI.NumberTheory.Transcendence.MatrixApprox.Factor`, for a normed field/matrix formulation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {I J : Type*}

/-- In a pivot basis all coordinate functionals are among the tests. -/
def Pivot (f : V →ₗ[K] (J → K)) (b : Basis I K V) : Prop :=
  ∀ i, ∃ j, ∀ x, f x j = b.repr x i

/-! ## Determinant bound for free entries -/

/-! ## Tensor tests -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Geometry_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Lcm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Common denominators of low weights

The product of lcm layers `denom m k` captures possible denominators arising by
dividing by positive integers of sum ≤ `m` and count ≤ `k`, or products of up to
`k` distinct positive integers ≤ `m`. It costs only `O(m log(k+1))` bits.

Used e.g. in p-adic logarithm moves with potentially large fixed nilpotence index.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith

open Finset Chebyshev
open Nat (lcmUpto lcmUpto_pos factorization_lcmUpto)

/-- Product of least-common-multiple layers. -/
def denom (m k : ℕ) : ℕ := ∏ i ∈ range k, lcmUpto (m / (i+1))

namespace denom

variable {m k n l : ℕ}

@[simp] theorem zero (m : ℕ) : denom m 0 = 1 := prod_range_zero _
@[simp] theorem one (m : ℕ) : denom m 1 = lcmUpto m := by simp [denom]

end denom
end OAI.NumberTheory.Transcendence.Arith
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local fields: standard instances

Our valued fields are always normed fields (rank-one), avoiding ambiguity in the choice of
valuation. `integers` is the valuation subring of elements of norm at most one; in any
extension of normed fields the valuation rings are canonically algebras.

Conventions:

* **Open `OAI.NumberTheory.Transcendence.Arith.Local` to activate scoped instances**, e.g. automatic
  `IsScalarTower ℚ_[p] _ _`, `NontriviallyNormedField` and `ProperSpace` on intermediate
  fields (the latter for finite extensions), finite dimensionality over `ℚ_[p]` from
  `ProperSpace`.
* In `ℂ_[p]`, opening this namespace fixes Mathlib's diamond on `SMul ℚ`, taking
  the instance from the canonical `Algebra ℚ`. This is **not** defeq to the SMul instance
  from completion. Don't add a `UniformContinuousConstSMul ℚ (Qpbar p)` global instance
  (would enable a conflicting completion module). Also note Mathlib selects `Algebra ℤ`
  (resp. ℕ) on `ℂ_[p]` which agrees in SMul but not algebraMap by definitional equality
  with `Ring.toIntAlgebra` (resp. the analogous instance).
* Whenever a `ℤ_[p]`-algebra structure on a `ℚ_[p]`-algebra A is needed, prefer
  accepting `[Algebra ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]`. This avoids some
  instance diamonds. These are automatic for `Qpbar p`, `ℂ_[p]` and intermediate
  fields. For `Algebra ℤ_[p] (integers A)` these extra instances on A aren't needed.
* For `Algebra` diamonds on intermediate fields, see also
  `attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IsLocalRing

/-- Ring of integers, determined just by the norm (no choice of valuation). -/
def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  NormedField.valuation.valuationSubring

/-- Residue field. -/
abbrev res (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  ResidueField (integers K)

variable (p : ℕ) [Fact p.Prime]

/-- Fixed algebraic closure of the p-adics. -/
abbrev Qpbar := PadicAlgCl p

/-! ### Field instances -/

section IntermediateField
variable {K L M : Type*} [Field K] [NormedField L]
  [Algebra K L] [NormedField M] [NormedAlgebra L M]
  (F : IntermediateField K L)

scoped instance instNormedAlgebraSubtypeMemIntermediateField_solutions : NormedAlgebra F M where
  norm_smul_le x y := norm_smul_le (x : L) y

end IntermediateField

-- Use the same algebra instance as `IntermediateField.algebra'`, rather than going
-- through `SubalgebraClass`, to limit instance diamonds.
scoped instance instNormedAlgebraSubtypeMemIntermediateFieldOfIsScalarTower_solutions {k K L : Type*} [NormedField k] [Field K] [NormedField L] [Algebra K L]
    [SMul k K] [NormedAlgebra k L] [IsScalarTower k K L]
    (F : IntermediateField K L) : NormedAlgebra k F where
  norm_smul_le x y := norm_smul_le x (y : L)

section IntermediateField
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  (F : IntermediateField K L)

scoped instance instNontriviallyNormedFieldSubtypeMemIntermediateField_solutions : NontriviallyNormedField F where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨algebraMap K F x, by rwa [norm_algebraMap']⟩

end IntermediateField

/-! ### Intermediate fields

To enable an inclusion of intermediate fields as a typeclass instance use
`letI := inclusionAlgebra h`. In the p-adic setting the tower over `ℚ_[p]` is automatic.
-/

variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]

/-! ### The valuation ring and its topology -/

@[simp] theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem norm_le_one (x : integers K) : ‖x‖ ≤ 1 := x.prop

theorem norm_coe_le_one (x : integers K) : ‖(x : K)‖ ≤ 1 := x.prop

theorem valuation_integers : Valuation.Integers (R := K) NormedField.valuation (integers K) :=
  Valuation.integer.integers _

theorem isUnit_iff_norm {x : integers K} : IsUnit x ↔ ‖x‖ = 1 :=
  valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm

-- Prioritize over `Valued.integer.norm_coe_unit`, costly to try.
@[scoped simp high]
theorem norm_coe_unit (x : (integers K)ˣ) : ‖((x : integers K) : K)‖ = 1 :=
  isUnit_iff_norm.mp x.isUnit

theorem mem_maximalIdeal_iff_norm {x : integers K} :
    x ∈ maximalIdeal (integers K) ↔ ‖x‖ < 1 :=
  (not_congr isUnit_iff_norm).trans ⟨lt_of_le_of_ne (norm_le_one x), ne_of_lt⟩

theorem residue_eq_zero_iff_norm {x : integers K} :
    residue (integers K) x = 0 ↔ ‖x‖ < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans mem_maximalIdeal_iff_norm

variable (K) in
theorem coe_integers : (integers K : Set K) = Metric.closedBall 0 1 := by
  ext; simp

instance instCompactSpaceSubtypeMemValuationSubringIntegersOfProperSpace [ProperSpace K] : CompactSpace (integers K) :=
  isCompact_iff_compactSpace.mp (show IsCompact (integers K : Set K) from by
    rw [coe_integers]
    exact isCompact_closedBall ..)

section Proper

open scoped NormedField

variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]

theorem proper_arithmetic :
    IsDiscreteValuationRing (integers F) ∧ Finite (res F) := by
  let : Valuation.RankOne (Valued.v (R := F)) :=
    inferInstanceAs (Valuation.RankOne (NormedField.valuation (K := F)))
  exact ((Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := F)).mp (inferInstanceAs (CompactSpace (integers F)))).2

instance instIsDiscreteValuationRingSubtypeMemValuationSubringIntegers : IsDiscreteValuationRing (integers F) := (proper_arithmetic F).1

instance instFiniteRes : Finite (res F) := (proper_arithmetic F).2

end Proper

/-! ### Algebras on valuation rings -/

section Algebras
variable [NormedAlgebra K L]

theorem algebraMap_mem_integers {x : K} :
    algebraMap K L x ∈ integers L ↔ x ∈ integers K := by
  rw [mem_integers, mem_integers, norm_algebraMap']

instance algebraIntegers : Algebra (integers K) (integers L) where
  smul x y := ⟨x.val • y.val, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_integers.mpr x.prop) y.prop⟩
  algebraMap :=
    { toFun := fun x => ⟨algebraMap K L x, algebraMap_mem_integers.mpr x.prop⟩
      map_zero' := Subtype.ext <| map_zero (algebraMap K L)
      map_one' := Subtype.ext <| map_one (algebraMap K L)
      map_add' x y := Subtype.ext <| map_add (algebraMap K L) x.val y.val
      map_mul' x y := Subtype.ext <| map_mul (algebraMap K L) x.val y.val }
  commutes' _ _ := mul_comm ..
  smul_def' x y := Subtype.ext <| Algebra.smul_def (x : K) (y : L)

@[simp]
theorem coe_algebraMap_integers (x : integers K) :
    (algebraMap (integers K) (integers L) x : L) = algebraMap K L x := rfl

@[simp]
theorem coe_smul_integers (x : integers K) (y : integers L) :
    (↑(x • y) : L) = (x : K) • (y : L) := rfl

theorem norm_algebraMap_integers (x : integers K) :
    ‖algebraMap (integers K) (integers L) x‖ = ‖x‖ := norm_algebraMap' L (x : K)

instance instIsLocalHomSubtypeMemValuationSubringIntegersRingHomAlgebraMap : IsLocalHom (algebraMap (integers K) (integers L)) :=
  ⟨fun _ h => isUnit_iff_norm.mpr
    ((norm_algebraMap_integers _).symm.trans (isUnit_iff_norm.mp h))⟩

instance instIsBoundedSMulSubtypeMemValuationSubringIntegers : IsBoundedSMul (integers K) (integers L) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) (y : L)

instance instIsBoundedSMulSubtypeMemValuationSubringIntegers_1 : IsBoundedSMul (integers K) L :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) y

instance instIsTorsionFreeSubtypeMemValuationSubringIntegers : Module.IsTorsionFree (integers K) (integers L) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))

variable [NormedAlgebra K M] [NormedAlgebra L M] [IsScalarTower K L M]

instance instIsScalarTowerSubtypeMemValuationSubringIntegers : IsScalarTower (integers K) (integers L) M :=
  IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply K L M (x : K)

instance instIsScalarTowerSubtypeMemValuationSubringIntegers_1 : IsScalarTower (integers K) (integers L) (integers M) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply K L M (x : K))

end Algebras

/-! ### The p-adic integers -/

section Padic

variable [NormedAlgebra ℚ_[p] K]

/-- Identification of `ℤ_[p]` with `integers ℚ_[p]`.
They are definitionally equal, though not at instances transparency. -/
def equivZp : ℤ_[p] ≃+* integers ℚ_[p] :=
  RingEquiv.refl ℤ_[p]

@[simp] theorem coe_equivZp (x : ℤ_[p]) :
    (equivZp p x : ℚ_[p]) = x := rfl

@[simp] theorem coe_equivZp_symm (x : integers ℚ_[p]) :
    ((equivZp p).symm x : ℚ_[p]) = x := rfl

instance instAlgebraPadicIntSubtypeMemValuationSubringIntegers : Algebra ℤ_[p] (integers K) :=
  Algebra.compHom (integers K) (equivZp p).toRingHom

@[simp] theorem coe_algebraMap_zp_integers (x : ℤ_[p]) :
    (algebraMap ℤ_[p] (integers K) x : K) = algebraMap ℚ_[p] K x := rfl

@[simp] theorem coe_smul_zp_integers (x : ℤ_[p]) (y : integers K) :
    (↑(x • y) : K) = (x : ℚ_[p]) • (y : K) := rfl

instance instIsBoundedSMulPadicIntSubtypeMemValuationSubringIntegers : IsBoundedSMul ℤ_[p] (integers K) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : ℚ_[p]) (y : K)

instance instIsTorsionFreePadicIntSubtypeMemValuationSubringIntegers : Module.IsTorsionFree ℤ_[p] (integers K) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap ℚ_[p] K).injective (congrArg Subtype.val h))

variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]

/-- Residue field of `ℚ_[p]`. -/
def resQpEquiv : res ℚ_[p] ≃+* ZMod p :=
  (ResidueField.mapEquiv (equivZp p).symm).trans PadicInt.residueField

@[simp]
theorem card_res_qp : Nat.card (res ℚ_[p]) = p := by
  rw [Nat.card_congr (resQpEquiv p).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

end Padic

/-! ### Functoriality -/

/-- Restriction of isometric embeddings to rings of integers. -/
def mapInt (f : K →+* L) (hf : Isometry f) : integers K →+* integers L :=
  (f.comp (algebraMap (integers K) K)).codRestrict _ fun x =>
    (hf.norm_map_of_map_zero (map_zero f) (x : K)).le.trans (norm_coe_le_one x)

@[simp]
theorem coe_mapInt (f : K →+* L) (hf : Isometry f) (x : integers K) :
    (mapInt f hf x : L) = f x := rfl

instance instIsLocalHomSubtypeMemValuationSubringIntegersRingHomMapInt (f : K →+* L) (hf : Isometry f) : IsLocalHom (mapInt f hf) := by
  refine ⟨fun x hx => isUnit_iff_norm.mpr ?_⟩
  exact (hf.norm_map_of_map_zero (map_zero f) (x : K)).symm.trans (isUnit_iff_norm.mp hx)

/-- Induced map on residue fields. Use this rather than `algebraMap` to minimize
instance diamonds, especially if specializing to trivial extensions. -/
def mapRes (f : K →+* L) (hf : Isometry f) : res K →+* res L :=
  ResidueField.map (mapInt f hf)

@[simp]
theorem mapRes_residue (f : K →+* L) (hf : Isometry f) (x : integers K) :
    mapRes f hf (residue _ x) = residue _ (mapInt f hf x) := rfl

@[simp]
theorem mapRes_id :
    mapRes (RingHom.id K) isometry_id = RingHom.id (res K) :=
  ResidueField.map_id

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_Action
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local Galois action

The Krull-topological group `GQp p` acts continuously and isometrically on `Qpbar p`,
`ℂ_[p]` and their integer rings. We also define inertia, (geometric) Frobenius representatives,
the unramified part of `Qpbar p`, and the cyclotomic character.

Open `OAI.NumberTheory.Transcendence.Arith.Local` for scoped action instances; see also the header of
`Local.Basic`. For residue fields, combining the action by an element of a subgroup with
`ResidueField.residue_smul` may lead to an instance diamond that commutes definitionally,
but not at instances transparency; you may want to coerce to the ambient group first.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

variable (p : ℕ) [Fact p.Prime]

/-- Absolute Galois group of `ℚ_[p]`. -/
abbrev GQp := Gal(Qpbar p/ℚ_[p])

section Spectral
variable {K L M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [NormedField M] [NormedAlgebra K M]

theorem norm_eq_spectralNorm {x : L} (hx : IsAlgebraic K x) :
    ‖x‖ = spectralNorm K L x := by
  let E := IntermediateField.adjoin K {x}
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  exact (NormedAlgebra.norm_eq_spectralNorm K y).trans (spectralNorm.eq_of_tower y)

theorem norm_algHom_of_isAlgebraic (f : L →ₐ[K] M) {x : L} (hx : IsAlgebraic K x) :
    ‖f x‖ = ‖x‖ := by
  rw [norm_eq_spectralNorm hx, norm_eq_spectralNorm (hx.algHom f)]
  rw [spectralNorm, spectralNorm, minpoly.algHom_eq f f.injective]

theorem isometry_algHom [Algebra.IsAlgebraic K L] (f : L →ₐ[K] M) : Isometry f :=
  AddMonoidHomClass.isometry_of_norm f fun x =>
    norm_algHom_of_isAlgebraic f (Algebra.IsAlgebraic.isAlgebraic x)

scoped instance instIsIsometricSMulAlgEquivOfIsAlgebraic_solutions [Algebra.IsAlgebraic K L] : IsIsometricSMul Gal(L/K) L :=
  ⟨fun g => isometry_algHom g.toAlgHom⟩

end Spectral

/-! ### Isometric actions, completions -/

/-! ### Galois action -/

variable {p}

/-! ### Actions on integers and residue -/

section Integers

variable {G K : Type*} [Group G] [NormedField K] [IsUltrametricDist K]
  [MulSemiringAction G K] [IsIsometricSMul G K]

scoped instance instMulSemiringActionSubtypeMemValuationSubringIntegers : MulSemiringAction G (integers K) where
  smul g x := ⟨g • x.1,
    ((isometry_smul K g).norm_map_of_map_zero (smul_zero g) x.val).le.trans (norm_coe_le_one x)⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g x.val y.val)

@[scoped simp]
theorem coe_action (g : G) (x : integers K) :
    (↑(g • x) : K) = g • (x : K) := rfl

end Integers

/-! ### Inertia and Frobenius -/

variable (p) in
/-- The kernel of the residue action on the algebraic closure. -/
def inertia : Subgroup (GQp p) :=
  (MulAction.toPermHom (GQp p) (res (Qpbar p))).ker

instance instNormalGQpInertia : (inertia p).Normal := by unfold inertia; infer_instance

/-- A lift of geometric Frobenius with respect to `q`: inverse acts by `x ↦ x ^ q`
on residue. -/
def IsGeoFrob (g : GQp p) (q : ℕ) : Prop :=
  ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x ^ q - x‖ < 1

variable {g h : GQp p} {q r : ℕ}

/-! ### Completed intermediate fields -/

section Completed
variable (F : IntermediateField ℚ_[p] (Qpbar p))

/-- Completion, realized inside `ℂ_[p]`. -/
def completed : IntermediateField ℚ_[p] ℂ_[p] :=
  let S := (IsScalarTower.toAlgHom ℚ_[p] F ℂ_[p]).fieldRange
  let T := S.toSubfield.topologicalClosure
  { T with
    algebraMap_mem' := fun x => S.toSubfield.le_topologicalClosure (S.algebraMap_mem x)
    inv_mem' := fun _ hx => T.inv_mem hx }

theorem algebraMap_mem_completed (x : F) : algebraMap F ℂ_[p] x ∈ completed F :=
  subset_closure (Set.mem_range_self x)

scoped instance instNormedAlgebraSubtypeQpbarMemIntermediateFieldPadicPadicComplexCompleted : NormedAlgebra F (completed F) where
  algebraMap := (algebraMap F ℂ_[p]).codRestrict (completed F) (algebraMap_mem_completed F)
  smul x y := ⟨x • y.1, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_completed F x) y.prop⟩
  smul_def' x y := Subtype.ext (Algebra.smul_def x y.1)
  commutes' _ _ := mul_comm ..
  norm_smul_le x y := norm_smul_le x y.1

@[simp]
theorem coe_algebraMap_completed (x : F) :
    (algebraMap F (completed F) x : ℂ_[p]) = algebraMap F ℂ_[p] x := rfl

end Completed

/-! ### G-stable intermediate fields -/

section Action
variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
  [MulSemiringAction (GQp p) L] (F : IntermediateField ℚ_[p] L)
  [IsInvariantSubfield (GQp p) F.toSubfield]

scoped instance instMulSemiringActionGQpSubtypeMemIntermediateFieldPadic : MulSemiringAction (GQp p) F :=
  IsInvariantSubfield.toMulSemiringAction (GQp p) F.toSubfield

@[scoped simp]
theorem coe_smul_gqp (g : GQp p) (x : F) : (↑(g • x) : L) = g • (x : L) := rfl

end Action

/-! ### Unramified extension -/

open IntermediateField

variable (p)

/-- Inertia-fixed field. -/
def unram : IntermediateField ℚ_[p] (Qpbar p) :=
  fixedField (inertia p)

/-! ### Cyclotomic character -/

/-- The p-adic cyclotomic character on `GQp`. -/
def cyc : GQp p →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (Qpbar p) p).comp (MulSemiringAction.toRingAut _ _)

@[fun_prop]
theorem continuous_cyc : Continuous (cyc p) :=
  cyclotomicCharacter.continuous ..

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_Adic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic of normed fields

For an ultrametric normed field, we show that the topology on its valuation ring is adic
(for the ideal generated by any element of norm strictly between 0 and 1). We develop
some Hensel, integrality, DVR and residue APIs.

Open `OAI.NumberTheory.Transcendence.Arith.Local` for scoped instances, e.g. finite-module and
residue algebraicity results; see `Local.Basic`. A reminder about a Mathlib diamond:
when specializing an extension of residue fields `res K → res L` to the self-case,
the quotient `algebraMap` won't be defeq to the identity. Avoid this specialization,
or use `mapRes`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

/-! ### Adic topology -/

variable (p : ℕ) [Fact p.Prime]

/-! ### Integrality -/

/-! ### Residue and rank -/

section Orthogonal

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
  {ι : Type*} {x : ι → integers L}
  (hx : LinearIndependent (res K) (fun i => residue _ (x i)))

include hx

theorem le_norm_sum_of_res (s : Finset ι) (a : ι → K) (i : ι) (hi : i ∈ s) :
    ‖a i‖ ≤ ‖∑ j ∈ s, a j • (x j : L)‖ := by
  classical
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => ‖a j‖) ⟨i, hi⟩
  apply (hmax i hi).trans
  by_contra! h
  have hpos := (norm_nonneg _).trans_lt h
  let b (j : ι) : integers K :=
    if h : j ∈ s then ⟨(a k)⁻¹ * a j, by
      rw [mem_integers, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
      exact hmax _ h⟩ else 0
  have hb j (hj : j ∈ s) : (b j : K) = (a k)⁻¹ * a j := by simp [b, hj]
  have hz : residue _ (∑ j ∈ s, b j • x j) = 0 := by
    have eq : algebraMap (integers L) L (∑ j ∈ s, b j • x j) =
        (a k)⁻¹ • (∑ j ∈ s, a j • (x j : L)) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_smul, ← hb j hj]; rfl
    apply residue_eq_zero_iff_norm.mpr
    change ‖algebraMap (integers L) L _‖ < 1
    rwa [eq, norm_smul, norm_inv, inv_mul_lt_iff₀ hpos, mul_one]
  have hz' : (∑ j ∈ s, residue _ (b j) • residue _ (x j)) = 0 := by
    simp only [Algebra.smul_def, ResidueField.algebraMap_residue, ← map_mul, ← map_sum]
    simpa only [Algebra.smul_def] using hz
  have hb1 : b k = 1 := Subtype.ext <| (hb k hk).trans <| inv_mul_cancel₀ (norm_pos_iff.mp hpos)
  have := linearIndependent_iff'.mp hx s (fun j => residue _ (b j)) hz' k hk
  rw [hb1, map_one] at this
  exact one_ne_zero this

theorem linearIndependent_of_res :
    LinearIndependent K (fun i => (x i : L)) := by
  refine linearIndependent_iff'.mpr fun s a h i hi => ?_
  have := le_norm_sum_of_res hx s a i hi
  simpa [h] using this

variable [FiniteDimensional K L]

omit hx
variable (K L)

omit [FiniteDimensional K L] in
theorem exists_lifted_basis :
    ∃ x : Module.Free.ChooseBasisIndex (res K) (res L) → integers L,
      LinearIndependent (res K) (fun i => residue _ (x i)) := by
  choose x hx using fun i => residue_surjective (Module.Free.chooseBasis (res K) (res L) i)
  exact ⟨x, by simpa only [hx] using (Module.Free.chooseBasis (res K) (res L)).linearIndependent⟩

scoped instance instFiniteDimensionalRes : FiniteDimensional (res K) (res L) := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  have := (linearIndependent_of_res hx).finite
  exact Module.Finite.of_basis (Module.Free.chooseBasis (res K) (res L))

end Orthogonal

section Residue

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]

open IntermediateField

scoped instance (priority := 100) instIsAlgebraicRes [NormedAlgebra K L] [Algebra.IsAlgebraic K L] :
    Algebra.IsAlgebraic (res K) (res L) := by
  constructor
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  let E := adjoin K {(x : L)}
  have : FiniteDimensional K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (x : L)).isIntegral
  let y : integers E := ⟨⟨x, mem_adjoin_simple_self K (x : L)⟩, x.prop⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := res K) (residue _ y)).algHom
    (IsScalarTower.toAlgHom _ _ (res L))

open Polynomial

/-! ### Effect of a dense embedding -/

end Residue

/-! ### Discreteness and the unramified norm condition -/

/-- All nonzero norm values are integral powers of p; in a normed extension of
`ℚ_[p]`, equivalent to p generating the maximal ideal. -/
def UnramNorm (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n

/-! ### Root lifting -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local-global Galois theory: definitions

We encode *pointed* p-adic places of a number field inside `ℂ` via embeddings of
the full `qbar` into `Qpbar p`. The associated Frobenius elements are **geometric**
(inverse acts by a positive power on residue); we do not choose a distinguished one.

See also headers of `Local.Basic` and `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### Restriction to qbar -/

/-! ### Associated local fields and Galois groups -/

variable (K L : IntermediateField ℚ ℂ)

/-! ### Residue cardinality and degree -/

/-! ### Frobenius -/

/-! ### Place relation -/

variable {K L ι}

/-! ### Topological Chebotarev interface -/

scoped instance instFactPrimeValNat_solutions (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_StdEmb
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A complex embedding of the p-adics

To fix matrices over a universal domain, we use a common (arbitrary) complex embedding
of the p-adics. Chosen with enough transcendence degree left over for extending.

No compatibility between different primes is assumed.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local

open Cardinal

variable (p : ℕ) [Fact p.Prime]

theorem mk_padic_le_continuum : #(ℚ_[p]) ≤ 𝔠 := by
  let f : ℚ_[p] → ℚ → ℝ := fun x q => dist x q
  have hf : Function.Injective f := by
    intro x y h
    have H : dist x = dist y :=
      (Padic.denseRange_ratCast p).equalizer (by fun_prop) (by fun_prop) h
    exact dist_eq_zero.mp ((congrFun H y).trans (dist_self _))
  apply (mk_le_of_injective hf).trans
  rw [mk_arrow, mk_real, Cardinal.mkRat, lift_id, lift_id, continuum_power_aleph0]

theorem embed_domain {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (h : #R = 𝔠) : ∃ f : R →+* ℂ, Function.Injective f := by
  let F := FractionRing R
  have hF : #F = 𝔠 := (mk_fractionRing R).trans h
  let L := AlgebraicClosure F
  have hi := (algebraMap F L).injective
  have hL : #L = 𝔠 := by
    apply le_antisymm _ (hF.ge.trans (mk_le_of_injective hi))
    exact (Algebra.IsAlgebraic.cardinalMk_le_max F L).trans
      (max_le hF.le aleph0_le_continuum)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := L) (L := ℂ)
    (aleph0_lt_continuum.trans_eq hL.symm)
    (Cardinal.eq.mp (hL.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp ((algebraMap F L).comp (algebraMap R F)),
    e.injective.comp (hi.comp (IsFractionRing.injective R F))⟩

theorem exists_emb :
    ∃ σ : ℚ_[p] →+* ℂ,
      ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ,
        Function.Injective f ∧ f.comp MvPolynomial.C = σ := by
  have h : #(MvPolynomial ℂ ℚ_[p]) = 𝔠 := by
    rw [MvPolynomial.cardinalMk_eq_max, mk_complex, sup_eq_right.mpr (mk_padic_le_continuum p),
      sup_eq_left.mpr aleph0_le_continuum]
  obtain ⟨f, hf⟩ := embed_domain h
  exact ⟨_, f, hf, rfl⟩

section

/-- A fixed untopological embedding of the p-adic numbers into the complex numbers. -/
def stdEmb : ℚ_[p] →+* ℂ := (exists_emb p).choose

/-- The same embedding restricted to the p-adic integers. -/
@[expose] def stdEmbInt : ℤ_[p] →+* ℂ :=
  (stdEmb p).comp (algebraMap _ _)

end

end OAI.NumberTheory.Transcendence.Arith.Local
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Place_Infinity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_id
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

namespace Place.Infinity

open NumberField.InfinitePlace

variable (v : InfinitePlace K)

def equivMathlib :
    (Place.inf v).Completion ≃ₐ[K] v.Completion where
  __ := (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm
  commutes' _ := rfl

lemma isometry_equivMathlib : Isometry (equivMathlib v) :=
  Isometry.of_dist_eq fun _ _ => rfl

def embedding : (Place.inf v).Completion →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding v).comp (equivMathlib v).toRingEquiv.toRingHom

lemma isometry_embedding : Isometry (embedding v) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding v).comp (isometry_equivMathlib v)

@[simp] lemma embedding_algebraMap (x : K) :
    embedding v (algebraMap K (Place.inf v).Completion x) = v.embedding x :=
  InfinitePlace.Completion.extensionEmbedding_coe v (WithAbs.toAbs v.val x)

@[simp] lemma norm_embedding (x) : ‖embedding v x‖ = ‖x‖ :=
  (isometry_embedding v).norm_map_of_map_zero (map_zero _) x

variable {v}

def ringEquivReal (hv : v.IsReal) : (Place.inf v).Completion ≃+* ℝ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv)

@[simp] lemma coe_ringEquivReal (hv : v.IsReal) (x) :
    (ringEquivReal hv x : ℂ) = embedding v x :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _

def ringEquivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃+* ℂ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)

variable (v)

lemma exists_ofReal :
    ∃ f : ℝ →+* (Place.inf v).Completion, ∀ r, embedding v (f r) = r := by
  rcases v.isReal_or_isComplex with h | h
  · refine ⟨(ringEquivReal h).symm.toRingHom, fun r => ?_⟩
    rw [← coe_ringEquivReal h]
    exact congrArg (fun x : ℝ => (x:ℂ)) ((ringEquivReal h).apply_symm_apply r)
  · exact ⟨(ringEquivComplex h).symm.toRingHom.comp Complex.ofRealHom,
      fun r => (ringEquivComplex h).apply_symm_apply (r:ℂ)⟩

instance instNormedAlgebraRealCompletionInf : NormedAlgebra ℝ (Place.inf v).Completion where
  toAlgebra := (exists_ofReal v).choose.toAlgebra
  norm_smul_le r x := by
    change ‖(exists_ofReal v).choose r * x‖ ≤ _
    rw [norm_mul, ←norm_embedding, (exists_ofReal v).choose_spec, Complex.norm_real]

@[simp] lemma embedding_algebraMap_real (r : ℝ) :
    embedding v (algebraMap ℝ _ r) = r :=
  (exists_ofReal v).choose_spec r

variable {v}

def equivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃ₐ[ℝ] ℂ where
  __ := ringEquivComplex hv
  commutes' := embedding_algebraMap_real v

lemma isometry_equivComplex (hv : v.IsComplex) : Isometry (equivComplex hv) :=
  isometry_embedding v

@[simp] lemma norm_equivComplex (hv : v.IsComplex) (x) :
    ‖equivComplex hv x‖ = ‖x‖ :=
  norm_embedding _ _

@[simp] lemma equivComplex_algebraMap (hv : v.IsComplex) (x : K) :
    equivComplex hv (algebraMap K _ x) = v.embedding x :=
  embedding_algebraMap _ _

end Place.Infinity

/-- A chosen square root of -1. -/
@[ext] structure RootI (K : Type*) [Field K] where
  val : K
  sq : val ^ 2 = -1

namespace RootI
open NumberField.InfinitePlace

variable (i : RootI K) (v : InfinitePlace K)
include i

section
omit i
variable {A B : Type*} [Field A] [Field B]

def map (f : A →+* B) (j : RootI A) : RootI B where
  val := f j.val
  sq := by rw [← map_pow, j.sq, map_neg, map_one]

@[simp] lemma val_map (f : A →+* B) (j : RootI A) :
    (j.map f).val = f j.val := rfl

end

omit [NumberField K] in
lemma isComplex : v.IsComplex := by
  rw [← not_isReal_iff_isComplex]
  intro h
  have hsq := (i.map (embedding_of_isReal h)).sq
  linarith [sq_nonneg (i.map (embedding_of_isReal h)).val]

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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero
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

/-! ### Maps on completions -/

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {u : Place M} {v : Place K} {w : Place L}

lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w := by
  subst v
  exact ext (by simp)

/-- Map on completions when one place extends another. -/
def map (i : K →+* L) (h : w.comap i = v) : v.Completion →+* w.Completion :=
  v.extend ((algebraMap L _).comp i) (by subst v; simp)

@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  v.extend_apply _ _ _

lemma map_isometry (i : K →+* L) (h : w.comap i = v) : Isometry (map i h) :=
  v.extend_isometry _ _

@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) :
    ‖map i h x‖ = ‖x‖ :=
  v.norm_extend ..

lemma continuous_map (i : K →+* L) (h : w.comap i = v) : Continuous (map i h) :=
  (map_isometry i h).continuous

lemma map_symm_apply_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    map e.symm.toRingHom (comap_symm_eq e h) (map e.toRingHom h x) = x := by
  refine v.denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_map _ _).comp (continuous_map _ _)) continuous_id
  · simp

def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.Completion ≃+* w.Completion where
  __ := map e.toRingHom h
  invFun := map e.symm.toRingHom (comap_symm_eq e h)
  left_inv := map_symm_apply_apply e h
  right_inv := map_symm_apply_apply e.symm (comap_symm_eq e h)

@[simp] lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl

lemma map_commutes_of_dense {F : Type*} [NormedField F] [CharZero F]
    [NormedAlgebra F v.Completion] [NormedAlgebra F w.Completion]
    (hd : DenseRange ((↑) : ℚ → F))
    (i : K →+* L) (h : w.comap i = v) (y : F) :
    map i h (algebraMap F _ y) = algebraMap F _ y := by
  refine hd.induction_on y (isClosed_eq
    ((continuous_map _ _).comp (continuous_algebraMap ..)) (continuous_algebraMap ..)) ?_
  intro q
  rw [map_ratCast, map_ratCast, map_ratCast]

end Place

namespace PPlace

variable {p : ℕ}
variable {u : PPlace M p} {v : PPlace K p} {w : PPlace L p}

lemma place_injective : Injective (place (K := K) (p := p)) :=
  fun _ _ h => Subtype.ext (Place.fin.inj h)

lemma comap_eq_iff (i : K →+* L) :
    w.comap i = v ↔ w.place.comap i = v.place :=
  place_injective.eq_iff.symm

@[simp] lemma comap_id (v : PPlace K p) : v.comap (RingHom.id K) = v :=
  (comap_eq_iff _).mpr v.place.comap_id

lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w :=
  (comap_eq_iff _).mpr (Place.comap_symm_eq e ((comap_eq_iff _).mp h))

variable [Fact p.Prime]

def map (i : K →+* L) (h : w.comap i = v) :
    v.place.Completion →ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.map i ((comap_eq_iff i).mp h)
  commutes' := Place.map_commutes_of_dense (Padic.denseRange_ratCast p) _ _

@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  Place.map_algebraMap i ((comap_eq_iff i).mp h) x

@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) : ‖map i h x‖ = ‖x‖ :=
  Place.norm_map i ((comap_eq_iff i).mp h) x

def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.place.Completion ≃ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.mapEquiv e ((comap_eq_iff _).mp h)
  commutes' := (map e.toRingHom h).commutes

@[simp] lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Place_Residue
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Residue field of a completion -/

section
noncomputable section

open NumberField IsLocalRing

namespace OAI.NumberTheory.Transcendence.Arith
open Local

variable {K : Type*} [Field K] [NumberField K]

namespace FinPlace

variable (v : FinPlace K)

/-- Map on integers. -/
def intHom : 𝓞 K →+* integers v.place.Completion :=
  ((algebraMap K v.place.Completion).comp (algebraMap (𝓞 K) K)).codRestrict _
    (fun x => mem_integers.mpr (by
      rw [RingHom.comp_apply, Place.norm_algebraMap]; exact abv_le_one v x))

@[simp] lemma coe_intHom (x : 𝓞 K) :
    (v.intHom x : v.place.Completion) = algebraMap K _ (x:K) := rfl

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_SUnit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# S-integers and S-units (inverting rational primes)

Given a set S of rational primes:

* `SIntegers K S` is the subalgebra of elements integral at all finite places not over S.
  It is also obtained by adjoining the inverses of primes in S to the ring of integers.
* `SUnits K S` is the subgroup of Kˣ of units in the S-integers.
  `PUnits K p` is the singleton-prime case. These form Mackey data:
  we give maps and norms.
* For any finite prime, some positive power is principal; a generator
  has absolute value 1 at other finite places and <1 there.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField

section

variable (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)

@[expose] def SIntegers : Subalgebra (𝓞 K) K where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1}
  add_mem' hx hy v h := (v.isNonarchimedean _ _).trans (max_le (hx v h) (hy v h))
  mul_mem' hx hy v h := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (hx v h)).trans (hy v h)
  algebraMap_mem' x v _ := v.abv_le_one x

variable {K S}

/-- The possible denominators. -/
@[expose] def SDenoms (S : Set Nat.Primes) : Submonoid ℕ :=
  Submonoid.closure (Subtype.val '' S)

variable {L : Type*} [Field L] [NumberField L]

@[expose] def SUnits (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) : Subgroup Kˣ where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1}
  one_mem' _ _ := map_one _
  mul_mem' hx hy v h := by rw [Units.val_mul, map_mul, hx v h, hy v h, one_mul]
  inv_mem' hx v h := by rw [Units.val_inv_eq_inv_val, map_inv₀, hx v h, inv_one]

/-- Generator of a (positive) prime power ideal. -/
@[expose] def IsUniformizerPower (v : FinPlace K) (a : 𝓞 K) (n : ℕ) : Prop :=
  0 < n ∧ Ideal.span {a} = v.asIdeal ^ n

end
end OAI.NumberTheory.Transcendence.Arith
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Simplex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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
abbrev neg (a : ℝ) := -a
abbrev scale (n : Nat) (a : ℝ) := n * a
abbrev le (a b : ℝ) := a ≤ b
abbrev lt (a b : ℝ) := a < b
abbrev eq (a b : ℝ) := a = b

end RealTerm
end
end

namespace Pack
open RealTerm

@[expose] def up (b d : Nat) : Nat := Nat.mul b.succ d

inductive Slots (b : Nat) : Nat → Type where
  | nil : Slots b 1
  | cons (d : Nat) (x : ℝ) (s : Slots b d) : Slots b (up b d)

variable {b c : Nat}

/-- There are integer coefficients of modulus ≤ m such that the linear
form evaluates to x in this environment, and evaluates to z at the
corresponding powers of the base b + 1. -/
def Reps {c : Nat} (s : Slots b c) (m : Nat) (x : ℝ) (z : ℤ) : Prop :=
  match s with
  | .nil => x = 0 ∧ z = 0
  | .cons d y t => ∃ a : ℤ, |a| ≤ m ∧ Reps t m (x - a * y) (z - a * d)

structure Env where
  b : Nat
  cap : Nat
  slots : Slots b cap

def Word (e : Env) (x : ℝ) (k : Nat) : Prop :=
  ∃ (m : Nat) (z : ℤ), Reps e.slots m x z ∧
    (e.cap : ℤ) ∣ k - z ∧ m * e.cap ≤ k

@[expose] def check (b c k : Nat) : Bool :=
  Nat.ble k.succ (up b c) && Nat.beq (Nat.mod k c) 0

def Suffix (s : Slots b c) {d : Nat} (t : Slots b d) : Prop :=
  d ≤ c ∧ ∀ m x z, Reps t m x z → Reps s m x z

@[expose] def pos (c d : Nat) := Nat.add (Nat.add c c) d
@[expose] def neg (c d : Nat) := Nat.sub (Nat.add c c) d

section
variable (e : Env)

/-- A word of score k is nonnegative (positive if s). -/
def Pass (k : Nat) (s : Bool) : Prop :=
  ∃ x, Word e x k ∧ (bif s then 0 < x else 0 ≤ x)

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

def den (binary : Bool) : ℝ := bif binary then Real.log 2 else 1

@[expose] def L (binary : Bool) (x : ℝ) : ℝ :=
  bif binary then Real.logb 2 x else Real.log x

theorem L_eq (b : Bool) (x : ℝ) : L b x = Real.log x / den b := by
  cases b
  · simp [L, den]
  · rfl

variable {b : Bool} {x y : ℝ}

section
def sgn (neg : Bool) (x : ℝ) : ℝ := bif neg then -x else x
def swell (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then x else (↑(2 ^ n : Nat):ℝ) * x
def amount (b : Bool) (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then L b x else L b x + (n : ℝ) * L b 2
end

local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

def Scale (z x : ℝ) (s : Bool) (n d : Nat) : Prop := z = sgn s ((n : ℝ) / d * x)

namespace Scale

@[expose] def coeff (n : Nat) (x : ℝ) := bif n.beq 1 then x else n ⋆ₗ x

def K (b : Bool) (n d : Nat) := L b ((n : ℝ) / d)

def Priced (b : Bool) (m n : Nat) (l : ℝ) :=
  0 < (m : ℝ) ∧ 0 < (n : ℝ) ∧ K b m n = l

end Scale

theorem real_log_false (x : ℝ) : Real.log x = L false x := by simp [L_eq, den]

theorem logb_two_rule (x : ℝ) : Real.logb 2 x = L true x := by rw [L_eq]; rfl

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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

/-- Even the first n iterated logs beat t. -/
def Wide (b : Bool) (t : ℝ) : ℕ → ℝ → Prop
  | 0, x => t < x
  | n + 1, x => t < x ∧ Wide b t n (Rules.L b x)

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem eventually_wide : ∀ᶠ x in atTop, Wide b t n x := by
  induction n with
  | zero => simpa [Wide] using eventually_gt_atTop t
  | succ n ih =>
    have ht : Tendsto (Rules.L b) atTop atTop := by
      cases b
      · simpa [← funext Rules.real_log_false] using Real.tendsto_log_atTop
      · simpa [← funext Rules.logb_two_rule] using (Real.tendsto_logb_atTop (b:=2) (by norm_num))
    simpa [Wide] using (eventually_gt_atTop t).and (ht.eventually ih)

theorem realTop (α : Type u) (l : Filter α) (f : α → ℝ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  h.eventually (eventually_wide ..)

theorem natTop (α : Type u) (l : Filter α) (f : α → ℕ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  realTop b t n α l _ (tendsto_natCast_atTop_atTop.comp h)

theorem idTendsto (α : Type u) (l : Filter α) :
    Tendsto (fun x => x) l l := tendsto_id

-- Build envelope of outer terms
def costOf (n : ℕ) (x : ℝ) : ℝ := |n * x|
def envelope (x y : ℝ) := max x y

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial sensor compiler: basic vocabulary

This directory is the elementary polynomial bridge to the sensor principle:
abstract versions/variants of paper 1 §L.4 (good operation) and §L.5
(terminal operation), shared across applications. This file does not
mention the arithmetic obstruction yet.

The state is split into *sectors* (labels, sheets, jet/mode indices,
etc.) and polynomial variables. We work backwards, since ideal actions
are polynomial substitutions, so we specify what an output evaluation
reads from the input. This agrees with `Tensor.Sensor.Gate`'s matrix
orientation. We say a row "plays" the row it reads.

Interpolation and terminal covers are tested on ordinary *point*
samples. This makes some packing issues invisible in the interface.
For example the terminal criterion will only ask that the points lie
on a union of few low-dimensional affine planes. A priori this may
seem too weak if the points are too scattered for packing cells;
our proof uses permanent idle copies and degeneration.

Logs in this directory are natural.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix

/-! ## Samples -/

namespace Samples

/-- Can recover evaluation at any requested point via bounded weights.
The `card B * d` growth (rather than `d`) is convenient for Cartesian
interpolation. -/
def Resolves {B S : Type} [Fintype B] [Fintype S]
    (d : ℕ) (h : ℝ) (W : S → B → ℂ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ z : B → ℂ, (∀ b, ‖z b‖ ≤ Real.exp t) →
    ∃ a : S → ℂ,
      (∑ i, ‖a i‖) ≤ Real.exp (h + Fintype.card B * (d : ℝ) * t) ∧
      ∀ p : MvPolynomial B ℂ, p.totalDegree ≤ d →
        MvPolynomial.eval z p = ∑ i, a i * MvPolynomial.eval (W i) p

/-- Cover samples by a bounded number of affine images.
`g` is a real upper bound on their number. -/
def Covered {B S : Type} (d : ℕ) (g : ℝ) (W : S → B → ℂ) : Prop :=
  ∃ G : Type, ∃ _ : Fintype G, (Fintype.card G : ℝ) ≤ g ∧
    ∃ (M : G → Matrix B (Fin d) ℂ) (c : G → B → ℂ),
      ∀ i, ∃ (j : G) (z : Fin d → ℂ), W i = M j *ᵥ z + c j

end Samples

/-! ## Terminal path expansions -/

section Expansion

variable {S B V U : Type} {W : S → B → ℂ}

/--
A finite sum of terms: an arbitrary matrix on sectors `S`, times a
polynomial kernel indexed by `V` (output) and `U` (input). The kernel
depends only on a point `W` attached to each sector. Sector matrix is
block-diagonal along the fibers of `W`.

A tag can for instance record paths and carries. `U` and `V` include
both polynomial state indices and memory indices.
-/
structure Expansion (W : S → B → ℂ) (V U : Type) where
  Tag : Type
  [finiteTag : Fintype Tag]
  aux : Tag → Matrix S S ℂ
  respect : ∀ t i j, aux t i j ≠ 0 → W i = W j
  ker : Tag → Matrix V U (MvPolynomial B ℂ)

attribute [instance] Expansion.finiteTag

def Expansion.mat (E : Expansion W V U) : Matrix (S × V) (S × U) ℂ :=
  Matrix.of fun i j =>
    ∑ t, E.aux t i.1 j.1 * MvPolynomial.eval (W i.1) (E.ker t i.2 j.2)

def Expansion.LowDeg (E : Expansion W V U) (d : ℕ) : Prop :=
  ∀ t i j, (E.ker t i j).totalDegree ≤ d

/-! ## Good behavior -/

open Classical in
/-- One sector-row plays another. -/
def Plays {R : Type} [Semiring R] [Fintype V]
    (A : Matrix (S × V) (S × U) R) (i : S) (x : V → R) (j : S) (y : U → R) : Prop :=
  ∀ k u, ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0

def powMon {σ R : Type} [CommMonoid R] (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun j n => (x j)^n)

/-- Evaluation row on a product of monomial bases. -/
def ev₂ {σ τ R : Type} [CommMonoid R] (a : V → σ →₀ ℕ) (b : U → τ →₀ ℕ)
    (x : σ → R) (y : τ → R) (i : V × U) : R :=
  powMon (a i.1) x * powMon (b i.2) y

/-- Exponents include all monomials up to this degree. -/
def Spans {σ : Type} (d : ℕ) (a : V → σ →₀ ℕ) : Prop :=
  ∀ m : σ →₀ ℕ, Finsupp.degree m ≤ d → ∃ i, a i = m

def BoundedDeg {σ : Type} (d : ℕ) (a : V → σ →₀ ℕ) : Prop :=
  ∀ i, Finsupp.degree (a i) ≤ d

/--
A gate in sector `i` subtracts `w` from the first memory slot and
swaps the second memory slot with the polynomial state.
-/
def Reads {H Y Y' M M' : Type} [Fintype Y'] [Fintype M']
    (A : Matrix (S × Y' × M') (S × Y × M) ℂ)
    (y' : Y' → H →₀ ℕ) (m' : M' → B ⊕ H →₀ ℕ)
    (y : Y → H →₀ ℕ) (m : M → B ⊕ H →₀ ℕ)
    (i : S) (w : B → ℂ) : Prop :=
  ∀ v x t, Plays A i (ev₂ y' m' v (Sum.elim x t)) i (ev₂ y m t (Sum.elim (x - w) v))

end Expansion

/-! ## Quantitative compiler parameters -/

/--
Fixed for the obstruction. **Not** the actual gate ports.
* `B`: base point variables read from each sector.
* `H`: other state-polynomial variables, to be exchanged.
* `k`: per-coordinate grid size for the ideal target.
* `I`: idle index for the ideal target, indexing disjoint
  interpolation blocks.
* `Λ`: controls dimension slack, read/terminal deficit and
  constants in the price obstruction; chosen before `k`.
* `L`: format log-allowance also paying for the catalyst; can be
  chosen with knowledge of all other parameters.

Natural logs. All inequalities needed for validity are listed
below.
-/
structure Setup where
  B : Type
  H : Type
  I : Type
  [finB : Fintype B]
  [finH : Fintype H]
  [finI : Fintype I]
  k : ℕ
  Λ : ℝ
  L : ℝ

attribute [instance] Setup.finB Setup.finH Setup.finI

namespace Setup

variable (s : Setup)

def b := Fintype.card s.B
def h := Fintype.card s.H

structure Valid : Prop where
  pos : 0 < s.b
  idle : Nonempty s.I
  slack : 100 + (s.b : ℝ) + (s.h : ℝ) ≤ s.Λ
  size : s.Λ ^ 100 ≤ Real.log s.k
  length : 10 * ((s.k : ℝ) ^ (s.b + 1) + Real.log (Fintype.card s.I)) ≤ s.L

/-- Safety factor. -/
def R : ℝ := s.Λ ^ 10

/-- Precision multiplier in the obstruction's arithmetic step. -/
def cost : ℝ := s.R ^ 100

/-- Absolute budget for rank corrections in the obstruction. -/
def budget : ℝ :=
  Real.exp (-(s.Λ ^ 12)) * Fintype.card s.I * (s.k : ℝ) ^ (2 * (s.b + s.h))

/-- Required sample/interpolation and input degree. -/
def degree : ℕ := 4 * (s.b + s.h) * s.k

variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']

/-- Sufficient terminal hypotheses for a path expansion. `Y`, `Y'`
are slope indices besides sector `S`; `M`, `M'` are memory indices.
No bound on entries of the main kernel or sector matrices is needed. -/
structure Terminal {D : Type} {W : S → D → ℂ} (E : Expansion W (Y' × M') (Y × M)) : Prop where
  sectors :
    (Fintype.card S : ℝ) ≤ Real.exp s.Λ * Fintype.card s.I * (s.k : ℝ) ^ s.b
  slopeIn : (Fintype.card Y : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h
  slopeOut : (Fintype.card Y' : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h
  kernel : ∃ n : ℕ, (n : ℝ) ≤ Real.exp s.Λ * s.k ∧ E.LowDeg n
  alphabet : Real.log (Fintype.card E.Tag) ^ 4 ≤ Real.log s.k
  planes : ∃ d ≤ s.b, ∃ g : ℝ,
    g * (s.k : ℝ) ^ d ≤ Real.exp (((s.b : ℝ) - s.Λ⁻¹) * Real.log s.k) ∧
    Samples.Covered d g W

/-- Good action hypotheses. Sectors used in the witness are laid out in
a product (`I` × samples) injected into the available sector type.
`q` measures extraction cost (one can inflate `q` at will if enough
precision is available). -/
structure Demonstration (A : Matrix (S × Y' × M') (S × Y × M) ℂ) (q : ℝ) where
  y' : Y' → s.H →₀ ℕ
  m' : M' → s.B ⊕ s.H →₀ ℕ
  y : Y → s.H →₀ ℕ
  m : M → s.B ⊕ s.H →₀ ℕ
  states : Spans s.degree y
  memory : Spans s.degree m
  J : Type
  [finJ : Fintype J]
  pick : s.I × J → S
  inj : Function.Injective pick
  sample : s.I → J → s.B → ℂ
  solves : ∀ i, Samples.Resolves s.degree q (sample i)
  action : ∀ i j, Reads A y' m' y m (pick (i, j)) (sample i j)
  size : ∀ i j l, ‖sample i j l‖ ≤ Real.exp (q / s.k)
  sufficient : 0 ≤ q
  widths :
    ∃ d : ℕ, (s.k : ℝ) * d ≤ q ∧ BoundedDeg d y' ∧ BoundedDeg d m'
  sectors : (Fintype.card S : ℝ) ≤ Real.exp q
  stateIn : (Fintype.card Y : ℝ) ≤ Real.exp q
  stateOut : (Fintype.card Y' : ℝ) ≤ Real.exp q
  memIn : (Fintype.card M : ℝ) ≤ Real.exp q
  memOut : (Fintype.card M' : ℝ) ≤ Real.exp q

attribute [instance] Demonstration.finJ

def threshold (q : ℝ) : ℝ := s.R ^ 101 * (s.L + q)

end Setup

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Actions
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Actions on rows, path expansions

The two criteria compose: good behavior reads evaluation rows across
a chain of gates; terminal behavior uses products of kernels.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix Kronecker

variable {S B U V T : Type}

/-! ## Moves and play -/

/-! ## Monomial exponents -/

/-! ## Common kernels

For a family of expansions (e.g., one in each block of a block diagonal
matrix), we may need a *common* set of kernel polynomials. We package
these separately from the sector witnesses.
-/

/-- The kernel part of `Expansion`. -/
structure Kernel (B V U : Type) where
  Tag : Type
  [finTag : Fintype Tag]
  ker : Tag → Matrix V U (MvPolynomial B ℂ)

attribute [instance] Kernel.finTag

/-- A matrix admits expansion with the specified kernel and points. -/
def Expands (W : S → B → ℂ) (K : Kernel B V U)
    (A : Matrix (S × V) (S × U) ℂ) : Prop :=
  ∃ aux : K.Tag → Matrix S S ℂ,
    (∀ t i j, aux t i j ≠ 0 → W i = W j) ∧
    ∀ i j v u, A (i,v) (j,u) =
      ∑ t, aux t i j * MvPolynomial.eval (W i) (K.ker t v u)

variable {W : S → B → ℂ} {K : Kernel B V U}

def Expansion.kernel (E : Expansion W V U) : Kernel B V U :=
  ⟨E.Tag, E.ker⟩

namespace Kernel

def LowDeg (K : Kernel B V U) (d : ℕ) : Prop :=
  ∀ t v u, (K.ker t v u).totalDegree ≤ d

def size (K : Kernel B V U) : ℕ := Fintype.card K.Tag

def mul [Fintype U] (K : Kernel B V U) (L : Kernel B U T) : Kernel B V T where
  Tag := K.Tag × L.Tag
  ker t := K.ker t.1 * L.ker t.2

@[simp] theorem size_mul [Fintype U] (K : Kernel B V U) (L : Kernel B U T) :
    (K.mul L).size = K.size * L.size :=
  Fintype.card_prod _ _

def single (p : Matrix V U (MvPolynomial B ℂ)) : Kernel B V U where
  Tag := Unit
  ker _ := p

@[simp] theorem size_single (p : Matrix V U (MvPolynomial B ℂ)) :
    (single p).size = 1 := Fintype.card_unit

def constant (B : Type) (M : Matrix V U ℂ) : Kernel B V U :=
  single (M.map MvPolynomial.C)

@[simp] theorem size_constant (B : Type) (M : Matrix V U ℂ) :
    (constant B M).size = 1 := size_single _

end Kernel

/-! ## Kernel chains -/

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Packing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packing many gates

A direct sum of gates (along the state wire) and a tensor product
of gates (e.g., multiple slots for the F argument). Used to transport
the compiler criteria and arithmetic hypotheses.

`warp` is the common operation of acting in the state variables only.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MatrixApprox
open scoped Kronecker

variable {K X B W : Type}

/-! ## State warps -/

/-! ## Stacking -/

section Stack
variable {A C : Type}

def stackEquiv (X C B : Type) : (X × C) × B ≃ (C × B) × X :=
  (Equiv.prodAssoc ..).trans (Equiv.prodComm ..)

variable [DecidableEq X]

/-- Stack along the state indices. -/
def stack [Zero K] (T : X → Matrix (C × B) (A × W) K) :
    Matrix ((X × C) × B) ((X × A) × W) K :=
  (Matrix.blockDiagonal T).submatrix (stackEquiv ..) (stackEquiv ..)

theorem stack_apply [Zero K] (T : X → Matrix (C × B) (A × W) K)
    (cb aw) :
    stack T cb aw = if cb.1.1 = aw.1.1 then
      T cb.1.1 (cb.1.2, cb.2) (aw.1.2, aw.2) else 0 :=
  Matrix.blockDiagonal_apply T _ _

theorem map_stack {K' : Type} [Zero K] [Zero K'] (f : K → K') (hf : f 0 = 0)
    (T : X → Matrix (C × B) (A × W) K) :
    (stack T).map f = stack (fun x => (T x).map f) := by
  ext cb aw
  simp only [Matrix.map_apply, stack_apply]
  split
  · rfl
  · exact hf

/-- Stack just one wire. -/
def stackWire [Zero K] (L : X → Matrix C A K) : Matrix (X × C) (X × A) K :=
  (Matrix.blockDiagonal L).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)

theorem stackWire_apply [Zero K] (L : X → Matrix C A K) (xc ya) :
    stackWire L xc ya = if xc.1 = ya.1 then L xc.1 xc.2 ya.2 else 0 :=
  Matrix.blockDiagonal_apply L _ _

variable [Semiring K] [Fintype X] {A' C' : Type}

theorem stack_mul {U : Type} [Fintype C] [Fintype B]
    (L : X → Matrix (C' × U) (C × B) K) (T : X → Matrix (C × B) (A × W) K) :
    stack (fun x => L x * T x) = stack L * stack T := by
  simp only [stack, Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]

end Stack

/-! ## Tensor products on slots -/

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_ZariskiCurve
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-! ## Additional lemmas -/
open MvPolynomial

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_Gate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

structure Ports where
  A : Type
  W : Type
  C : Type
  B : Type
  [finA : Fintype A]
  [finW : Fintype W]
  [finC : Fintype C]
  [finB : Fintype B]

attribute [instance] Ports.finA Ports.finW Ports.finC Ports.finB

abbrev Gate (p : Ports) (K : Type) := Matrix (p.C × p.B) (p.A × p.W) K

abbrev Ports.Index (p : Ports) := (p.C × p.B) × (p.A × p.W)

variable {p q : Ports} {K : Type}

/-- As a vector indexed by the flattened format. -/
def Gate.asFn (T : Gate p K) : p.Index → K := fun i => T i.1 i.2

@[ext] structure Restr (p q : Ports) (K : Type) where
  a : Matrix p.A q.A K
  w : Matrix p.W q.W K
  c : Matrix q.C p.C K
  b : Matrix q.B p.B K

def Restr.act [Semiring K] (g : Restr p q K) (T : Gate p K) : Gate q K :=
  g.c.kronecker g.b * T * g.a.kronecker g.w

/-- Target data. The ideal target reads the state label W ∈ X by
adding it to the query x ∈ X in memory (using `add x W`); also swaps
the two Y-labels, and carries the idle wire. -/
structure Target where
  I : Type
  X : Type
  Y : Type
  Z : Type
  [finI : Fintype I]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finZ : Fintype Z]
  add : X → X → Z
  γ : ℝ
  ν : ℝ
  τ : ℝ
  C : ℝ
  R : ℝ
  L : ℝ

attribute [instance] Target.finI Target.finX Target.finY Target.finZ

namespace Target

variable (t : Target)

abbrev ports : Ports :=
  ⟨t.I × t.X × t.Y, t.X × t.Y, t.I × t.X × t.Y, t.Z × t.Y⟩

open Classical in
def ideal (K : Type) [Zero K] [One K] : Gate t.ports K :=
  Matrix.of fun cb aw =>
    let ((i, w, h), (x, y)) := aw
    if cb = ((i, w, y), (t.add x w, h)) then 1 else 0

def bitI : ℝ := Real.logb 2 (Fintype.card t.I)
def bitX : ℝ := Real.logb 2 (Fintype.card t.X)
def bitY : ℝ := Real.logb 2 (Fintype.card t.Y)

def M : ℝ := t.bitX + t.bitY
def N : ℝ := t.bitI + t.M

def rankBudget : ℝ := (2 : ℝ) ^ (t.N + t.M - 1000 * t.R)

end Target

/-- Indices in a seam cell: P horizontal, U slant, V vertical. -/
structure CellShape where
  P : Type
  U : Type
  V : Type
  [finP : Fintype P]
  [finU : Fintype U]
  [finV : Fintype V]

attribute [instance] CellShape.finP CellShape.finU CellShape.finV

/-- The network for one cell (eq:S-cell), with memory tuple (b,w). -/
def IsCell [Semiring K] (s : CellShape) (T : Gate p K) : Prop :=
  ∃ (A : p.A → s.P → s.U → K) (C : p.C → s.P → s.U → K)
    (D : s.P → s.P → s.V → K) (E : p.B → p.W → s.U → s.U → s.V → K),
    ∀ c b a w, T (c,b) (a,w) =
      ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, A a i x * C c j y * D i j v * E b w x y v

structure CellBounds (t : Target) {ι : Type} [Fintype ι] (s : ι → CellShape) : Prop where
  count : (Fintype.card ι : ℝ) ≤ (2 : ℝ)^t.ν
  slant (i : ι) : (Fintype.card (s i).U : ℝ) ≤ (2 : ℝ)^t.τ
  vertical (i : ι) : 2 * √t.γ * Real.logb 2 (Fintype.card (s i).V) ≤ t.C
  tag (i : ι) : Real.logb 2 (Fintype.card (s i).V) ≤ t.L
  mass : ∑ i, (Fintype.card (s i).P : ℝ) * Fintype.card (s i).U ≤ (2 : ℝ)^(t.N + t.C)

/-- Terminal seam test. Cell arrays have no height or norm restriction. -/
def Seam [Semiring K] (t : Target) (T : Gate p K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ι → CellShape) (M : ι → Gate p K),
    CellBounds t s ∧ (∀ i, IsCell (s i) (M i)) ∧ T = ∑ i, M i

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiler interface

A version of the polynomial good and terminal operations, for the
single-gate version of the sensor principle. Criteria involve ordinary
finite samples: separation is measured by an interpolation bound;
packing by a plane covering bound. No regularity assumption on the
samples (in particular, no terminal packing grids) is needed.

Use `Strategy` like a `Game`; it suffices that terminal and good
witnesses appear in any state/memory dimensions. To absorb low-rank
corrections: see `Game.defeated.near`. Terminal witnesses themselves
allow no error; to pay for tiny perturbations one may of course
propagate them back to the stopping node that charges precision.

Additional API for `Game`, with transparent `lost` (input is just a
matrix; ports inferred).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MatrixApprox
open Tensor.Sensor
open scoped Kronecker

namespace Compiler

open MumfordTate.L (layout)

/-! ## Orientation helper -/

def Kernel.transpose {D V U : Type} (K : Kernel D V U) : Kernel D U V where
  Tag := K.Tag
  ker t := (K.ker t).transpose

@[simp] theorem Kernel.size_transpose {D V U : Type} (K : Kernel D V U) :
    K.transpose.size = K.size := rfl

end Compiler
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Core_Idle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Permanent idle copies

Lift a Sensor game on *inflated* gates to a game on ordinary gates,
identifying a gate with that gate carrying an extra idle wire (i.e.,
stacked copies). Rank tolerance scales accordingly. This allows a
permanent catalyst of idle copies throughout all good-node and
terminal-node tests, invisible in the interface. Useful because a
packing grid in a terminal node may be bootstrapped out of such copies
without changing the precision hypotheses.

We also prove that to contradict the good-node condition for the inflated
gate it suffices to reach a target defined without these copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Idle

open Tensor.Sensor MatrixApprox
open scoped Kronecker

variable (D : Type) [Fintype D] [DecidableEq D]
variable {p q : Ports} {K K' : Type} {L cost : ℝ}

abbrev ports (p : Ports) : Ports where
  A := D × p.A
  C := D × p.C
  W := p.W
  B := p.B

def inflate [Zero K] (M : Gate p K) : Gate (ports D p) K :=
  stack (fun _ : D => M)

theorem add [AddMonoid K] (M N : Gate p K) :
    inflate D (M + N) = inflate D M + inflate D N := by
  ext cb aw
  simp only [inflate, ports, stack_apply, Matrix.add_apply]
  split
  · rfl
  · rw [add_zero]

theorem sub [AddGroup K] (M N : Gate p K) :
    inflate D (M - N) = inflate D M - inflate D N :=
  eq_sub_of_add_eq (by rw [← add, sub_add_cancel])

theorem map [Semiring K] [Semiring K'] (M : Gate p K) (f : K →+* K') :
    inflate D (p := p) (M.map f) = (inflate D M).map f :=
  (map_stack f (map_zero f) (fun _ : D => M)).symm

def restr [Zero K] (g : Restr p q K) : Restr (ports D p) (ports D q) K where
  a := stackWire (fun _ => g.a)
  c := stackWire (fun _ => g.c)
  b := g.b
  w := g.w

omit [Fintype D] in
theorem stack_kron {C C' B B' : Type} [Semiring K]
    (a : D → Matrix C' C K) (b : Matrix B' B K) :
    stack (fun i => a i ⊗ₖ b) = (stackWire a) ⊗ₖ b := by
  ext cb aw
  simp [stack_apply, stackWire_apply, ite_mul]

theorem act [Semiring K] (g : Restr p q K) (M : Gate p K) :
    inflate D (g.act M) = (restr D g).act (inflate D M) := by
  simp only [inflate, Restr.act, restr, ports, Matrix.kronecker]
  rw [stack_mul _ _, stack_mul _ _, stack_kron D (fun _ => g.c),
    stack_kron D (fun _ => g.a)]

open MvPolynomial in
theorem mem_zcl [Field K] {S : Set (Gate (ports D p) K)} {M : Gate p K}
    (h : M.asFn ∈ zcl (Gate.asFn '' {A | inflate D A ∈ S})) :
    (inflate D M).asFn ∈ zcl (Gate.asFn '' S) := by
  let indet : Gate p (MvPolynomial p.Index K) := Matrix.of fun i j => X (i,j)
  have he (A : Gate p K) :
      (fun i => eval A.asFn ((inflate D indet).asFn i)) = (inflate D A).asFn := by
    have eq : indet.map (eval A.asFn) = A := Matrix.ext fun _ _ => eval_X _
    change Gate.asFn ((inflate D indet).map (eval A.asFn)) = _
    rw [← map, eq]
  rw [← he]
  apply mapsTo_zcl_of_polynomial _ _ h
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨_, hA, (he A).symm⟩

abbrev target (s : Target) : Target := { s with I := D × s.I, finI := inferInstance }

def split (s : Target) : (target D s).ports.A ≃ D × s.ports.A :=
  Equiv.prodAssoc D s.I _

end Idle

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Core_Numeric
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters and bit costs for the Sensor target
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Setup

open Classical
open Tensor.Sensor Real
open Fintype (card)

variable (s : Setup)

abbrev XGrid := s.B → Fin s.k
abbrev YGrid := s.H → Fin s.k
abbrev ZGrid := s.B → Fin (2*s.k)
abbrev Extra := Fin (s.k ^ s.b)

def plus (x y : s.XGrid) : s.ZGrid :=
  fun i => ⟨(x i).val + (y i).val, by have := (x i).isLt; have := (y i).isLt; omega⟩

def bits := logb 2 s.k

abbrev raw : Target where
  I := s.I
  X := s.XGrid
  Y := s.YGrid
  Z := s.ZGrid
  add := s.plus
  γ := s.Λ ^ 8 / s.bits
  ν := (s.b - s.Λ⁻¹ / 2) * s.bits
  τ := (s.h + s.Λ⁻¹ / 8) * s.bits
  C := s.Λ ^ 4
  R := s.R
  L := s.L

abbrev sensor : Target := Idle.target s.Extra s.raw

/-! ## Good costs -/

def fee (q : ℝ) : ℝ := s.Λ ^ 2 * (s.L + q)

end Setup

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Grid_Vandermonde
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vandermonde transforms on finite grids

`vander n z`: rows indexed by samples `i : ι`, columns powers `0,...,n-1`. Entry
`z i ^ j` at `(i,j)`. The Lagrange matrix is inverse when there are exactly
`n` distinct samples. We bundle this change of basis in `vanderCoord`, and
estimate its norm. Logs in the estimates are natural.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Matrix Polynomial
open MatrixApprox

variable {ι R K : Type*} {n : ℕ}

section Vander
variable [CommSemiring R] (z : ι → R)

/-- Affine Vandermonde, rectangular with arbitrary row labels. -/
def vander (n : ℕ) (z : ι → R) : Matrix ι (Fin n) R :=
  .of fun i j => z i ^ (j : ℕ)

end Vander

section Interp
variable [Field K] [Fintype ι] {z : ι → K}

open Classical in
/-- Lagrange interpolation matrix. -/
def lagrange (n : ℕ) (z : ι → K) : Matrix (Fin n) ι K :=
  .of fun j i => (Lagrange.basis univ z i).coeff j

end Interp

/-! ## Bounds

We first bound the Lagrange coefficients for an absolute value. The parameter
`c` in `v(x-y) ≤ c * max(v x, v y)` can be set to 2 in general or 1 if nonarchimedean.
-/

open Real (exp)

section Norm
variable [NormedField K] {z : ι → K} {h : ℝ}

/-- Bounds on both the nodes and their separation. -/
structure Tame (h : ℝ) (z : ι → K) : Prop where
  nonneg : 0 ≤ h
  norm_le (i : ι) : ‖z i‖ ≤ exp h
  sep (i i' : ι) : i ≠ i' → exp (-h) ≤ ‖z i - z i'‖

end Norm

end OAI.NumberTheory.Transcendence.Grid
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Grid_Mv
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multivariate Lagrange interpolation with coefficient bounds

For an affine box grid with finitely many nodes on each axis, take the
tensor product of the univariate basis. Here we package the basis elements
as polynomials; we take the number of nodes the same on each axis.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open MvPolynomial

variable {B ι K : Type*} [Fintype B] [Fintype ι]

/-- Turn a vector of bounded exponents into a multiexponent. -/
def toExp {n : ℕ} (e : B → Fin n) : B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => (e b).val)

local notation "n" => Fintype.card ι

section
variable [Field K]

open Classical in
/-- Fundamental polynomials for interpolation on the grid. -/
def mvL (z : B → ι → K) (i : B → ι) : MvPolynomial B K :=
  ∑ e : B → Fin n, monomial (toExp e) (∏ b : B, lagrange n (z b) (e b) (i b))

end

open Real (exp)

end OAI.NumberTheory.Transcendence.Grid
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Samples
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resolving samples and plane covers

Interpolation criteria and stability rules. Also estimates for the
multivariate Lagrange basis, and affine-plane covering criteria.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MvPolynomial
open Fintype (card)
open Real (exp)
open scoped Matrix

namespace Compiler.Samples

/-! ## Resolution calculus -/

variable {A B S T : Type}

/-- Recover evaluation at a single point x. -/
def Recovers [Fintype S] (d : ℕ) (h : ℝ) (W : S → B → ℂ) (x : B → ℂ) : Prop :=
  ∃ a : S → ℂ,
    (∑ i, ‖a i‖) ≤ exp h ∧
    ∀ p : MvPolynomial B ℂ, p.totalDegree ≤ d →
      eval x p = ∑ i, a i * eval (W i) p

/-! ## Grids -/

open Grid

end Compiler.Samples

namespace Grid

/-- Unit grid in [0,1]. -/
def unitPoint (n : ℕ) (i : Fin n) : ℂ := (i.val : ℂ) / n

theorem unitPoint_norm {n : ℕ} (i : Fin n) : ‖unitPoint n i‖ ≤ 1 := by
  rw [unitPoint, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr i.isLt.le) (by positivity)

end Grid

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Core_Encode
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomials for the reading operation

Use two nested cube grids, both in the unit polydisk, of width k
and 3k. The latter provides padding so that evaluating at `z - w`
always lands exactly on-grid at target queries w and z.

`pin` is the small-grid Lagrange indicator (used both on the base
point and on the exchanging state variable).
`ask` is a joint large-grid Lagrange indicator (on both memory
variables).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MvPolynomial
open Fintype (card)
open Real (exp)

/-! ## Coefficients in spanning exponents -/

/-! ## Nested grids -/

namespace Setup

open Classical Grid
variable (s : Setup) {σ : Type}

def shortFin (i : Fin s.k) : Fin (3*s.k) := ⟨i, by have := i.isLt; omega⟩

def tiny (i : Fin s.k) := unitPoint (3*s.k) (s.shortFin i)

def node (x : σ → Fin s.k) : σ → ℂ := fun i => s.tiny (x i)

theorem node_norm (x : σ → Fin s.k) (i : σ) : ‖s.node x i‖ ≤ 1 := unitPoint_norm _

def zShift (z : s.ZGrid) (i : s.B) : Fin (3*s.k) :=
  ⟨(z i).val + s.k, by have := (z i).isLt; omega⟩

def zNode (z : s.ZGrid) : s.B → ℂ := fun i => unitPoint _ (s.zShift z i)

def joint (x : s.XGrid) (y : s.YGrid) : s.B ⊕ s.H → Fin (3*s.k) :=
  Sum.elim (fun i => ⟨(x i).val + s.k, by have := (x i).isLt; omega⟩)
    (fun i => s.shortFin (y i))

def diff (z : s.ZGrid) (w : s.XGrid) (y : s.YGrid) : s.B ⊕ s.H → Fin (3*s.k) :=
  Sum.elim (fun i => ⟨(s.zShift z i).val - (w i).val,
    (Nat.sub_le ..).trans_lt (s.zShift z i).isLt⟩)
    (fun i => s.shortFin (y i))

variable [Fintype σ]

def pin (x : σ → Fin s.k) : MvPolynomial σ ℂ := mvL (fun _ => s.tiny) x

def ask (x : s.XGrid) (y : s.YGrid) : MvPolynomial (s.B ⊕ s.H) ℂ :=
  mvL (fun _ => unitPoint _) (s.joint x y)

end Setup

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Core_Extract
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open Classical
open Tensor.Sensor MatrixApprox MvPolynomial
open MumfordTate.L (layout)
open Real (exp)

variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
variable {A : Matrix (S × Y' × M') (S × Y × M) ℂ}

namespace Setup.Demonstration

variable {s : Setup} {q : ℝ} (d : s.Demonstration A q)

theorem recovers (i : s.I) (w : s.XGrid) :
    Samples.Recovers s.degree q (d.sample i) (s.node w) := by
  simpa [Samples.Recovers] using d.solves i 0 le_rfl (s.node w)
    (fun b => (s.node_norm w b).trans (Real.exp_zero.symm.le))

def weight (i : s.I) (w : s.XGrid) : d.J → ℂ := (d.recovers i w).choose

def sector (i : s.I) (j : d.J) := d.pick (i,j)

/-! ## Decoding reduces to selected sectors -/

/-! ## Reading at one sample -/

/-! ## Interpolate -/

/-! ## Bounds on the restriction -/

open Fintype (card)

end Setup.Demonstration

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Core_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Terminal packing by degeneration

Given a terminal expansion, cover the sector points by planes, and
choose lifts to plane coordinates consistently within each sector-point
fiber. Each plane gets a standard interpolation grid. We cannot pay the
grid cardinality factor in horizontal mass without somehow packing. But it may be
impossible to choose a grid that physically contains the sector points!
Our solution:

* Borrow k^d permanent idle copies (one small grid of plane coordinates).
* Use these to split each sector point into a tiny grid in plane
  coordinates. Perturb the plane kernel accordingly; we only have to
  pack this perturbed gate since it tends to the desired one.
* Interpolate between the tiny and standard grids, allowing degree
  padding by the degree of the kernel.
* Thus make one cell per plane and standard-grid point on it.
  The horizontal only carries a sector (and remaining copies), and
  the slants only state letters other than sector. The vertical carries
  the terminal tag.

No size estimates on the planes, kernels, or interpolants are needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Setup

open Classical
open Tensor.Sensor MvPolynomial Grid
open MumfordTate.L (layout)
open Fintype (card)
open Real (exp log)
open scoped Matrix

/-! ## Cell lemma -/

/-! ## The grid interpolation identity -/

namespace Tiny

variable {d k n : ℕ}

abbrev Point (d k : ℕ) := Fin d → Fin k

def std (_ : Fin d) (i : Fin k) : ℂ := i.val

def axis (z : Fin d → ℂ) (ε : ℂ) (b : Fin d) (i : Fin k) : ℂ :=
  z b + ε * i.val

def coord (m : Point d k) : Fin d → ℂ := fun b => std b (m b)

def shift (z : Fin d → ℂ) (ε : ℂ) (a : Point d k) : Fin d → ℂ :=
  fun b => axis z ε b (a b)

def left (z : Fin d → ℂ) (ε : ℂ) (a : Point d k) (m : Point d (k+n)) :=
  eval (coord m) (mvL (axis z ε) a)

def right (z : Fin d → ℂ) (ε : ℂ) (a : Point d k) (m : Point d (k+n)) :=
  eval (shift z ε a) (mvL std m)

end Tiny

/-! ## Planar model -/

variable {D S Y M Y' M' : Type}
variable {W : S → D → ℂ}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']

structure Plan (s : Setup) (E : Expansion W (Y' × M') (Y × M)) where
  terminal : s.Terminal E
  n : ℕ
  hn : (n : ℝ) ≤ exp s.Λ * s.k
  d : ℕ
  hd : d ≤ s.b
  G : Type
  [finiteG : Fintype G]
  hg : card G * (s.k : ℝ)^d ≤ exp (((s.b : ℝ) - s.Λ⁻¹) * log s.k)
  group : S → G
  pos : S → Fin d → ℂ
  consistent : ∀ t i j, E.aux t i j ≠ 0 → group i = group j ∧ pos i = pos j
  poly : G → E.Tag → Y' × M' → Y × M → MvPolynomial (Fin d) ℂ
  deg : ∀ g t u v, (poly g t u v).totalDegree ≤ n
  center : ∀ i t u v, eval (pos i) (poly (group i) t u v) = eval (W i) (E.ker t u v)

attribute [instance] Plan.finiteG

variable {s : Setup} {E : Expansion W (Y' × M') (Y × M)}

abbrev portsOf (s : Setup) (_E : Expansion W (Y' × M') (Y × M)) : Ports :=
  Idle.ports s.Extra ⟨S × Y, M, S × Y', M'⟩

namespace Plan

variable (p : Plan s E)

abbrev Rest := Fin (s.k^(s.b-p.d))

def idle : s.Extra ≃ p.Rest × Tiny.Point p.d s.k :=
  Fintype.equivOfCardEq (by
    simp [Extra, Rest, Tiny.Point, ← pow_add, Nat.sub_add_cancel p.hd])

/-- Inflate the gate; use each copy's own perturbed point. -/
def perturbed (ε : ℂ) : Gate (s.portsOf E) ℂ :=
  Matrix.of fun ((b,i,y'),w') ((a,j,y),w) =>
    if b = a then
      ∑ t, E.aux t i j * eval (Tiny.shift (p.pos i) ε (p.idle b).2)
        (p.poly (p.group i) t (y',w') (y,w))
    else 0

/-! ## Cells -/

abbrev Index := p.G × Tiny.Point p.d (s.k+p.n)
abbrev Wire := p.Rest × S

def shape (l : p.Index) : CellShape where
  P := {w : p.Wire // p.group w.2 = l.1}
  U := Y ⊕ Y'
  V := E.Tag

def wireCoeff (j i : p.Wire) (t : E.Tag) : ℂ :=
  if i.1 = j.1 then E.aux t i.2 j.2 else 0

def cell (ε : ℂ) (l : p.Index) : Gate (s.portsOf E) ℂ :=
  Matrix.of fun ((b,i,y'),w') ((a,j,y),w) =>
    if p.group i = l.1 then
      ∑ t,
        Tiny.left (p.pos i) ε (p.idle a).2 l.2 *
        Tiny.right (p.pos i) ε (p.idle b).2 l.2 *
        p.wireCoeff ((p.idle a).1,j) ((p.idle b).1,i) t *
        eval (Tiny.coord l.2) (p.poly (p.group i) t (y',w') (y,w))
    else 0

/-! ## Accounting -/

end Plan

end Setup

/-! ## Compiler principle -/

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Accuracy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Accuracy of scalar continuation

Our fixed schedule loses a factor two in Taylor length per step. There is an
error exponent gain at each step which makes propagation straightforward.
The estimate is uniform even in the number of steps.
-/

section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Real (exp)
open Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {x y : ℂ} {n : ℕ} {k : ℝ}

/-- Control for analytic data around a center. -/
structure OnDisk (k h : ℝ) (x : ℂ) (f : ℂ → E) : Prop where
  diff : DiffContOnCl ℂ f (ball x (exp (-k)))
  bound : ∀ z ∈ sphere x (exp (-k)), ‖f z‖ ≤ exp h

/-- Holomorphic continuation along a sufficiently fine chain,
with growth bound `exp h`. -/
structure Trail (k h : ℝ) (t : ℕ) (z : ℕ → ℂ) (f : ℕ → ℂ → E) : Prop where
  disk : ∀ i ≤ t, OnDisk k h (z i) (f i)
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Model
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport model lemmas

In particular for changing endpoint frames.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Matrix MatrixApprox
open Real (log)
open scoped Kronecker

variable {X Y X' Y' : Type*} {m n : ℕ}
  {S : Set (Matrix X Y ℂ)} {F M : Matrix (X × Fin m) (Y × Fin n) ℂ}
  {h p r j : ℝ} {d : ℂ} {g : Matrix X Y ℂ}

variable [Fintype X] [Fintype Y] (a : Matrix Y Y' ℂ) (b : Matrix X' X ℂ)
  {S' : Set (Matrix X' Y' ℂ)} {u v c : ℝ}

def gauge :
    Matrix (X × Fin m) (Y × Fin n) ℂ →ₗ[ℂ] Matrix (X' × Fin m) (Y' × Fin n) ℂ where
  toFun F :=
    (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * F *
      (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
  map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Parameters
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Localization parameters for the continuation theorem

`X` is the target accuracy multiplier in the continuation theorem.
We localize with multiplier `Y` at scale `h`, with
`h` of order `m / X²` and `Y` of order `X⁴`.
Here `m` will be the output jet length and `t` the number of
links of the chain.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

def pathLen (D Y : ℝ) (t : ℕ) : ℕ :=
  t + 1 + ⌈D * Y^2⌉₊

/-- Parameters for localization.
`D` is the fixed overhead constant at the localization radius. -/
structure Room (D X Y : ℝ) (t m h : ℕ) : Prop where
  one_le_D : 1 ≤ D
  one_le_X : 1 ≤ X
  Ylarge : 100 * D ≤ Y
  hlarge : 4 ≤ h
  cost : 4 * D * h ≤ m
  prec : 4 * X * m ≤ Y * h / 4
  degree : (t : ℝ) * ⌈D * h⌉₊ ≤ m / X
  testing : D * Y ≤ X^20
  charge : pathLen D Y t * (2 * (m / X^20)) ≤ h / 100
  length : pathLen D Y t + ⌈Y⌉₊ * pathLen D Y t ≤ ⌈X^20⌉₊

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_L_Payload
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jets in a payload (§§L.2–9 of paper 1, analytic part)

This file states the complex-analytic jet programming theorem we need
(`JetTheorem`). It combines:

* uniform continuation for the good operation;
* localization (extraction of paths) for the terminal operation;
* the generic-rank mechanism for bridging two payloads.

Think of a payload as the same operator script in two languages:
a raw one over the ring of power series and a model one in flat coordinates.
It also specifies the changes of coordinates. With regularity and quantitative
bounds on this data, `JetTheorem` guarantees approximations of **single gates**,
each comprising many jet shortenings and station calls.

We allow bad conditioning in the raw coordinates, useful for working in
algebraic bundle frames with uniformity in the number of sheets (see the
application in §B). Analytic bounds can instead be expressed via
auxiliary physical coordinates. This setting handles even the *good* operation,
asked only to work modulo low rank. When bridging, raw coordinates suffice.

Norm bounds are mostly logarithmic; logs natural throughout. Inputs use
operator norms (on sup-norm spaces); results use `MatrixApprox.Near`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Curves.Kernel MatrixApprox
open Matrix
open scoped Kronecker

/-! ## Coordinate conventions -/

variable {K X X' Y Y' : Type}

/-- Taylor expansion of a function into matrices. -/
def matSeries (x : ℂ) (f : ℂ → Matrix Y X ℂ) :
    Matrix Y X (PowerSeries ℂ) :=
  of fun i j => taylorSeries x (fun z => f z i j)

/-! ## Payload specification -/

open Path.Homotopic.Quotient

/-! ## Quantitative regularity of the data -/

/-! ## Path expansions -/

/-! ## Bridge test -/

/-! ## The quantitative theorem -/

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_L_TapeAlgebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix identities for jets

`pack n` stacks the first `n` coefficients of a power series matrix vertically.
Multiplying power series = lower triangular convolution on coefficients.
For polynomials (`packPoly`), we also consider translation.

Also `probe`, stacking coefficients horizontally in reverse order:
`probe n A * pack n B` is a single coefficient of a product.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open scoped Kronecker Polynomial PowerSeries

variable {K I J S T : Type}

section Pack
variable [CommSemiring K]

def pack (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix (Fin n × I) J K :=
  Matrix.of fun i j => PowerSeries.coeff i.1 (A i.2 j)

def asSeries (A : Matrix I J K[X]) : Matrix I J K⟦X⟧ :=
  A.map Polynomial.coeToPowerSeries.ringHom

def packPoly (n : ℕ) (A : Matrix I J K[X]) : Matrix (Fin n × I) J K :=
  pack n (asSeries A)

@[simp] theorem asSeries_apply (A : Matrix I J K[X]) (i j) :
    asSeries A i j = A i j := rfl

variable {n : ℕ}

def unpack (M : Matrix (Fin n × I) J K) : Matrix I J K[X] :=
  Matrix.of fun i j => ∑ k, Polynomial.monomial (k : Fin n) (M (k,i) j)

end Pack

section Conv
open PowerSeries

variable [CommSemiring K] {n m l : ℕ}

@[simp] theorem conv_zero : conv m n (0 : Matrix I J K⟦X⟧) = 0 := by
  ext; simp [conv]

end Conv

section Shift
open Polynomial

variable [CommSemiring K] {n m : ℕ}

def move (x : K) (A : Matrix I J K[X]) := A.map (taylor x)

@[simp] theorem move_apply (x : K) (A : Matrix I J K[X]) (i j) :
    move x A i j = taylor x (A i j) := rfl

@[simp] theorem move_zero (A : Matrix I J K[X]) : move 0 A = A := by ext; simp

end Shift

section Layout
variable {X Y P Q U : Type}

@[simp] theorem layout_one [Zero K] [One K] [DecidableEq I] [DecidableEq X] [DecidableEq P] :
    layout (1 : Matrix (I × X × P) (I × X × P) K) = 1 :=
  Matrix.submatrix_one_equiv _

end Layout

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_L_TapeBounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost of jet programs

For the norm bounds here we use the supremum entry norm in ultrametric
spaces, and otherwise the ℓ∞ operator norm (max absolute row sum).
This convention makes rectangular multiplication always submultiplicative.
(The former is also an ℓ∞ operator norm, though not the one given by row
sums.)

`Paid b A` indicates the norm bound exp b in this convention.
There is no rank/dimension factor in the resulting tape bounds.

Logs natural throughout.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Matrix MatrixApprox
open Real (exp)
open scoped Kronecker

variable {K U V W X Y : Type} [NormedField K]
  [Fintype U] [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
  {a b : ℝ} {A B : Matrix U V K}

open Classical in
/-- Charge for adding two terms at the same cost bound. -/
def fee (K : Type) [NormedField K] : ℝ :=
  if IsUltrametricDist K then 0 else 1

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_L_MatSeries
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix series in the jet theory

Taylor expansion API, norm estimates in the sup operator norm, inverse
coordinate change formulas.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Matrix
open scoped Kronecker Polynomial PowerSeries Topology
open Filter Metric

section
variable {I J S T : Type} {f f' : ℂ → Matrix I J ℂ} {g : ℂ → Matrix J S ℂ}
  {x : ℂ} {r : ℝ}

@[simp] theorem matSeries_constantCoeff (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    (matSeries x f).map PowerSeries.constantCoeff = f x :=
  Matrix.ext fun _ _ => constantCoeff_taylorSeries ..

variable [Fintype I] [Fintype J] [Fintype S] [Fintype T]


open Real


/-! ## Action on finite jets -/

/-- Action by multiplication on `m`-jets at `x`. -/
abbrev germJet (m : ℕ) (x : ℂ) (f : ℂ → Matrix I J ℂ) :=
  conv m m (matSeries x f)


end
/-! ## Memory and warping -/

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_InHull
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mass-bounded complex linear combinations

Used especially for path sums in continuation lemmas, where it is helpful
to retain control of coefficients while taking sums and products.
-/

section

namespace OAI.NumberTheory.Transcendence
variable {E F G : Type*}

section
variable [AddCommGroup E] [Module ℂ E]

/-- A combination from `S` with sum of coefficient norms at most the given cost. -/
inductive InHull (S : Set E) : ℝ → E → Prop where
| zero : InHull S 0 0
| atom {x : E} (hx : x ∈ S) (a : ℂ) : InHull S ‖a‖ (a • x)
| add {x y : E} {s t : ℝ} :
    InHull S s x → InHull S t y → InHull S (s+t) (x+y)
| mono {x : E} {s t : ℝ} :
    InHull S s x → s ≤ t → InHull S t x

namespace InHull
variable {S S' : Set E} {s t : ℝ} {x : E}

theorem of_mem (hx : x ∈ S) : InHull S 1 x := by simpa using atom hx 1

end InHull
end

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_HullApprox
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximate combinations

For tracking bounded expansions and their error with a common precision budget.
-/

section
namespace OAI.NumberTheory.Transcendence

open Real (exp log)

variable {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- Norm-bounded and approximable by a combination, with precision
relative to the bound. Natural logarithmic conventions. -/
def HullApprox (S : Set E) (h p : ℝ) (x : E) : Prop :=
  ‖x‖ ≤ exp h ∧ ∃ y, InHull S (exp h) y ∧ ‖y‖ ≤ exp h ∧ ‖x - y‖ ≤ exp (h - p)

namespace HullApprox
variable {S : Set E} {h p : ℝ} {x : E}

theorem of_hull (hx : InHull S (exp h) x) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  ⟨hb, x, hx, hb, by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le⟩

theorem of_mem (hx : x ∈ S) (hh : 0 ≤ h) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  of_hull ((InHull.of_mem hx).mono (Real.one_le_exp_iff.mpr hh)) hb

end HullApprox
end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Poly
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vector polynomials and extension costs

We use an unbundled degree condition `Poly` on vector-valued functions
so that API does not depend on bases or the choice of a coefficient array.
This is equivalent to ordinary polynomiality of the coordinates
in any basis. Here we give conversions, operations, and links to analysis.
Also some lemmas about `Extends`, including a coarse norm comparison.
-/

noncomputable section

open Set

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {M N T ι : Type*} {n m : ℕ}

namespace Poly

/-! ## Conversions -/

open Polynomial

/-! ## Analysis -/

section

variable [NormedAddCommGroup M] [NormedSpace ℂ M] {P : ℂ → M}

lemma analyticAt (hP : Poly n P) (z : ℂ) : AnalyticAt ℂ P z := by
  obtain ⟨f, hf⟩ := hP
  rw [funext hf]
  exact Finset.analyticAt_fun_sum _ (fun _ _ => (analyticAt_id.pow _).smul analyticAt_const)

open Metric

end

/-! ## Finite-dimensional polynomial spaces -/

section

variable [AddCommGroup M] [Module ℂ M]

def synth (n : ℕ) (g : ι → ℂ) : (Fin (n + 1) → M) →ₗ[ℂ] (ι → M) where
  toFun f i := ∑ j, (g i) ^ j.val • f j
  map_add' f f' := by ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

variable (M) in
/-- Polynomial space, restricting along any map. -/
def space (n : ℕ) (g : ι → ℂ) : Submodule ℂ (ι → M) :=
  (synth n g).range

instance instFiniteDimensionalComplexSubtypeForallMemSubmoduleSpace [FiniteDimensional ℂ M] (n : ℕ) (g : ι → ℂ) :
    FiniteDimensional ℂ (space M n g) := by
  unfold space; infer_instance

end

end Poly

/-! ## Seminorm estimates -/

/-! ## Extension costs -/

/-! ## Approximation with point-dependent tolerances -/

@[expose]
def PolyApprox [AddCommGroup M] [Module ℂ M]
    (n : ℕ) (g : ι → ℂ) (p : ι → Seminorm ℂ M) (d : ι → ℝ) (q : ι → M) : Prop :=
  ∃ P, Poly n P ∧ ∀ i, p i (q i - P (g i)) ≤ d i

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Passage
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

def disk (k : ℝ) (z : ℂ) : Set ℂ := closedBall z (exp (-k))

lemma disk_mem (z : ℂ) : disk k z ∈ 𝓝 z := closedBall_mem_nhds _ (Real.exp_pos _)

def DiskHull (k : ℝ) (m : ℕ) (p : ℝ) (S : Set (Matrix ι ι ℂ))
    (z : ℂ) (f : ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ w ∈ disk k z, AnalyticAt ℂ f w ∧ HullApprox S m p (f w)

structure Journey (k : ℝ) (t : ℕ) (z : ℕ → ℂ) : Prop where
  large : 1 ≤ k
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  size : ∀ i ≤ t, ‖z i - z t‖ ≤ exp k

structure Passage (k : ℝ) (t m : ℕ) (p : ℝ) (z : ℕ → ℂ)
    (S : Set (Matrix ι ι ℂ)) (T : Matrix ι ι ℂ) where
  f : ℕ → ℂ → Matrix ι ι ℂ
  g : ℂ → Matrix ι ι ℂ
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)
  last : ∀ᶠ w in 𝓝 (z t), g w * f t w = T
  Sf : Set (Matrix ι ι ℂ)
  Sg : Set (Matrix ι ι ℂ)
  mul : ∀ a ∈ Sg, ∀ b ∈ Sf, a * b ∈ S
  disk_f : ∀ i ≤ t, DiskHull k m p Sf (z i) (f i)
  disk_g : DiskHull k m p Sg (z t) g

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Splitting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

open scoped Matrix
variable {I J : Type}

namespace EtaleTrace

/-- Two bases are dual under the trace pairing. -/
def Dual (b c : Basis I R A) : Prop :=
  ∀ a i, Algebra.trace R A (a * c i) = b.repr a i

namespace Dual

variable {b c : Basis I R A} (d : Dual b c)
include d

theorem trace (a : A) (i : I) : Algebra.trace R A (a * c i) = b.repr a i := d _ _

open KaehlerDifferential

end Dual

end EtaleTrace

end OAI.NumberTheory.Transcendence

/-! ## Specialization to covers -/
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_Laurent_Puiseux
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

lemma mulAux {S : Type*} [CommRing S] (a x b y s : S) :
    (a+s*x)*(b+s*y) = a*b + s*(a*y + x*(b+s*y)) := by ring

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exists_root_unit {u : K⟦X⟧} (hu : IsUnit u) {n : ℕ} (hn : 0 < n) :
    ∃ v, IsUnit v ∧ v ^ n = u := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff u) hn
  have ha' : a ≠ 0 := by
    rintro rfl
    exact (hu.map constantCoeff).ne_zero (ha.symm.trans (zero_pow hn.ne'))
  obtain ⟨v, hv, h'⟩ := HenselianRing.is_henselian (I := Ideal.span {X})
    _ (Polynomial.monic_X_pow_sub_C u hn.ne') (C a)
    (by simp [Ideal.mem_span_singleton, X_dvd_iff, ha])
    (by
      apply IsUnit.map
      rw [isUnit_iff_constantCoeff, map_sub, Polynomial.derivative_X_pow]
      simp [ha', hn.ne'])
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero, constantCoeff_C] at h'
  exact ⟨v, by rw [isUnit_iff_constantCoeff, h']; exact ha'.isUnit,
    by simpa [Polynomial.IsRoot, sub_eq_zero] using hv⟩

set_option synthInstance.maxHeartbeats 200000 in
omit [CharZero K] in
/-- Extend a point to an integral extension. -/
theorem extends_point {R : Type*} [CommRing R] (B : Type*) [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B] (h : Injective (algebraMap R B)) (f : R →+* K) :
    ∃ g : B →+* K, ∀ x, g (algebraMap R B x) = f x := by
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQP⟩ := P.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal B) (by
    change RingHom.ker _ ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
    exact bot_le)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  let : Algebra (R ⧸ P) K := f.kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ P) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr f.kerLift_injective
  let g : (B ⧸ Q) →ₐ[R ⧸ P] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun x => g.commutes (Ideal.Quotient.mk P x)⟩

theorem series_ext {R S : Type*} [CommRing R] [CommRing S] (f g : R⟦X⟧ →+* S⟦X⟧)
    (hC : ∀ a, f (C a) = g (C a)) (hX : f X = g X) (hg : X ∣ g X)
    (x : R⟦X⟧) : f x = g x := by
  have h (n : ℕ) : X ^ n ∣ f x - g x := by
    induction n generalizing x with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      let a := constantCoeff x
      obtain ⟨y, hy⟩ : X ∣ x - C a := X_dvd_iff.mpr (by simp [a])
      rw [pow_succ', sub_eq_iff_eq_add.mp hy, map_add, map_add, hC, add_sub_add_right_eq_sub,
          map_mul, map_mul, hX, ← mul_sub]
      exact mul_dvd_mul hg (ih y)
  ext n
  have := X_pow_dvd_iff.mp (h (n+1)) n (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

open Polynomial
open scoped TensorProduct

theorem equiv_pi {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [Module.Finite k B] [Algebra.FormallyUnramified k B]
    {s : Set B} (hs : Algebra.adjoin k s = ⊤) {P : Polynomial k}
    (hp : P ≠ 0) (hsplit : P.Splits) (h : ∀ x ∈ s, aeval x P = 0) :
    ∃ n : ℕ, Nonempty (B ≃ₐ[k] (Fin n → k)) := by
  have := Algebra.FormallyUnramified.isReduced_of_field k B
  have : IsArtinianRing B := isArtinian_of_tower k inferInstance
  have surj (i : MaximalSpectrum B) : Surjective (algebraMap k (B ⧸ i.asIdeal)) := by
    let q := Ideal.Quotient.mkₐ k i.asIdeal
    have hc : Algebra.adjoin k s ≤ (⊥ : Subalgebra k (B ⧸ i.asIdeal)).comap q := by
      rw [Algebra.adjoin_le_iff]
      intro x hx
      change q x ∈ (algebraMap k _).range
      apply hsplit.mem_range_of_isRoot hp
      rw [IsRoot, eval_map_algebraMap, aeval_algHom_apply, h x hx, map_zero]
    rw [hs] at hc
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hc (Algebra.mem_top (x := x))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (MaximalSpectrum B)
  let g (i : MaximalSpectrum B) :=
    (AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ i.asIdeal))
      ⟨(algebraMap k _).injective, surj i⟩).symm
  exact ⟨n, ⟨((IsArtinianRing.equivPi B).restrictScalars k).trans <|
    (AlgEquiv.piCongrRight g).trans (AlgEquiv.piCongrLeft' k (fun _ => k) e)⟩⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Puiseux
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Branch
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- None = infinity. -/
def coord (x : Option K) (e : ℕ+) : K⸨X⸩ :=
  match x with
  | none => single (-(e : ℤ)) 1
  | some y => C y + single (e : ℤ) 1

variable (x : Option K) (e : ℕ+)

@[simp] theorem coord_none :
    coord (none : Option K) e = single (-(e : ℤ)) 1 := rfl

@[simp] theorem coord_some (y : K) :
    coord (some y) e = C y + single (e : ℤ) 1 := rfl

theorem eval₂_single_eq (f : K[X]) (n : ℤ) :
    f.eval₂ C (single n 1) =
      ∑ i ∈ Finset.range (f.natDegree + 1), single ((i : ℤ)*n) (f.coeff i) := by
  simp [eval₂_eq_sum_range, single_pow, C_apply, single_mul_single]

theorem coeff_eval₂_single (f : K[X]) {n : ℤ} (hn : n ≠ 0) (m : ℕ) :
    (f.eval₂ C (single n 1)).coeff ((m : ℤ)*n) = f.coeff m := by
  rw [eval₂_single_eq]
  simp [coeff_single, mul_left_inj' hn]
  exact fun h => (coeff_eq_zero_of_natDegree_lt h).symm

theorem coeff_eval₂_single_ne (f : K[X]) {n j : ℤ} (h : ∀ m : ℕ, j ≠ (m : ℤ)*n) :
    (f.eval₂ C (single n 1)).coeff j = 0 := by
  simp [eval₂_single_eq, h]

theorem ne_zero_eval₂_single {f : K[X]} (hf : f ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    f.eval₂ C (single n 1) ≠ 0 := by
  intro h
  exact hf (Polynomial.ext fun m => by rw [← coeff_eval₂_single f hn m, h]; simp)
variable (ι : k →+* K)

theorem eval₂_coord_some (f : k[X]) (y : K) :
    f.eval₂ (C.comp ι) (coord (some y) e) =
      (taylor y (f.map ι)).eval₂ C (single (e : ℤ) 1) := by
  rw [← eval₂_map, taylor_apply, eval₂_comp]
  simp [add_comm]

theorem eval₂_coord_ne {f : k[X]} (hf : f ≠ 0) :
    f.eval₂ (C.comp ι) (coord x e) ≠ 0 := by
  have hf' := Polynomial.map_ne_zero (f := ι) hf
  cases x with
  | none => rw [← eval₂_map]; exact ne_zero_eval₂_single hf' (neg_ne_zero.mpr (by positivity))
  | some y =>
    rw [eval₂_coord_some]
    exact ne_zero_eval₂_single (mt (taylor_eq_zero _ _).mp hf') (by positivity)
end Line

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Covering
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-! ## Profinite lifting through finite covers -/

universe u
variable {E D X Y : Type u}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {x y : X}

namespace Covering

variable {p : E → X} (hp : IsCoveringMap p)

section
variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]

theorem covering_fst : IsCoveringMap (Prod.fst : X × A → X) := by
  intro x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := A)
  let e : ((Prod.fst : X × A → X) ⁻¹' univ) ≃ₜ ↥(univ : Set X) × A :=
    { toFun := fun a => (⟨a.val.1,trivial⟩,a.val.2)
      invFun := fun a => ⟨(a.1,a.2),trivial⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨inferInstance,univ,trivial,isOpen_univ,isOpen_univ,e,fun _ => rfl⟩

end

end Covering

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_M_RHRadial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moderate growth from regular singularity

For multivalued solutions of a linear ODE in a punctured disk, we need
moderate growth *along some choice among the solution branches at each
point*. In fact we don't require such a choice to be continuous etc.
This file proves the estimate by Gronwall along each radial line, starting
on a fixed circle inside the disk. Rather than assuming a specific ODE,
we assume its consequence, a suitable bound for the derivative.

Branches are given by path classes in a punctured plane. We allow a
reparametrization of the domain, e.g., to work at infinity.
-/

section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Curves

variable {E : Type*} [NormedAddCommGroup E]

/-- At most polynomial growth in `‖z - a‖⁻¹` as `z` approaches `a`. -/
def Moderate (f : ℂ → E) (a : ℂ) : Prop :=
  ∃ n : ℕ, f =O[𝓝[≠] a] (fun z => (z - a)⁻¹ ^ n)

variable {a : ℂ}

namespace Moderate

variable {f g : ℂ → E}

theorem of_isBigO {F : Type*} [NormedAddCommGroup F] {k : ℂ → F}
    (hf : Moderate f a) (h : k =O[𝓝[≠] a] f) : Moderate k a :=
  hf.imp fun _ => h.trans

theorem of_continuousAt (h : ContinuousAt f a) : Moderate f a :=
  ⟨0, by simpa using (h.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ⟩

protected theorem const (y : E) : Moderate (fun _ => y) a := of_continuousAt continuousAt_const

theorem eventually (hf : Moderate f a) :
    ∀ᶠ n : ℕ in atTop, f =O[𝓝[≠] a] (fun z => (z - a)⁻¹ ^ n) := by
  obtain ⟨m, hm⟩ := hf
  filter_upwards [eventually_ge_atTop m] with n hn
  refine hm.trans (.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a zero_lt_one)] with z hz hz'
  have hp : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hl := (mem_ball_iff_norm.mp hz').le
  rw [one_mul, norm_pow, norm_pow, norm_inv]
  exact pow_le_pow_right₀ ((one_le_inv₀ hp).mpr hl) hn

theorem add (hf : Moderate f a) (hg : Moderate g a) :
    Moderate (fun z => f z + g z) a := by
  obtain ⟨n, hn, hn'⟩ := (hf.eventually.and hg.eventually).exists
  exact ⟨n, hn.add hn'⟩

theorem mul {F : Type*} [NormedRing F] {u v : ℂ → F}
    (hu : Moderate u a) (hv : Moderate v a) : Moderate (fun z => u z * v z) a := by
  obtain ⟨m, hm⟩ := hu
  obtain ⟨n, hn⟩ := hv
  exact ⟨m + n, by simpa only [pow_add] using hm.mul hn⟩

theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℂ → E}
    (h : ∀ i ∈ s, Moderate (u i) a) : Moderate (fun z => ∑ i ∈ s, u i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Moderate

open Metric

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_M_RHPV
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A ring of multivalued functions

Setup for paper 1 measurements. We consider algebras of multivalued
functions on a punctured plane; they are to be analytic and of moderate
growth (on chosen branches), derivative-stable and rational at a
rational basepoint. In such an algebra a single-valued function, after
multiplication by a high enough power of the denominator of the line,
is given by a rational polynomial (`PV.cleared`).
-/

section
noncomputable section

open Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Curves

open Asymptotics in
theorem Moderate.of_meromorphicAt {a : ℂ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (h : MeromorphicAt f a) : Moderate f a := by
  obtain ⟨n, hn⟩ := h
  have hb := ((hn.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {a}ᶜ))).isBigO_one ℂ)
  refine ⟨n, ((isBigO_refl (fun z => (z - a)⁻¹ ^ n) _).smul hb).congr' ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [inv_pow, inv_smul_smul₀ (pow_ne_zero _ (sub_ne_zero.mpr hz))]
  exact Eventually.of_forall fun _ => mul_one _

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Tame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH.Moderate

lemma norm {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {a : ℂ}
    (hf : Moderate f a) : Moderate (fun z => ‖f z‖) a :=
  hf.imp fun _ h => h.norm_left

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH.Moderate

namespace OAI.NumberTheory.Transcendence.Curves

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure TameFn (z : X → ℂ) (f : X → ℂ) : Prop where
  hol {s : ℂ → X} {a : ℂ} : ContinuousAt s a → AnalyticAt ℂ (z ∘ s) a →
    AnalyticAt ℂ (f ∘ s) a
  growth {s : ℂ → X} {a : ℂ} : MeromorphicAt (z ∘ s) a → Moderate (f ∘ s) a

namespace TameFn
variable {z : X → ℂ} {w : Y → ℂ} {f g : X → ℂ}

lemma const (c : ℂ) : TameFn z (fun _ => c) :=
  ⟨fun _ _ => analyticAt_const, fun _ => .const _⟩

lemma add (hf : TameFn z f) (hg : TameFn z g) : TameFn z (f + g) :=
  ⟨fun hs h => (hf.hol hs h).add (hg.hol hs h), fun h => (hf.growth h).add (hg.growth h)⟩

lemma mul (hf : TameFn z f) (hg : TameFn z g) : TameFn z (f * g) :=
  ⟨fun hs h => (hf.hol hs h).mul (hg.hol hs h), fun h => (hf.growth h).mul (hg.growth h)⟩

lemma comp (hf : TameFn z f) {p : Y → X} (hp : Continuous p) (hw : ∀ y, z (p y) = w y) :
    TameFn w (f ∘ p) := by
  obtain rfl : w = z ∘ p := (funext hw).symm
  exact ⟨fun hs h => hf.hol (hp.continuousAt.comp hs) h, fun h => hf.growth (s := p ∘ _) h⟩

end TameFn

def tameAlgebra (z : X → ℂ) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | TameFn z f}
  add_mem' := TameFn.add
  mul_mem' := TameFn.mul
  algebraMap_mem' := TameFn.const

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Fields_Automorphism
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers_1 _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

theorem exists_adjoin_equiv (ha : AlgebraicIndependent F a)
    (hb : AlgebraicIndependent F b) :
    ∃ e : adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀ i, (e ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ : D) = b i := by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField, fun i => ?_⟩
  let p : MvPolynomial I F := MvPolynomial.X i
  have h : ha.aevalEquivField (algebraMap _ _ p) =
      ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe]; exact MvPolynomial.aeval_X ..)
  rw [← h, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..

theorem exists_algHom_tb [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : AlgebraicIndependent F b) :
    ∃ f : E →ₐ[F] D, ∀ i, f (a i) = b i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha.1 hb
  have := ha.isAlgebraic_field
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f, fun i => ?_⟩
  have h := DFunLike.congr_fun hf ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)

theorem cancel_small {x y z t : Cardinal.{u}} (h₁ : x + y = t) (h₂ : x + z = t)
    (h : x < ℵ₀ ∨ x < t) : y = z := by
  rcases lt_or_ge x ℵ₀ with hf | hi
  · rw [add_comm] at h₁ h₂
    exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
      (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
  have hx := h.resolve_left hi.not_gt
  have hi' := hi.trans hx.le
  have eq {w : Cardinal} (hw : x + w = t) : w = t :=
    (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw' =>
      (add_lt_of_lt hi' hx hw').ne hw)
  exact (eq h₁).trans (eq h₂).symm

end OAI.NumberTheory.Transcendence.Fields
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_LinearAlgebra_SpanMap
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

namespace Submodule

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {σ : R →+* S} {τ : S →+* T}

/-- Span of the image of a submodule by a semilinear map. -/
def spanMap (f : M →ₛₗ[σ] N) (p : Submodule R M) : Submodule S N :=
  span S (f '' p)

lemma mem_spanMap_of_mem (f : M →ₛₗ[σ] N) {p : Submodule R M} {x} (hx : x ∈ p) :
    f x ∈ p.spanMap f :=
  subset_span ⟨x, hx, rfl⟩

lemma spanMap_le_iff_le_comap {f : M →ₛₗ[σ] N} {p : Submodule R M} {q : Submodule S N} :
    p.spanMap f ≤ q ↔ p ≤ q.comap f :=
  span_le.trans Set.image_subset_iff

variable (f : M →ₛₗ[σ] N)

lemma spanMap_span (s : Set M) :
    (span R s).spanMap f = span S (f '' s) :=
  eq_of_forall_ge_iff fun _ => by
    rw [spanMap_le_iff_le_comap, span_le, span_le, Set.image_subset_iff]; rfl

end Submodule
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Descent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Riemann existence: descent

We mark finitely many points above rational bases, chosen so evaluations
give coordinates on a sufficiently large normalized piece (`W`). Topology
classifies covers with such markings by a finite set. Full faithfulness
transports this to algebra. For each pair of Galois conjugates getting the
same classification key, we thus have an isomorphism respecting markings.
These collectively give semilinear self-transformations of the original
cover; they preserve `W` and act through its marked coordinates.

The transformations have fixed field finite over the ground field (by
the key property). On the other hand the invariant subring spans the
cover (the pivot basis of `W` consists of invariants). So the invariant
subring realizes descent.
-/

section
noncomputable section

open Module

namespace OAI.NumberTheory.Transcendence.Curves


variable {K F V : Type*} [Field K] [Field F] [Algebra F K]

variable {k : Type} [Field k] [Algebra k ℂ]

namespace Cover

local notation "G" => ℂ ≃ₐ[k] ℂ

abbrev AutHom (σ : G) : ℂ →+* ℂ := σ.toAlgHom.toRingHom

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Shuffle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word shuffles

Two words shuffle to a list of words (retaining multiplicities). A functional
respects shuffles if its value on these lists, extended by summation, is the
product of its values. Used for iterated integrals and multiple zeta values.
-/

section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α β M N R : Type*}

/-- Inner recursion for `shuffles`. -/
def shufflesStep (a : α) (u : List α) (tail : List α → List (List α)) :
    List α → List (List α)
  | [] => [a :: u]
  | b :: v => (tail (b :: v)).map (a :: ·) ++ (shufflesStep a u tail v).map (b :: ·)

/-- All shuffles of two lists, retaining multiplicities. -/
def shuffles : List α → List α → List (List α)
  | [] => fun v => [v]
  | a :: u => shufflesStep a u (shuffles u)

@[simp] theorem shuffles_nil_left (v : List α) : shuffles [] v = [v] := rfl

@[simp] theorem shuffles_nil_right (u : List α) : shuffles u [] = [u] := by cases u <;> rfl

theorem shuffles_cons_cons (a b : α) (u v : List α) : shuffles (a :: u) (b :: v) =
    ((shuffles u (b :: v)).map (a :: ·)) ++ ((shuffles (a :: u) v).map (b :: ·)) := rfl

variable {u v w : List α}

/-- Recursion on two words as for shuffles. -/
@[elab_as_elim]
theorem shuffles_induction {motive : List α → List β → Prop}
    (nil_left : ∀ v, motive [] v)
    (nil_right : ∀ u, motive u [])
    (cons : ∀ a u b v, motive u (b :: v) → motive (a :: u) v → motive (a :: u) (b :: v))
    (u v) : motive u v := by
  induction u generalizing v with
  | nil => exact nil_left _
  | cons a u hu =>
    induction v with
    | nil => exact nil_right _
    | cons b v hv => exact cons _ _ _ _ (hu _) hv

theorem shuffles_map (f : α → β) (u v : List α) :
    shuffles (u.map f) (v.map f) = (shuffles u v).map (List.map f) := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    simp only [List.map_cons] at h h' ⊢
    rw [shuffles_cons_cons, shuffles_cons_cons, h, h']
    simp [Function.comp_def]

theorem perm_of_mem_shuffles (h : w ∈ shuffles u v) : w.Perm (u ++ v) := by
  induction u, v using shuffles_induction generalizing w with
  | nil_left => simp_all
  | nil_right => simp_all
  | cons a u b v hu hv =>
    simp only [shuffles_cons_cons, List.mem_append, List.mem_map] at h
    rcases h with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩
    · exact List.Perm.cons a (hu h)
    · exact (List.Perm.cons b (hv h)).trans List.perm_middle.symm

theorem length_shuffles (u v : List α) :
    (shuffles u v).length = (u.length + v.length).choose u.length := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    rw [shuffles_cons_cons, List.length_append, List.length_map, List.length_map, h, h']
    simp only [List.length_cons]
    rw [show u.length + (v.length + 1) = u.length + 1 + v.length by omega]
    exact (Nat.choose_succ_succ _ _).symm

theorem shuffles_replicate (a : α) (m n : ℕ) :
    shuffles (List.replicate m a) (List.replicate n a) =
    List.replicate ((m + n).choose m) (List.replicate (m + n) a) := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [length_shuffles], ?_⟩
  intro w hw
  have h := perm_of_mem_shuffles hw
  rw [← List.replicate_add] at h
  rw [List.eq_replicate_iff]
  simp [h.length_eq, h.mem_iff]

/-! ## Shuffle sums -/

section
variable [AddMonoid M] {f g : List α → M}

/-- Sum a function over shuffles. -/
def shuffleSum (f : List α → M) (u v : List α) : M :=
  ((shuffles u v).map f).sum

@[simp] theorem shuffleSum_nil_left (f : List α → M) (v : List α) :
    shuffleSum f [] v = f v := by simp [shuffleSum]

@[simp] theorem shuffleSum_nil_right (f : List α → M) (u : List α) :
    shuffleSum f u [] = f u := by simp [shuffleSum]

theorem shuffleSum_cons_cons (f : List α → M) (a b : α) (u v : List α) :
    shuffleSum f (a :: u) (b :: v) =
    shuffleSum (fun w => f (a :: w)) u (b :: v) +
    shuffleSum (fun w => f (b :: w)) (a :: u) v := by
  simp [shuffleSum, shuffles_cons_cons, Function.comp_def]

theorem map_shuffleSum [AddMonoid N] {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (g : F) (f : List α → M) (u v : List α) :
    g (shuffleSum f u v) = shuffleSum (fun w => g (f w)) u v := by
  simp [shuffleSum, map_list_sum, Function.comp_def]

theorem shuffleSum_map (f : List β → M) (g : α → β) (u v : List α) :
    shuffleSum f (u.map g) (v.map g) = shuffleSum (fun w => f (w.map g)) u v := by
  simp [shuffleSum, shuffles_map, Function.comp_def]

@[simp] theorem shuffleSum_zero (u v : List α) : shuffleSum (fun _ => (0 : M)) u v = 0 :=
  List.sum_map_zero

theorem shuffleSum_replicate (f : List α → M) (a : α) (m n : ℕ) :
    shuffleSum f (List.replicate m a) (List.replicate n a) =
      (m + n).choose m • f (List.replicate (m + n) a) := by
  simp [shuffleSum, shuffles_replicate]

end

variable [Semiring R]

/-- A function respects shuffle products. -/
structure IsShuffle (f : List α → R) : Prop where
  nil : f [] = 1
  shuffle (u v : List α) : shuffleSum f u v = f u * f v

theorem IsShuffle.map {f : List α → R} (hf : IsShuffle f)
    {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S] (g : F) :
    IsShuffle (fun w => g (f w)) where
  nil := by rw [hf.nil, map_one]
  shuffle u v := by rw [← map_shuffleSum, hf.shuffle, map_mul]

theorem IsShuffle.pull {f : List β → R} (hf : IsShuffle f) (g : α → β) :
    IsShuffle (fun w => f (w.map g)) where
  nil := hf.nil
  shuffle u v := by rw [← shuffleSum_map, hf.shuffle]

theorem IsShuffle.factorial_mul_replicate {f : List α → R} (hf : IsShuffle f) (a : α) (n : ℕ) :
    n.factorial * f (List.replicate n a) = f [a] ^ n := by
  induction n with
  | zero => simp [hf.nil]
  | succ n ih =>
    have h := hf.shuffle (List.replicate n a) (List.replicate 1 a)
    rw [shuffleSum_replicate, nsmul_eq_mul, Nat.choose_succ_self_right, List.replicate_one] at h
    rw [pow_succ, ← ih, Nat.factorial_succ, Nat.mul_comm, Nat.cast_mul, mul_assoc, h, mul_assoc]

end OAI.NumberTheory.Transcendence.Curves
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Matrix_Shift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

def ShiftGE [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j < a → M i j = 0

def ShiftHomog [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j ≠ a → M i j = 0

def shiftPart [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Matrix m n R :=
  .of fun i j => if d i - e j = a then M i j else 0


theorem ShiftHomog.ge [Zero R] (h : ShiftHomog d e a M) : ShiftGE d e a M :=
  fun _ _ hij => h hij.ne


namespace ShiftGE

theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]


theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    ShiftGE d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k < a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), _root_.MulZeroClass.mul_zero]

protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f 0 N) :
    ShiftGE d f a (M*N) := add_zero a ▸ h.mul h'

end ShiftGE

namespace ShiftHomog


theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k ≠ a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]

end ShiftHomog

theorem shiftPart_apply [Zero R] (i) (j) :
    shiftPart d e a M i j = if d i - e j = a then M i j else 0 := rfl

protected theorem ShiftHomog.diagonal [DecidableEq m] [Zero R] (d : m → ℤ) (v : m → R) :
    ShiftHomog d d 0 (diagonal v) :=
  fun i j hij => diagonal_apply_ne _ (by rintro rfl; simp at hij)

protected theorem ShiftHomog.one [DecidableEq m] [Zero R] [One R] :
    ShiftHomog d d 0 (1 : Matrix m m R) :=
  ShiftHomog.diagonal _ _

protected theorem ShiftGE.one [DecidableEq m] [Zero R] [One R] :
    ShiftGE d d 0 (1 : Matrix m m R) := ShiftHomog.one.ge

section

variable [DecidableEq m] [Fintype m] {A : Matrix m m R}

theorem ShiftGE.pow [Semiring R] (h : ShiftGE d d a A) (k : ℕ) :
    ShiftGE d d (k * a) (A ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact .one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem ShiftGE.isNilpotent [Semiring R] (h : ShiftGE d d 1 A) :
    IsNilpotent A := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun ij : m × m => d ij.1 - d ij.2)).bddAbove
  refine ⟨b.toNat + 1, ?_⟩
  ext i j
  exact h.pow _ (lt_of_le_of_lt (hb (Set.mem_range_self (i,j))) (by simp))

end

/-- Degree cocharacter on a ℤ-graded free module. -/
def gradeUnit [DecidableEq m] [Fintype m] [CommRing R]
    (d : m → ℤ) : Rˣ →* GL m R where
  toFun x :=
    { val := diagonal (fun i => (x ^ d i).val)
      inv := diagonal (fun i => ((x ^ d i)⁻¹).val)
      val_inv := by rw [diagonal_mul_diagonal]; simp
      inv_val := by rw [diagonal_mul_diagonal]; simp }
  map_one' := by
    apply Units.ext
    change diagonal _ = 1
    simp
  map_mul' x y := by
    apply Units.ext
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    simp [mul_zpow]

theorem gradeUnit_val [DecidableEq m] [Fintype m] [CommRing R]
    (x : Rˣ) : (gradeUnit d x).val = diagonal (fun i => (x ^ d i).val) := rfl

/-- Degree-filtered with diagonal action x^degree. -/
def TriDeg [DecidableEq m] [Field R]
    (d : m → ℤ) (x : R) (A : Matrix m m R) : Prop :=
  ∀ i j, d i ≤ d j → A i j = if i = j then x ^ d i else 0

namespace TriDeg

variable [DecidableEq m] [Field R] {A B : Matrix m m R} {x y : R}

protected theorem diagonal : TriDeg d x (diagonal (fun i => x ^ d i)) :=
  fun _ _ _ => diagonal_apply ..

variable [Fintype m]

theorem grade (x : Rˣ) : TriDeg d x.val (gradeUnit d x).val := by
  rw [gradeUnit_val]
  simp_rw [Units.val_zpow_eq_zpow_val]
  exact .diagonal

end TriDeg

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_TatePeriod
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Notation for the Tate period -/

section
noncomputable section

open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence

/-- The Tate period (comparison direction Betti homology to de Rham homology). -/
def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I

@[simp]
lemma tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

def tatePeriodUnit : ℂˣ := Units.mk0 _ tatePeriod_ne_zero

@[simp]
lemma val_tatePeriodUnit : (tatePeriodUnit : ℂ) = tatePeriod := rfl

@[simp]
lemma conj_tatePeriod : conj tatePeriod = -tatePeriod := by
  simp [tatePeriod, map_ofNat]

@[simp]
lemma exp_tatePeriod : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_TMatrix_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- A Tate triangular matrix with prescribed Tate diagonal. -/
@[ext]
structure TMatrix (n : Type) [DecidableEq n] [Fintype n] where
  deg : n → ℤ
  P : GL n ℂ
  triangular : TriDeg deg tatePeriod P.val

end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_GM_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gm as a punctured line

Puncture at zero, with singleton index type. We consistently work with
the coordinate algebra of that punctured line; we also provide an
isomorphism with Laurent polynomials.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Polynomial

variable (k : Type) [Field k]

def puncture : Unit ↪ k := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩

@[simp] theorem puncture_apply (i) : puncture k i = 0 := rfl

open Complex

end OAI.NumberTheory.Transcendence.Curves.GM
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_FormalHol
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal holonomy

The formal solution `H` of

`dH/dz = (∑_a e_a ω_a) H,    H(0)=1`

for given Taylor expansions `ω_a`: by repeated integration of formal series,
one word at a time. Leftmost letter is outermost integration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FormalHol
open PowerSeries

variable {K L α : Type*} [Field K] [Field L]

/-- Primitive with vanishing constant term. -/
def prim (f : K⟦X⟧) : K⟦X⟧ :=
  mk fun
    | 0 => 0
    | n+1 => coeff n f / (n+1)

lemma constantCoeff_prim (f : K⟦X⟧) : constantCoeff (prim f) = 0 := by
  simp [prim]

lemma coeff_succ_prim (f : K⟦X⟧) (n : ℕ) : coeff (n+1) (prim f) = coeff n f / (n+1) :=
  coeff_mk ..

lemma derivative_prim [CharZero K] (f : K⟦X⟧) : PowerSeries.derivative K (prim f) = f := by
  ext n; rw [coeff_derivative, coeff_succ_prim, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

lemma map_prim (φ : K →+* L) (f : K⟦X⟧) : map φ (prim f) = prim (map φ f) := by
  ext (_|n) <;> simp [coeff_succ_prim, constantCoeff_prim, coeff_map]

/-- Individual word. -/
def word (ω : α → K⟦X⟧) : List α → K⟦X⟧
  | [] => 1
  | a :: l => prim (ω a * word ω l)

variable (n : ℕ) (ω : α → K⟦X⟧)

lemma map_word (φ : K →+* L) (l) :
    map φ (word ω l) = word (map φ ∘ ω) l := by
  induction l with
  | nil => simp [word]
  | cons a l ih => simp [word, map_prim, ih]

end OAI.NumberTheory.Transcendence.Curves.FormalHol
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_PoleGauge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

open Set Topology Filter

variable {α : Type} (p : α ↪ ℂ)

/-- Slitted domain centered at `x`. -/
def slit (x : ℂ) : Set ℂ :=
  {z | ∀ i, x ≠ p i → (z-p i) / (x-p i) ∈ Complex.slitPlane}

variable (x : ℂ)

theorem mem_slit : x ∈ slit p x := by
  intro i hi
  simp [sub_ne_zero.mpr hi]

theorem isOpen_slit [Finite α] : IsOpen (slit p x) := by
  apply isOpen_iff_forall_mem_open.mpr
  let U (i : {i | x ≠ p i}) :=
    (fun z => (z - p i) / (x - p i)) ⁻¹' Complex.slitPlane
  intro z hz
  exact ⟨⋂ i, U i, fun w hw i hi => mem_iInter.mp hw ⟨i, hi⟩,
    isOpen_iInter_of_finite (fun i => Complex.isOpen_slitPlane.preimage (by fun_prop)),
    mem_iInter.mpr (fun i => hz i i.prop)⟩

theorem starConvex_slit : StarConvex ℝ x (slit p x) := by
  intro z hz a b ha hb he i hi
  have := Complex.starConvex_one_slitPlane (hz i hi) ha hb he
  rw [show a • x + b • z - p i = a • (x - p i) + b • (z - p i) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, he, one_smul],
    add_div, smul_div_assoc, smul_div_assoc, div_self (sub_ne_zero.mpr hi)]
  exact this

theorem connected_slit : IsPathConnected (slit p x) :=
  (starConvex_slit p x).isPathConnected (mem_slit p x)

theorem sub_ne_zero_of_slit {z} (hz : z ∈ slit p x) (i : α) (hi : x ≠ p i) :
    z - p i ≠ 0 :=
  fun h => Complex.slitPlane_ne_zero (hz i hi) (by rw [h, zero_div])

theorem slit_of_segment {z}
    (h : ∀ i, x ≠ p i → p i ∉ segment ℝ x z) : z ∈ slit p x := by
  intro i hi
  let r := (z - p i) / (x - p i)
  by_contra hn
  have h0 : r.re ≤ 0 := le_of_not_gt (fun hr => hn (.inl hr))
  have hr : (r.re : ℂ) = r :=
    Complex.ext (by simp) (by
      simp only [Complex.ofReal_im]
      exact (not_not.mp (fun h => hn (.inr h))).symm)
  have he : (r.re : ℂ) * (x - p i) = z - p i := by
    rw [hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hi)]
  have hd : 0 < 1-r.re := by linarith
  apply h i hi
  refine ⟨-r.re / (1-r.re), 1/(1-r.re), div_nonneg (neg_nonneg.mpr h0) hd.le, by positivity, ?_, ?_⟩
  · field_simp <;> ring
  · simp only [Complex.real_smul]
    push_cast
    have hn : 1 - (r.re : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    linear_combination -he

end OAI.NumberTheory.Transcendence.Curves.Tangent

namespace OAI.NumberTheory.Transcendence.Curves

/-- Finite endpoint with nonzero tangent; tangent ignored on the ordinary locus. -/
abbrev Endpoint (k : Type*) [Field k] := k × kˣ

namespace Endpoint

variable {k k' : Type*} [Field k] [Field k']

def map (σ : k →+* k') (x : Endpoint k) : Endpoint k' :=
  (σ x.1, Units.map σ.toMonoidHom x.2)

@[simp] theorem fst_map (σ : k →+* k') (x : Endpoint k) :
    (map σ x).1 = σ x.1 := rfl

@[simp] theorem snd_map (σ : k →+* k') (x : Endpoint k) :
    ((map σ x).2 : k') = σ x.2 := rfl

end Endpoint

namespace Tangent

open Set

variable {α : Type} (p : α ↪ ℂ) (x : Endpoint ℂ)

def ray (w : ℂ) := x.1 + Complex.exp w * x.2

theorem ray_sub (w : ℂ) : ray x w - x.1 = Complex.exp w * x.2 := by simp [ray]

theorem ray_ne (w : ℂ) : ray x w ≠ x.1 :=
  sub_ne_zero.mp (by rw [ray_sub]; simp)

@[fun_prop] theorem continuous_ray : Continuous (ray x) := by unfold ray; fun_prop

theorem deriv_ray (w) : HasDerivAt (ray x) (Complex.exp w * x.2) w :=
  ((Complex.hasDerivAt_exp w).mul_const _).const_add _

def logDomain : Set ℂ := ray x ⁻¹' slit p x.1

theorem mem_logDomain_shift {w : ℂ} (hw : w ∈ logDomain p x)
    {r : ℝ} (hr : r ≤ 0) :
    w + r ∈ logDomain p x := by
  have h1 : Real.exp r ≤ 1 := Real.exp_le_one_iff.mpr hr
  have h := starConvex_slit p x.1 (show ray x w ∈ slit p x.1 from hw)
    (sub_nonneg.mpr h1) (Real.exp_pos r).le (sub_add_cancel _ _)
  have he : (1 - Real.exp r) • x.1 + Real.exp r • ray x w = ray x (w + r) := by
    simp [ray, Complex.real_smul, Complex.exp_add]
    ring
  rwa [he] at h

variable [Finite α]

theorem isOpen_logDomain : IsOpen (logDomain p x) :=
  (isOpen_slit p x.1).preimage (continuous_ray x)

theorem connected_logDomain : IsPathConnected (logDomain p x) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_slit p x.1) _ (mem_slit p x.1)
  have hp : 0 < ‖(x.2 : ℂ)‖ := norm_pos_iff.mpr x.2.ne_zero
  let R := Real.log (ε/‖(x.2 : ℂ)‖)
  let s := {w : ℂ | w.re < R}
  have hs : s ⊆ logDomain p x := by
    intro w hw
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, ray_sub, norm_mul, Complex.norm_exp, ← lt_div_iff₀ hp]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mp hw
  have hc : Convex ℝ s := convex_halfSpace_lt Complex.reCLM.isLinear R
  have h0 : ((R : ℂ)-1) ∈ s := by simp [s]
  refine ⟨_, hs h0, fun w hw => ?_⟩
  let a := min (R-w.re-1) 0
  have ha : w+a ∈ s := by
    change (w + (a : ℂ)).re < R
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [show a ≤ R-w.re-1 from min_le_left _ _]
  refine (((hc.isPathConnected ⟨_, h0⟩).joinedIn _ h0 _ ha).mono hs).trans ?_
  have hj : JoinedIn (Iic (0 : ℝ)) a 0 :=
    ((convex_Iic 0).isPathConnected ⟨_, le_refl _⟩).joinedIn _ (min_le_right _ _) _ (le_refl (0:ℝ))
  have h := hj.map (f := fun t => w + t) (by fun_prop)
  rw [Complex.ofReal_zero, add_zero] at h
  exact h.mono (image_subset_iff.mpr (fun _ ht => mem_logDomain_shift p x hw ht))

end Tangent
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Straight
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The straight path

Assume no pole on the open segment from 0 to 1. The two frames (`forward`
and `backward`) are solutions normalized at the respective ends 0 and 1;
their transition `straight` is computed in the middle. We give the
log-poly expansion to order zero, in particular the regularized
coefficients and limits when defined.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Tangent

open Set Topology Filter

variable {α : Type} (p : α ↪ ℂ)

variable [Finite α]

variable {p}

theorem half_mem : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num

theorem tendsto_poly_log (P : Polynomial ℂ) :
    Tendsto (fun t : ℝ => P.eval (Real.log t : ℂ) * t) (𝓝[>] 0) (𝓝 0) := by
  have hn (n : ℕ) : Tendsto (fun t : ℝ => (Real.log t : ℂ)^n * t) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have h' := (Complex.continuous_ofReal.tendsto _).comp (h.const_mul ((-1)^n))
    rw [mul_zero, Complex.ofReal_zero] at h'
    apply h'.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Real.exp_log (show 0 < t from ht), ← mul_assoc, ← mul_pow]
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  simpa using tendsto_finsetSum (Finset.range (P.natDegree+1))
    (fun n _ => (hn n).const_mul (P.coeff n))

end OAI.NumberTheory.Transcendence.Curves.Tangent

namespace OAI.NumberTheory.Transcendence.Curves

variable {k : Type} [Field k]

/-- The letters for the polylogarithms `Li_n ξ`.
In the MZV case `ξ=1`, giving poles zero and one. -/
def liPole (ξ : kˣ) : Bool ↪ k where
  toFun b := if b then (ξ : k)⁻¹ else 0
  inj' := by
    intro a b
    cases a <;> cases b <;> simp
    exact ξ.ne_zero.symm

@[simp] theorem liPole_false (ξ : kˣ) : liPole ξ false = 0 := rfl

@[simp] theorem liPole_true (ξ : kˣ) : liPole ξ true = (ξ : k)⁻¹ := rfl

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Geometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

lemma overhead_ge (hR : 1 ≤ R) : R ≤ overhead R :=
  le_self_pow₀ hR (by decide)

/-! ## Cores -/

/-! ## Edges -/

/-! ## Short paths -/

/-! Inclusion of punctured lines -/

/-! ## A relative motion criterion -/

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_CarrierSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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
variable {n m : ℕ}

/-! ## Words -/

/-! ## Rebasing -/

/-! ## Carrier -/

/-- Coordinate condition on grid points. -/
def GridPoint (D H : ℕ) (z : ℂ) : Prop :=
  ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧ z = (↑u + ↑v * Complex.I) / ↑D

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Carrier
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

section

/-! ## Grid -/

namespace GridPoint

variable {D H : ℕ}

/-- Finite set of grid points. -/
def points (D H : ℕ) : Finset ℂ :=
  let s := Finset.Icc (-(H : ℤ)) (H : ℤ)
  (s ×ˢ s).image fun p => (↑p.1 + ↑p.2 * Complex.I) / ↑D

@[simp] lemma mem_points (z : ℂ) : z ∈ points D H ↔ GridPoint D H z := by
  simp only [points, Finset.mem_image, Prod.exists, Finset.mem_product,
    Finset.mem_Icc, ← abs_le, GridPoint, and_assoc]
  simp_rw [eq_comm (b := z)]

end GridPoint

/-! ## Refinement -/

end

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Schottky
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective bounds on holomorphic maps omitting two values

Inputs for an elementary uniformization argument, and to control constants
in localization. We include a Bloch estimate (also used later for packing).
For Schottky, after taking a suitable log to omit the integers, lifting
through cosh gives a function omitting a net; Bloch controls its derivative.

Also convenience results about locally bounded holomorphic families.
-/

open Filter Metric Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Disc

variable {c : ℂ} {r : ℝ} {f : ℂ → ℂ}

/-! ## Lifts -/

theorem exists_log (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      (∀ z ∈ ball c r, Complex.exp (g z) = f z) ∧ g c = Complex.log (f c) := by
  have hc := mem_ball_self (x := c) hr
  have hsc : IsSimplyConnected (ball c r) := by
    have := (convex_ball c r).contractibleSpace ⟨_, hc⟩
    exact inferInstanceAs (SimplyConnectedSpace (ball c r))
  obtain ⟨h, hh, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    hf.continuousOn (by rintro ⟨x, hx, h0⟩; exact hn x hx h0)
  have hd : DifferentiableOn ℂ h (ball c r) := by
    intro z hz
    have hU := isOpen_ball.mem_nhds hz
    exact (HasDerivAt.of_comp_left (hh.continuousAt hU) (Complex.hasDerivAt_exp _)
      (hf.differentiableAt hU).hasDerivAt (Complex.exp_ne_zero _)
      (he.eventuallyEq_of_mem hU)).differentiableAt.differentiableWithinAt
  refine ⟨fun z => h z + (Complex.log (f c) - h c), hd.add_const _, ?_, by ring⟩
  intro z hz
  simp only [EqOn, Function.comp_apply] at he
  rw [Complex.exp_add, he hz, Complex.exp_sub, he hc, Complex.exp_log (hn c hc),
    div_self (hn c hc), mul_one]

theorem exists_sqrt (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      ∀ z ∈ ball c r, g z ^ 2 = f z := by
  obtain ⟨h, hd, he, -⟩ := exists_log hr hf hn
  refine ⟨fun z => Complex.exp (h z / 2), (hd.div_const _).cexp, fun z hz => ?_⟩
  rw [sq, ← Complex.exp_add, add_halves, he z hz]

/-! ## Bloch estimate -/

/-- Derivative varying in norm by a bounded factor: quantitative
open mapping, via square root of f minus an omitted value. -/
theorem local_bloch (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    {x : ℂ} {M s : ℝ} (hs : 0 < s) (hsub : closedBall x s ⊆ ball c r)
    (hx : ‖deriv f x‖ = M)
    (hM : ∀ z ∈ closedBall x s, ‖deriv f z‖ ≤ 2 * M) :
    ball (f x) (M * s / 10) ⊆ f '' ball c r := by
  intro a ha
  rw [mem_ball, dist_comm, dist_eq_norm] at ha
  have mp : 0 < M * s := by linarith [norm_nonneg (f x - a)]
  by_contra ha'
  obtain ⟨g, gd, ge⟩ := exists_sqrt hr (hf.sub_const a)
    (fun z hz => sub_ne_zero.mpr (fun e => ha' ⟨_, hz, e⟩))
  have hxc := mem_closedBall_self (x := x) hs.le
  have hU := isOpen_ball.mem_nhds (hsub hxc)
  have de : 2 * g x * deriv g x = deriv f x := by
    have hfg : (fun z => f z - a) =ᶠ[𝓝 x] g ^ 2 :=
      eventually_of_mem hU fun z hz => (ge z hz).symm
    simpa using (((gd.differentiableAt hU).hasDerivAt.pow 2).congr_of_eventuallyEq hfg).unique
      ((hf.differentiableAt hU).hasDerivAt.sub_const a)
  have hbound : ‖deriv g x‖ * s ≤ √((21 / 10) * (M * s)) := by
    rw [← le_div_iff₀ hs]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs
      (gd.diffContOnCl_ball hsub) fun z hz => Real.le_sqrt_of_sq_le ?_
    have hz' := sphere_subset_closedBall hz
    rw [← norm_pow, ge z (hsub hz')]
    have var := (convex_closedBall x s).norm_image_sub_le_of_norm_deriv_le
      (fun z' hz' => hf.differentiableAt (isOpen_ball.mem_nhds (hsub hz'))) hM hxc hz'
    rw [← dist_eq_norm_sub z x, mem_sphere.mp hz] at var
    linarith [norm_sub_le_norm_sub_add_norm_sub (f z) (f x) a]
  have bad : (M * s)^2 ≤ 4 * (M * s / 10) * (21/10 * (M * s)) := calc
    _ = 4 * ‖g x‖ ^ 2 * (‖deriv g x‖ * s)^2 := by
        rw [← hx, ← de, norm_mul, norm_mul, Complex.norm_ofNat]
        ring
    _ ≤ _ := by
        have hxg : ‖g x‖ ^ 2 ≤ M * s / 10 := by
          rw [← norm_pow, ge x (hsub hxc)]
          exact ha.le
        gcongr
        exact (Real.le_sqrt (by positivity) (by positivity)).mp hbound
  linarith [sq_pos_of_pos mp]

/-- Bloch: the image contains a disc of a definite size. -/
theorem bloch (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r)) :
    ∃ a : ℂ, ball a (‖deriv f c‖ * r / 40) ⊆ f '' ball c r := by
  rcases (norm_nonneg (deriv f c)).eq_or_lt with h | h
  · exact ⟨0, by simp [← h]⟩
  have hsub := closedBall_subset_ball (x := c) (half_lt_self hr)
  have hc := mem_closedBall_self (x := c) (half_pos hr).le
  have co : ContinuousOn (fun z => ‖deriv f z‖ * (r/2 - dist z c)) (closedBall c (r/2)) :=
    (((hf.deriv isOpen_ball).continuousOn.mono hsub).norm).mul
      (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn
  obtain ⟨x, _, hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_, hc⟩ co
  have base : ‖deriv f c‖ * (r/2) ≤ ‖deriv f x‖ * (r/2 - dist x c) := by
    simpa using hmax hc
  let s := (r/2 - dist x c) / 2
  have hs : 0 < s := half_pos (pos_of_mul_pos_right ((mul_pos h (half_pos hr)).trans_le base)
    (norm_nonneg _))
  have hds : ∀ z ∈ closedBall x s, s ≤ r/2 - dist z c := by
    intro z hz
    rw [mem_closedBall] at hz
    unfold s at *
    linarith [dist_triangle z x c]
  have hss : closedBall x s ⊆ closedBall c (r/2) :=
    fun z hz => mem_closedBall.mpr (by linarith [hds z hz])
  refine ⟨f x, (ball_subset_ball ?_).trans (local_bloch hr hf hs (hss.trans hsub) rfl ?_)⟩
  · dsimp [s] <;> linarith
  · intro z hz
    refine le_of_mul_le_mul_right ?_ hs
    calc
      ‖deriv f z‖ * s ≤ ‖deriv f z‖ * (r/2 - dist z c) := by gcongr; exact hds z hz
      _ ≤ ‖deriv f x‖ * (r/2 - dist x c) := hmax (hss hz)
      _ = _ := by dsimp [s] <;> ring

/-! ## Schottky estimate -/

/-! ## Normal family lemmas -/

end OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Cauchy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- Positively oriented circle. -/
structure Loop where
  c : ℂ
  r : ℝ
  pos : 0 < r

namespace Loop

variable (L : Loop)

@[expose] def rim : Set ℂ := sphere L.c L.r

/-- Index (value on the rim not used). -/
@[expose] def ind (z : ℂ) : ℂ := if dist z L.c < L.r then 1 else 0

/-- Normalized Cauchy contour integral. -/
@[expose] def cauchy (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => ((b - L.c) / (b - z)) • f b) L.c L.r

end Loop

/-! ## Cauchy formula -/

variable {ι : Type*} [Fintype ι]

/-! ## Approximation -/

variable {κ : Type*} {g : κ → ℂ} {p : κ → Seminorm ℂ E} {d : κ → ℝ} {n : ℕ}

/-- Extendability test at contour points, paying the Cauchy kernel cost. -/
@[expose] def TestContour (n : ℕ) (g : κ → ℂ) (p : κ → Seminorm ℂ E)
    (d : κ → ℝ) (f : ℂ → E) (L : Loop) : Prop :=
  ∀ b ∈ L.rim, ∃ Q, Poly n Q ∧ Q b = f b ∧
    ∀ y, L.r / dist b (g y) * p y (Q (g y)) ≤ d y

variable [FiniteDimensional ℂ E] {f : ℂ → E}

/-- Cycle of signed (or phased) circles in an open set. -/
structure Cycle (V : Set ℂ) (L : ι → Loop) (a : ι → ℂ) : Prop where
  op : IsOpen V
  sub : ∀ i, (L i).rim ⊆ V
  norm : ∀ i, ‖a i‖ = 1
  vanishing : ∀ z ∉ V, ∑ i, a i * (L i).ind z = 0

/-- A point enclosed once. -/
structure Inside (L : ι → Loop) (a : ι → ℂ) (z : ℂ) : Prop where
  off : ∀ i, z ∉ (L i).rim
  ind : ∑ i, a i * (L i).ind z = 1

end OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_ModerateSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moderate growth version of localization (specification)

With a *global* growth condition one can get exact norm inequalities
and doesn't need the `Extends` test. In fact this result can be used
to supply the latter test for other bundles sharing the same geometry.

* `ModerateClaim`: main ingredient.
* `ModerateClaim.with_multiplier`: allow a weight in the growth
  bound (e.g., a polynomial clearing poles).
-/

noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

/-- Extra exponent allowed in the moderate bound. -/
def extra (A : Finset ℂ) : ℕ := 1000 * (A.card + 2)

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Uniformization
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

@[expose] def D : Set ℂ := ball 0 1

theorem open_D : IsOpen D := isOpen_ball

theorem zero_D : (0 : ℂ) ∈ D := mem_ball_self one_pos

theorem mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff

/-- Inverse branch on B of the map f from V. -/
structure Branch (f : ℂ → ℂ) (V B : Set ℂ) (s : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ s B
  maps : MapsTo s B V
  rightInv : ∀ ⦃y : ℂ⦄, y ∈ B → f (s y) = y

/-- Projection to U based at x, from (possibly a subset V of)
the unit disc, with disc lifting property. -/
structure Cover (U : Set ℂ) (x : ℂ) (V : Set ℂ) (f : ℂ → ℂ) : Prop where
  open_target : IsOpen U
  open_source : IsOpen V
  sub : V ⊆ D
  zero : 0 ∈ V
  base : f 0 = x
  diff : DifferentiableOn ℂ f V
  maps : MapsTo f V U
  branch {c : ℂ} {r : ℝ} : ball c r ⊆ U →
    ∀ ⦃z : ℂ⦄, z ∈ V → f z ∈ ball c r →
    ∃ s : ℂ → ℂ, Branch f V (ball c r) s ∧ s (f z) = z

variable {U V : Set ℂ} {x z a : ℂ} {f : ℂ → ℂ}

/-! ## Disc automorphisms -/

def T (a z : ℂ) : ℂ := (a - z) / (1 - conj a * z)

theorem T_self (a : ℂ) : T a a = 0 := by simp [T]

theorem gap_pos (hz : z ∈ D) : 0 < 1 - ‖z‖^2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_D.mp hz) (by decide))

theorem T_den_lt (ha : a ∈ D) (hz : z ∈ D) : ‖a - z‖ < ‖1 - conj a * z‖ := by
  have h : ‖1 - conj a * z‖^2 - ‖a - z‖^2 = (1 - ‖a‖^2) * (1 - ‖z‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_sub, map_one, map_mul,
      Complex.normSq_conj, starRingEnd_self_apply, one_mul]
    ring
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.mp (h.symm ▸ mul_pos
    (gap_pos ha) (gap_pos hz)))

theorem T_den (ha : a ∈ D) (hz : z ∈ D) : 1 - conj a * z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (T_den_lt ha hz))

theorem T_maps (ha : a ∈ D) : MapsTo (T a) D D := by
  intro z hz
  rw [mem_D, T, norm_div, div_lt_one (norm_pos_iff.mpr (T_den ha hz))]
  exact T_den_lt ha hz

theorem T_deriv (ha : a ∈ D) (hz : z ∈ D) :
    HasDerivAt (T a) ((-(1 - ‖a‖ ^ 2) : ℝ) / (1 - conj a * z)^2) z := by
  convert! ((hasDerivAt_id' z).const_sub a).div
    (((hasDerivAt_id' z).const_mul (conj a)).const_sub 1) (T_den ha hz) using 1
  all_goals try with_reducible_and_instances rfl
  rw [Complex.sq_norm, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, ← Complex.mul_conj]
  ring

theorem T_diff (ha : a ∈ D) : DifferentiableOn ℂ (T a) D :=
  fun _ hz => (T_deriv ha hz).differentiableAt.differentiableWithinAt

theorem T_deriv_self (ha : a ∈ D) :
    ‖deriv (T a) a‖ = (1 - ‖a‖^2)⁻¹ := by
  have e : 1 - conj a * a = (↑(1 - ‖a‖^2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_sub, Complex.ofReal_one]
  rw [(T_deriv ha ha).deriv, norm_div, norm_pow, e, Complex.norm_real,
    norm_neg, Complex.norm_real, Real.norm_of_nonneg (gap_pos ha).le]
  field_simp [(gap_pos ha).ne']

/-! ## Branch derivative estimates -/

theorem schwarz_pick {s : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (sd : DifferentiableOn ℂ s (ball z r)) (sm : MapsTo s (ball z r) D) :
    ‖deriv s z‖ * r ≤ 1 - ‖s z‖^2 := by
  have hz := mem_ball_self (x := z) hr
  have ha := sm hz
  have cd := (T_diff ha).comp sd sm
  have cm : MapsTo (T (s z) ∘ s) (ball z r) (closedBall ((T (s z) ∘ s) z) 1) := by
    rw [Function.comp_apply, T_self]
    exact ((T_maps ha).comp sm).mono_right ball_subset_closedBall
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball cd cm hr
  rw [deriv_comp z (T_deriv ha ha).differentiableAt (sd.differentiableAt (ball_mem_nhds _ hr)),
    norm_mul, T_deriv_self ha, le_div_iff₀ hr, mul_assoc, inv_mul_le_iff₀ (gap_pos ha), mul_one] at h
  exact h

theorem Cover.diffAt (h : Cover U x V f) (hz : z ∈ V) :
    DifferentiableAt ℂ f z :=
  h.diff.differentiableAt (h.open_source.mem_nhds hz)

theorem Cover.deriv_branch (h : Cover U x V f) {B : Set ℂ} (hB : IsOpen B)
    {s : ℂ → ℂ} (hs : Branch f V B s) {y : ℂ} (hy : y ∈ B) :
    deriv f (s y) * deriv s y = 1 := by
  have e : f ∘ s =ᶠ[𝓝 y] id := eventually_of_mem (hB.mem_nhds hy) fun _ h' => hs.rightInv h'
  rw [← deriv_comp y (h.diffAt (hs.maps hy)) (hs.diff.differentiableAt (hB.mem_nhds hy)),
    e.deriv_eq, deriv_id]

theorem Cover.lower_deriv_gap (h : Cover U x V f) (hz : z ∈ V) {r : ℝ}
    (hr : 0 < r) (sub : ball (f z) r ⊆ U) :
    r ≤ ‖deriv f z‖ * (1 - ‖z‖^2) := by
  have hy := mem_ball_self (x := f z) hr
  obtain ⟨s, hs, e⟩ := h.branch sub hz hy
  have d := h.deriv_branch isOpen_ball hs hy
  have b := schwarz_pick hr hs.diff (hs.maps.mono_right h.sub)
  rw [e] at b d
  calc
    r = ‖deriv f z‖ * (‖deriv s (f z)‖ * r) := by
        rw [← mul_assoc, ← norm_mul, d, norm_one, one_mul]
    _ ≤ _ := by gcongr

theorem Cover.lower_deriv (h : Cover U x V f) (hz : z ∈ V) {r : ℝ}
    (hr : 0 < r) (sub : ball (f z) r ⊆ U) :
    r ≤ ‖deriv f z‖ :=
  (h.lower_deriv_gap hz hr sub).trans (mul_le_of_le_one_right (norm_nonneg _)
    (sub_le_self _ (sq_nonneg _)))

theorem Cover.deriv_ne_zero (h : Cover U x V f) (hz : z ∈ V) : deriv f z ≠ 0 := by
  obtain ⟨_, hr, sub⟩ := Metric.isOpen_iff.mp h.open_target (f z) (h.maps hz)
  exact norm_pos_iff.mp (hr.trans_le (h.lower_deriv hz hr sub))

/-! ## Squaring operation -/

variable {b : ℂ}

/-! ## Approximate projections for bounded targets -/

/-! ## Taking limits -/

variable {p : Ultrafilter ℕ} {W S : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ}

/-! ## Fibre API and packing estimate -/

variable {c y : ℂ} {r : ℝ} {s t : ℂ → ℂ}

/-- Uniqueness for analytic lifts on discs. -/
theorem Cover.lift_unique (h : Cover U x V f)
    (sd : DifferentiableOn ℂ s (ball c r)) (td : DifferentiableOn ℂ t (ball c r))
    (e : EqOn (f ∘ s) (f ∘ t) (ball c r))
    (hy : y ∈ ball c r) (sy : s y ∈ V) (eq : s y = t y) :
    EqOn s t (ball c r) := by
  refine (sd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (td.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hy ?_
  have li := (h.diff.analyticOnNhd h.open_source _ sy).hasStrictDerivAt.eventually_left_inverse
    (h.deriv_ne_zero sy)
  have nh := isOpen_ball.mem_nhds hy
  have ts : Tendsto t (𝓝 y) (𝓝 (s y)) := eq.symm ▸ td.continuousOn.continuousAt nh
  filter_upwards [nh, (sd.continuousOn.continuousAt nh).eventually li, ts.eventually li]
    with w hw hws hwt
  exact hws.symm.trans ((congrArg _ (e hw)).trans hwt)

theorem Cover.branch_unique (h : Cover U x V f)
    (hs : Branch f V (ball c r) s) (ht : Branch f V (ball c r) t)
    (hy : y ∈ ball c r) (eq : s y = t y) :
    EqOn s t (ball c r) :=
  h.lift_unique hs.diff ht.diff
    (fun _ hw => (hs.rightInv hw).trans (ht.rightInv hw).symm) hy (hs.maps hy) eq

@[ext] structure Fiber (f : ℂ → ℂ) (y : ℂ) where
  z : ℂ
  mem : z ∈ D
  «over» : f z = y

theorem Cover.branch_at (h : Cover U x D f)
    (sub : ball c r ⊆ U) (hy : y ∈ ball c r) (i : Fiber f y) :
    ∃ s, Branch f D (ball c r) s ∧ s y = i.z := by
  simpa only [i.over] using h.branch sub i.mem (by rwa [i.over])

theorem Cover.branches (h : Cover U x D f)
    (hr : 0 < r) (sub : ball c r ⊆ U) :
    ∃ s : Fiber f c → ℂ → ℂ,
      (∀ i, Branch f D (ball c r) (s i)) ∧ (∀ i, s i c = i.z) ∧
      ∀ y ∈ ball c r, ∃ e : Fiber f c ≃ Fiber f y, ∀ i, (e i).z = s i y := by
  have hc := mem_ball_self (x := c) hr
  choose s hs base using h.branch_at sub hc
  refine ⟨s, hs, base, fun w hw => ?_⟩
  let g (i : Fiber f c) : Fiber f w := ⟨s i w, (hs i).maps hw, (hs i).rightInv hw⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j eqij
      apply Fiber.ext
      rw [← base, ← base]
      exact h.branch_unique (hs i) (hs j) hw (congrArg Fiber.z eqij) hc
    · intro j
      obtain ⟨t, ht, tj⟩ := h.branch_at sub hw j
      let i : Fiber f c := ⟨t c, ht.maps hc, ht.rightInv hc⟩
      exact ⟨i, Fiber.ext ((h.branch_unique (hs i) ht hc (base i) hw).trans tj)⟩
  exact ⟨.ofBijective g bij, fun _ => rfl⟩

open MeasureTheory

theorem pack {ι : Type*} (p : ι → ℂ) (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (sub : ∀ i, ball (p i) (ρ i) ⊆ D)
    (disj : ∀ i j, i ≠ j → Disjoint (ball (p i) (ρ i)) (ball (p j) (ρ j)))
    (S : Finset ι) :
    ∑ i ∈ S, ρ i ^ 2 ≤ 1 := by
  have hp : 0 < volume.real D :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  rw [← mul_le_mul_iff_left₀ hp, one_mul, Finset.sum_mul]
  calc
    _ = ∑ i ∈ S, volume.real (ball (p i) (ρ i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [measureReal_def]
        rw [Measure.addHaar_ball _ _ (hρ i), Complex.finrank_real_complex,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
        rfl
    _ = volume.real (⋃ i ∈ S, ball (p i) (ρ i)) :=
        (measureReal_biUnion_finset (fun i _ j _ => disj i j)
          (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)).symm
    _ ≤ _ := measureReal_mono (iUnion₂_subset fun i _ => sub i) measure_ball_lt_top.ne

/-- Square sum bound on scaled inverse derivatives at a fibre. -/
theorem Cover.packing (h : Cover U x D f)
    (hr : 0 < r) (sub : ball c r ⊆ U) (S : Finset (Fiber f c)) :
    ∑ i ∈ S, (r / ‖deriv f i.z‖ / 40)^2 ≤ 1 := by
  obtain ⟨g, hg, base, -⟩ := h.branches hr sub
  have hc := mem_ball_self (x := c) hr
  have aux (i : Fiber f c) : ∃ a, ball a (r / ‖deriv f i.z‖ / 40) ⊆ g i '' ball c r := by
    have de := h.deriv_branch isOpen_ball (hg i) hc
    rw [base] at de
    rw [div_eq_inv_mul r, ← norm_inv, inv_eq_of_mul_eq_one_right de]
    exact bloch hr (hg i).diff
  choose p hp using aux
  refine pack p _ (fun i => by positivity)
    (fun i => (hp i).trans (hg i).maps.image_subset) ?_ S
  intro i j hij
  refine disjoint_left.mpr fun w hwi hwj => hij ?_
  obtain ⟨u, hu, rfl⟩ := hp i hwi
  obtain ⟨v, hv, eq⟩ := hp j hwj
  have : v = u := ((hg j).rightInv hv).symm.trans ((congrArg f eq).trans ((hg i).rightInv hu))
  subst v
  apply Fiber.ext
  rw [← base, ← base]
  exact h.branch_unique (hg i) (hg j) hu eq.symm hc

end OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Weight
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holomorphic weights for localization

* The base is an open Ω in the punctured plane, containing the core
  with a little margin. We also omit two auxiliary points.
* Construct a holomorphic weight on the projecting disc, delta on the
  fibre of x. Key factors are the inverse derivative and the slope
  based at the origin.
* The weight is summable over fibres, even with an exponential cost
  in disc distance. We give estimates showing polynomial growth and
  decay near punctures (assuming enough room in Ω).

This construction is for all three modes (trimmed quantitative
localization, moderate variant, and sheet separation).
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare

open Disc

variable {A : Finset ℂ} {R : ℝ}

/-! ## Auxiliary punctures -/

/-- Punctures including the two auxiliaries. -/
@[expose] def holes (A : Finset ℂ) (R : ℝ) : Finset ℂ :=
  insert (-(2 * R : ℂ)) (insert (2 * R : ℂ) A)

lemma holes_sub (A : Finset ℂ) (R : ℝ) : A ⊆ holes A R := by
  intro a ha; simp [holes, ha]

/-! ## Setup -/

variable {Ω : Set ℂ}

variable {h : ℕ}

/-! ## Scale factors -/

/-- Disc depth (comparable to hyperbolic distance from zero). -/
@[expose] def depth (z : ℂ) : ℝ := -Real.log (1 - ‖z‖)

lemma exp_depth {z : ℂ} (hz : z ∈ D) :
    Real.exp (-depth z) = 1 - ‖z‖ := by
  rw [depth, neg_neg, Real.exp_log (sub_pos.mpr (mem_D.mp hz))]

@[simp] lemma depth_zero : depth 0 = 0 := by simp [depth]

/-- Ratio for puncture factors. -/
@[expose] def ratio (A : Finset ℂ) (R : ℝ) (x y : ℂ) : ℂ :=
  ∏ a ∈ holes A R, ((y - a) / (x - a))

/-- Allowed decay factor at y. -/
@[expose] def Decay (A : Finset ℂ) (R : ℝ) (y : ℂ) (δ : ℝ) : Prop :=
  δ = 1 ∨ ∃ a ∈ holes A R, δ = dist y a

/-! ## Weights -/

end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Trace
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Analyticity of the trace

For suitable continuations, evaluate them along the paths provided by
the projecting disc and sum with the localization weights. We give
growth and holomorphy statements for this pushforward. This already
gives two of the main claims: moderate localization and sheet separation.
-/

noncomputable section

open Set Filter Metric Path.Homotopic.Quotient
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model

open Disc

variable {A : Finset ℂ}
  {R : ℝ}
  {Ω : Set ℂ}
  {h : ℕ}

/-! ## Paths -/

lemma convex_D : Convex ℝ D := convex_ball ..

/-! ## Fibre sum and bounds -/

/-! ## Analytic trace -/

/-! ## Untrimmed region -/

end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Trim
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- Our numerical setup. B and T are intermediate scales. -/
structure Plan (A : Finset ℂ) (R X : ℝ) (h : ℕ) (B T : ℝ) : Prop where
  geo : Geometry A R
  X1 : 1 ≤ X
  four : 4 ≤ h
  Bdef : B = R ^ 6
  Tdef : T = B ^ 3 * X

variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}

/-! ## Domain -/

/-- Trimmed region. -/
@[expose] def domain (A : Finset ℂ) (R T : ℝ) : Set ℂ :=
  {z | ‖z‖ < 2 * exp T ∧ ∀ a ∈ holes A R, exp (-T) / 2 < dist z a}

/-! ## Contours -/

end OAI.NumberTheory.Transcendence.Curves.Kernel.Trim
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_FieldDerivation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivations of field extensions in characteristic zero

Shared utility (exponential papers: the right-equivariant tangent
argument). The main result `derivation_of_independent` solves arbitrarily
prescribed increments on an algebraically independent family. Conversely,
elements algebraic over that family have their increments uniquely
determined.

This file includes, with modifications (module/import changes, universe
generality, namespace, additional results), sections lines 452–489 and
547–643 of

OAI/LinearAlgebra/MatrixExponent/Rectangle/Verification/Geometry/Jacobian.lean
(openai/math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68);
Apache 2.0, see LICENSE.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.FieldDerivation

section
/-!
# Derivations as maps to dual numbers

The first coordinate records the field embedding and the second records the derivation.
-/

variable {F K E : Type*} [Field F] [Field K] [Field E]

def prolong [Algebra F K] [Algebra K E] (D : Derivation F K K) :
    K →+* TrivSqZeroExt E E where
  toFun x := (algebraMap K E x, algebraMap K E (D x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    simp only [map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x * y)) =
        algebraMap K E x * algebraMap K E (D y) + algebraMap K E (D x) * algebraMap K E y
      simp [Derivation.leibniz, smul_eq_mul, mul_comm]

def extract [Algebra F E] (f : E →+* TrivSqZeroExt E E) (fst : ∀ x, (f x).fst = x)
    (zero : ∀ a : F, (f (algebraMap F E a)).snd = 0) : Derivation F E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst, zero]
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul, fst, smul_eq_mul, mul_comm]

end

/-!
# Lifting values on independent elements to dual numbers

A field of characteristic zero is formally smooth over any subfield.
It is also formally smooth over the polynomial subalgebra generated
by independent elements, since passing to its fraction field is a
localization. Consequently we can specify first-order increments
on the generators and on the coefficient field simultaneously.
-/

/-! # Independent coordinates and derivations of field extensions -/

end OAI.NumberTheory.Transcendence.FieldDerivation
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Shrink
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite projection

We prove the shrinking specifications for smooth affine curves in characteristic zero:

1. Start with any finite projection (Noether normalization) and replace it by a high
power plus a low-order correction so as to kill the given closed points. Call this t.
2. Use CRT to find a function g vanishing simply at all zeros of t.
3. The function t^N + c g is again finite if N sufficiently large.
4. Choose c so all zeros are simple, by generic smoothness. The argument uses a
product of residue fields to capture putative bad zeros at every c simultaneously.
Differentiating the pencil in that product yields dc = 0 away from base locus, so
the tuple c would be algebraic, impossible.
5. Use Jacobi–Zariski for étaleness, then shrink target.
-/

open KaehlerDifferential TensorProduct Polynomial

namespace OAI.NumberTheory.Transcendence.Curves
namespace ProjectionProof

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable (k) in
def Good (x : A) (m : Ideal A) : Prop :=
  ∃ d : Derivation k A A, d x ∉ m

attribute [local instance] Ideal.Quotient.field

attribute [local instance] Algebra.TensorProduct.rightAlgebra

end ProjectionProof

end OAI.NumberTheory.Transcendence.Curves
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Patching
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- Differential pullback in a tower. -/
abbrev omegaPull : Ω[A⁄k] →ₗ[A] Ω[B⁄k] := KaehlerDifferential.map k k A B

end Pull

open TensorProduct

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Paths
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

namespace Site

namespace FPath

-- For the internal topology arguments we use the discrete topology on
-- equivalences of finite ordinals.
local instance instTopologicalSpaceEquivFin (a b : ℕ) : TopologicalSpace (Fin a ≃ Fin b) := ⊥
local instance instDiscreteTopologyEquivFin (a b : ℕ) : DiscreteTopology (Fin a ≃ Fin b) := ⟨rfl⟩

end FPath
end Site
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_TopSite_Reg
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- Turn an eventually into an open neighborhood. -/
theorem TopSite.exists_open_forall {p : X → Prop} {x : X} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, p y := by
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp hp
  exact ⟨⟨V, ho⟩, hx, fun _ hy => hV hy⟩

theorem TopSite.eventually_mem {x : X} {U : Opens X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ U := U.isOpen.mem_nhds hx

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_TopSite_Local
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

namespace TopSite

abbrev val (W : Set X) : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩

end TopSite

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TopRealize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- Frames on an open cover; each overlap transition maps each sheet
    to a locally constant choice of sheet. -/
structure FrameAtlas (F : X → Type u) (I : Type*) where
  patch : I → Set X
  isOpen : ∀ i, IsOpen (patch i)
  covers : ∀ x, ∃ i, x ∈ patch i
  label : I → Type u
  val : ∀ i x, x ∈ patch i → (label i ≃ F x)
  compat : ∀ i j v w x hi hj, val i x hi v = val j x hj w →
    ∀ᶠ y in 𝓝 x, ∀ hi hj, val i y hi v = val j y hj w

namespace FrameAtlas

variable {I : Type*} (A : FrameAtlas F I)

def patchOpen (i : I) : Opens X := ⟨A.patch i, A.isOpen i⟩

end FrameAtlas

/-! ## Profinite paths -/

end Curves

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Graph
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- Split an open into contractible pieces. -/
structure Parts (U : Set X) (A : Type) where
  part : A → Set X
  open_part : ∀ i, IsOpen (part i)
  contractible : ∀ i, ContractibleSpace (part i)
  unique : ∀ {x i j}, x ∈ part i → x ∈ part j → i = j
  union : ⋃ i, part i = U

namespace Parts

variable {U : Set X} (P : Parts U A)

theorem path (i) : IsPathConnected (P.part i) :=
  have := P.contractible i
  isPathConnected_iff_pathConnectedSpace.mpr inferInstance

lemma sub (i) : P.part i ⊆ U :=
  fun _ h => P.union.le (mem_iUnion.mpr ⟨_, h⟩)

lemma exists_mem {x} (hx : x ∈ U) : ∃ i, x ∈ P.part i :=
  mem_iUnion.mp (P.union.ge hx)

def idx {x} (hx : x ∈ U) : A := (P.exists_mem hx).choose

lemma idx_mem {x} (hx : x ∈ U) : x ∈ P.part (P.idx hx) :=
  (P.exists_mem hx).choose_spec

open Classical in
def piece {G : Type} (f : A → X → G) (g : X → G) : X → G :=
  fun x => if h : x ∈ U then f (P.idx h) x else g x

end Parts

section Tree

/-! A tree criterion with just what we'll need. -/

variable {V E : Type} (l r : E → V)

def Joins (T : Set E) (s : Set V) : Prop :=
  ∀ P : V → Prop, (∀ e ∈ T, P (l e) ↔ P (r e)) → ∀ a ∈ s, ∀ b ∈ s, P a → P b

/-- Edge set on which one can synchronize along arbitrary transition rules. -/
def Sync (T : Set E) : Prop :=
  ∀ {G : Type} [Nonempty G] (f : E → Equiv.Perm G),
    ∃ g : V → G, ∀ e ∈ T, f e (g (l e)) = g (r e)

structure Tree (T : Set E) : Prop where
  joins : Joins l r T univ
  sync : Sync l r T

end Tree

variable {G : Type} [Group G]

structure Split (U V : Set X) (A B E : Type) where
  cover : ∀ x, x ∈ U ∨ x ∈ V
  left : Parts U A
  right : Parts V B
  band : Parts (U ∩ V) E

namespace Split

variable {U V : Set X} {E : Type} (D : Split U V A B E)

def patch : A ⊕ B → Set X := Sum.elim D.left.part D.right.part

lemma covers_patch (x : X) : ∃ i, x ∈ D.patch i := by
  cases D.cover x with
  | inl m => exact ⟨.inl _, D.left.idx_mem m⟩
  | inr m => exact ⟨.inr _, D.right.idx_mem m⟩

def point (e) : D.band.part e := Classical.choice (D.band.path e).nonempty.to_subtype

def l (e : E) : A ⊕ B := .inl (D.left.idx (D.band.sub _ (D.point e).property).1)

def r (e : E) : A ⊕ B := .inr (D.right.idx (D.band.sub _ (D.point e).property).2)

def vertex (x : X) : A ⊕ B := (D.covers_patch x).choose

variable {T : Set E}

def rightFrame (s : E → G) : X → G :=
  D.band.piece (fun e _ => (s e)⁻¹) (fun _ => 1)

variable {D}
  {s : E → G}
  {f : A ⊕ B → X → G}

variable {α : Type}

open Classical in
def canonical (lab : ↥(Tᶜ) ≃ α) (e : E) : FreeGroup α :=
  if he : e ∈ Tᶜ then FreeGroup.of (lab ⟨e, he⟩) else 1

end Split
end Bipartite
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Pieces
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport of bipartite patches

Topological lemmas for splitting patches after pullback, unramified
or with one critical value.
-/

section
noncomputable section
open Set Topology Filter Function
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.Curves.Bipartite

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X}

namespace Parts

def single (ou : IsOpen U) (h : ContractibleSpace U) : Parts U Unit where
  part _ := U
  open_part _ := ou
  contractible _ := h
  unique _ _ := Subsingleton.elim ..
  union := Set.iUnion_const _

def reindex (P : Parts U A) (e : A ≃ B) : Parts U B where
  part j := P.part (e.symm j)
  open_part _ := P.open_part _
  contractible _ := P.contractible _
  unique h h' := e.symm.injective (P.unique h h')
  union := (e.symm.surjective.iUnion_comp P.part).trans P.union

def sigma {s : A → Set X} {β : A → Type} (P : ∀ i, Parts (s i) (β i))
    (u : ∀ {x i j}, x ∈ s i → x ∈ s j → i = j)
    (e : (⋃ i, s i) = U) : Parts U (Σ i, β i) where
  part a := (P a.1).part a.2
  open_part a := (P a.1).open_part a.2
  contractible a := (P a.1).contractible a.2
  unique := by
    rintro x ⟨i, a⟩ ⟨j, b⟩ hx hx'
    obtain rfl : i = j := u ((P i).sub _ hx) ((P j).sub _ hx')
    cases (P i).unique hx hx'
    rfl
  union := by rw [iUnion_sigma]; simp_rw [Parts.union]; exact e

def image (P : Parts U A) {f : X → Y} (h : IsOpenEmbedding f)
    {V : Set Y} (e : f '' U = V) : Parts V A where
  part i := f '' P.part i
  open_part i := h.isOpenMap _ (P.open_part i)
  contractible i :=
    have := P.contractible i
    (h.toIsEmbedding.homeomorphImage _).symm.contractibleSpace
  unique := by
    rintro x i j ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    cases h.injective e
    exact P.unique hz hw
  union := by rw [← image_iUnion, P.union, e]
def prod [ContractibleSpace X] [DiscreteTopology Y] : Parts (univ : Set (X × Y)) Y where
  part y := Prod.snd ⁻¹' {y}
  open_part _ := (isOpen_discrete _).preimage continuous_snd
  contractible y := Homeomorph.contractibleSpace (Y := X) {
    toFun p := p.val.1
    invFun x := ⟨(x, y), rfl⟩
    left_inv p := Subtype.ext (Prod.ext rfl p.property.symm)
    right_inv _ := rfl
    continuous_toFun := continuous_subtype_val.fst
    continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _
  }
  unique h h' := Eq.trans (Eq.symm h) h'
  union := eq_univ_of_forall fun p => mem_iUnion.mpr ⟨p.2, rfl⟩

end Parts

/-- Contracting into a small piece. -/
lemma contractible_via (f : C(X, Y)) (g : C(Y, X)) [ContractibleSpace Y]
    (h : (ContinuousMap.id X).Homotopic (g.comp f)) : ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨x, e⟩ := ((id_nullhomotopic Y).comp_left f).comp_right g
  exact ⟨x, h.trans e⟩

end OAI.NumberTheory.Transcendence.Curves.Bipartite
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Cuts
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A slit partition of the punctured complex plane

Applied to finite étale covers of punctured lines and to finite projections of
smooth curves. The ramified variant uses whole vertical strips as the second
open of the bipartite splitting. Explicit positive generators in the base case.
-/

section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves.Bipartite

variable {α : Type}

/-- Multiplication by nonzero `c` yields coordinates in which the punctures are
`2d`-separated horizontally. -/
structure Cuts (p : α → ℂ) where
  c : ℂ
  c_ne : c ≠ 0
  d : ℝ
  pos : 0 < d
  sep : ∀ i j, i ≠ j → 2 * d ≤ dist (c*p i).re (c*p j).re

namespace Cuts

variable {p : α → ℂ}

variable (C : Cuts p)

def X : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)
def Y : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)

def xy (x y : ℝ) : ℂ := (x + y * Complex.I) / C.c

@[simp] lemma X_xy (x y) : C.X (C.xy x y) = x := by
  change (C.c * (_ / C.c)).re = _
  simp [mul_div_cancel₀ _ C.c_ne]
@[simp] lemma Y_xy (x y) : C.Y (C.xy x y) = y := by
  change (C.c * (_ / C.c)).im = _
  simp [mul_div_cancel₀ _ C.c_ne]

@[fun_prop] lemma continuous_xy {Z : Type} [TopologicalSpace Z] {x y : Z → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun z => C.xy (x z) (y z)) := by
  unfold xy
  fun_prop

lemma ext {z w} (hx : C.X z = C.X w) (hy : C.Y z = C.Y w) : z = w :=
  mul_left_cancel₀ C.c_ne (Complex.ext hx hy)

def slit : Set ℂ := {z | ∀ i, C.X z = C.X (p i) → C.Y z < C.Y (p i)}

lemma slit_sub : C.slit ⊆ (range p)ᶜ := by
  rintro _ hz ⟨i, rfl⟩
  exact lt_irrefl _ (hz i rfl)

lemma open_slit [Finite α] : IsOpen C.slit := by
  simp only [slit, imp_iff_not_or, ofPred_forall, ofPred_or]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_ne.preimage C.X.continuous).union (isOpen_gt' _ |>.preimage C.Y.continuous)

open unitInterval in
lemma slit_vert [Finite α] {S : Set ℝ} [ContractibleSpace S] :
    ContractibleSpace ↥(C.slit ∩ (C.X ⁻¹' S)) := by
  obtain ⟨m, hm⟩ := (finite_range fun i => C.Y (p i)).bddBelow
  obtain ⟨y, hy⟩ := exists_lt m
  have hy' (i) : y < C.Y (p i) := hy.trans_le (hm ⟨i, rfl⟩)
  let D := C.slit ∩ C.X ⁻¹' S
  let f : C(D, S) := ⟨fun z => ⟨_, z.property.2⟩, by fun_prop⟩
  let g : C(S, D) := ⟨fun x => ⟨C.xy x y, fun i _ => by simpa using hy' i,
    show C.X _ ∈ S by rw [X_xy]; exact x.property⟩, by fun_prop⟩
  let h : I × D → ℂ := fun q =>
    C.xy (C.X q.2) ((1-q.1.val) • C.Y q.2 + q.1.val • y)
  have hm' (q) : h q ∈ D := by
    constructor
    · intro i e
      simp only [h, X_xy] at e
      simp only [h, Y_xy]
      rw [← mem_Iio]
      exact convex_Iio _ (mem_Iio.mpr (q.2.property.1 i e)) (mem_Iio.mpr (hy' i)) (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring)
    · simpa [h] using q.2.property.2
  refine contractible_via f g ⟨⟨⟨_, Continuous.subtype_mk (by unfold h; fun_prop) hm'⟩, ?_, ?_⟩⟩
  · intro z
    apply Subtype.ext
    apply C.ext <;> simp [h]
  · intro z
    apply Subtype.ext
    simp [h, g, f]

def slitParts [Finite α] : Parts C.slit Unit :=
  Parts.single C.open_slit (by
    have := (convex_univ (𝕜:=ℝ)).contractibleSpace (univ_nonempty (α:=ℝ))
    have h := C.slit_vert (S:=univ)
    rwa [preimage_univ, inter_univ] at h)

def strip (i : α) := C.X ⁻¹' Metric.ball (C.X (p i)) C.d

lemma convex_strip (i) : Convex ℝ (C.strip i) :=
  (convex_ball ..).linear_preimage C.X.toLinearMap

lemma open_strip (i) : IsOpen (C.strip i) := Metric.isOpen_ball.preimage C.X.continuous

lemma mem_strip {z i} (hx : C.X z = C.X (p i)) : z ∈ C.strip i := by
  rw [strip, mem_preimage, hx]
  exact Metric.mem_ball_self C.pos

lemma strip_unique {z i j} (hi : z ∈ C.strip i) (hj : z ∈ C.strip j) : i = j := by
  by_contra ne
  have he : 2*C.d ≤ dist (C.X (p i)) (C.X (p j)) := C.sep i j ne
  rw [strip, mem_preimage, Metric.mem_ball] at hi hj
  rw [dist_comm] at hi
  linarith [dist_triangle (C.X (p i)) (C.X z) (C.X (p j))]

lemma strip_sub (i) : C.strip i \ {p i} ⊆ (range p)ᶜ := by
  rintro _ ⟨h, n⟩ ⟨j, rfl⟩
  cases C.strip_unique h (C.mem_strip rfl)
  exact n rfl

lemma strip_slit {z i} (hi : z ∈ C.strip i)
    (h : C.X z = C.X (p i) → C.Y z < C.Y (p i)) : z ∈ C.slit := by
  intro j hx
  cases C.strip_unique hi (C.mem_strip hx)
  exact h hx

def spike (i) := C.strip i ∩ C.Y ⁻¹' Ioi (C.Y (p i))

lemma convex_spike (i) : Convex ℝ (C.spike i) :=
  (C.convex_strip i).inter ((convex_Ioi _).linear_preimage C.Y.toLinearMap)
lemma open_spike (i) : IsOpen (C.spike i) :=
  (C.open_strip i).inter (isOpen_Ioi.preimage C.Y.continuous)

def spikes := ⋃ i, C.spike i

lemma spikes_sub : C.spikes ⊆ (range p)ᶜ := by
  refine iUnion_subset fun i z hz => C.strip_sub i ⟨hz.1, ?_⟩
  rintro (rfl : z = p i)
  exact lt_irrefl (C.Y (p i)) hz.2

lemma slit_or_spikes {z} (hz : z ∈ (range p)ᶜ) : z ∈ C.slit ∨ z ∈ C.spikes := by
  refine or_iff_not_imp_right.mpr fun h i hx => lt_of_le_of_ne
    (not_lt.mp fun lt => h (mem_iUnion.mpr ⟨i, C.mem_strip hx, lt⟩))
    fun e => hz ⟨i, (C.ext hx e).symm⟩

def lip (i : α) (right : Bool) :=
  C.spike i ∩ C.X ⁻¹' ((if right then Ioi else Iio) (C.X (p i)))

lemma lip_nonempty (i b) : (C.lip i b).Nonempty := by
  refine ⟨C.xy (C.X (p i) + if b then C.d/2 else -C.d/2) (C.Y (p i)+1), ?_⟩
  cases b <;> simp [lip, spike, strip, Metric.mem_ball, abs_of_pos C.pos] <;>
    repeat' first | constructor | linarith [C.pos]

lemma convex_lip (i b) : Convex ℝ (C.lip i b) := by
  refine (C.convex_spike i).inter (Convex.linear_preimage ?_ C.X.toLinearMap)
  split
  · exact convex_Ioi _
  · exact convex_Iio _

lemma open_lip (i b) : IsOpen (C.lip i b) := by
  refine (C.open_spike i).inter (IsOpen.preimage C.X.continuous ?_)
  split
  · exact isOpen_Ioi
  · exact isOpen_Iio

def spikeParts : Parts C.spikes α where
  part := C.spike
  open_part := C.open_spike
  contractible i := (C.convex_spike i).contractibleSpace
    ((C.lip_nonempty i true).mono inter_subset_left)
  unique hi hj := C.strip_unique hi.1 hj.1
  union := rfl

def lipParts : Parts (C.slit ∩ C.spikes) (α × Bool) where
  part e := C.lip e.1 e.2
  open_part e := C.open_lip e.1 e.2
  contractible e := (C.convex_lip e.1 e.2).contractibleSpace (C.lip_nonempty ..)
  unique := by
    rintro z ⟨i, b⟩ ⟨j, c⟩ hi hj
    obtain rfl : i=j := C.strip_unique hi.1.1 hj.1.1
    cases b <;> cases c
    · rfl
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hi.2 hj.2).elim
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hj.2 hi.2).elim
    · rfl
  union := by
    apply Subset.antisymm
    · refine iUnion_subset ?_
      rintro ⟨i, b⟩ z ⟨h, hb⟩
      refine ⟨C.strip_slit h.1 (fun hx => ?_), mem_iUnion.mpr ⟨i, h⟩⟩
      cases b <;> simp [hx] at hb
    · rintro z ⟨h, k⟩
      obtain ⟨i, m⟩ := mem_iUnion.mp k
      rcases lt_trichotomy (C.X z) (C.X (p i)) with l|e|g
      · exact mem_iUnion.mpr ⟨(i, false), m, l⟩
      · exact (lt_asymm (h i e) m.2).elim
      · exact mem_iUnion.mpr ⟨(i, true), m, g⟩

end Cuts

def Parts.subtype {X : Type} [TopologicalSpace X] {s U : Set X}
    (P : Parts U α) (h : U ⊆ s) : Parts ((Subtype.val : s → X) ⁻¹' U) α where
  part i := Subtype.val ⁻¹' P.part i
  open_part i := (P.open_part i).preimage continuous_subtype_val
  contractible i := by
    have := P.contractible i
    exact Homeomorph.contractibleSpace (Y:=P.part i) {
      toFun z := ⟨z.val.val, z.property⟩
      invFun z := ⟨⟨z.val, h (P.sub i z.property)⟩, z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop
    }
  unique hi hj := P.unique hi hj
  union := by rw [← preimage_iUnion, P.union]

namespace Cuts

variable {p : α → ℂ} (C : Cuts p)

def split [Finite α] :
    Split ((Subtype.val : ↥(range p)ᶜ → ℂ) ⁻¹' C.slit) (Subtype.val ⁻¹' C.spikes)
      Unit α (α × Bool) where
  left := C.slitParts.subtype C.slit_sub
  right := C.spikeParts.subtype C.spikes_sub
  band := C.lipParts.subtype (inter_subset_left.trans C.slit_sub)
  cover z := C.slit_or_spikes z.property

def treeSet : Set (α × Bool) := {e | e.2 = false}

def lab : ↥((treeSet (α:=α))ᶜ) ≃ α where
  toFun e := e.val.1
  invFun i := ⟨(i, true), show true ≠ false by decide⟩
  left_inv := by
    rintro ⟨⟨i, _|_⟩, h⟩
    · exact (h rfl).elim
    · rfl
  right_inv _ := rfl

open unitInterval

open Path.Homotopic.Quotient

end Cuts

end OAI.NumberTheory.Transcendence.Curves.Bipartite
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Lift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Infinitesimal lifting to power series

Common wrapper around Mathlib adic formal smoothness/unramifiedness.
Used e.g. to construct Taylor series on finite étale covers or lift Hasse derivatives.
The structure map to power series may be non-standard (not constant series).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Taylor
open PowerSeries

variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A]

theorem mk_iff {f g : S⟦X⟧} :
    Ideal.Quotient.mk (.span {X}) f = Ideal.Quotient.mk (.span {X}) g ↔
    constantCoeff f = constantCoeff g := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_dvd_iff,
    map_sub, sub_eq_zero]

section
variable [Algebra.FormallySmooth R A]
    (base : R →+* S⟦X⟧) (init : A →+* S)
    (h : ∀ r : R, constantCoeff (base r) = init (algebraMap R A r))

include h in
/-- Extend a map compatibly to series. -/
theorem exists_lift :
    ∃ f : A →+* S⟦X⟧,
    (∀ r, f (algebraMap R A r) = base r) ∧ ∀ a, constantCoeff (f a) = init a := by
  let := base.toAlgebra
  let I : Ideal S⟦X⟧ := .span {X}
  let q : A →ₐ[R] S⟦X⟧ ⧸ I :=
    { ((Ideal.Quotient.mk I).comp C).comp init with
        commutes' := by
          intro r
          apply mk_iff.mpr
          exact (constantCoeff_C _).trans (h r).symm }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q
  exact ⟨f.toRingHom, f.commutes,
    fun a => (mk_iff.mp (AlgHom.congr_fun hf a)).trans (constantCoeff_C _)⟩

end

variable (R) in
/-- Agreement on the base and on constants implies equality. -/
theorem ext [Algebra.FormallyUnramified R A] {f g : A →+* S⟦X⟧}
    (h : ∀ r : R, f (algebraMap R A r) = g (algebraMap R A r))
    (h0 : ∀ a, constantCoeff (f a) = constantCoeff (g a)) : f = g := by
  let := (g.comp (algebraMap R A)).toAlgebra
  let f' : A →ₐ[R] S⟦X⟧ := { f with commutes' := h }
  let g' : A →ₐ[R] S⟦X⟧ := { g with commutes' := fun _ => rfl }
  suffices f' = g' from congrArg AlgHom.toRingHom this
  let I : Ideal S⟦X⟧ := .span {X}
  apply Algebra.FormallyUnramified.ext_of_iInf I _ (fun a => mk_iff.mpr (h0 a))
  simpa using (inferInstance : IsHausdorff I S⟦X⟧).iInf_pow_smul

end OAI.NumberTheory.Transcendence.Curves.Taylor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_LocalJet
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Annihilator of a window of section jets

The annihilator of the window W_{m−1}, jets through m, under the
"residue pairing" (coefficient of degree m) can be described explicitly.
It consists of jets of sections of the dual normalization of twist 0,
identified by trace. These dual sections need not lie in the normalization,
but after multiplication by the boundary polynomial they do.

As a consequence, given f in W_{m+j−1}, its jet tail (j through j+m),
modulo that window, can be expressed from its first j jets using
the above dual sections.
-/

section

noncomputable section

/-!
## A local loss budget and growth of a dual jet window
-/

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost

open Cover PowerSeries

variable {k : Type} [Field k]

structure Carry (α : AbsoluteValue k ℝ) (N : ℕ) (r : ℝ) : Prop where
  one : 1 ≤ r
  size : IsNonarchimedean α ∨ (N : ℝ) ≤ r

variable {α : AbsoluteValue k ℝ} {N : ℕ} {r M : ℝ}

def ShortPS (α : AbsoluteValue k ℝ) (l : ℕ) (f : k⟦X⟧) (M : ℝ) : Prop :=
  ∀ i, i < l → α (coeff i f) ≤ M

end RCost
end OAI.NumberTheory.Transcendence.Curves

/-!
## Boundary Taylor bounds on puncture-free disks
-/

/-!
## Retractions and lifts
-/

namespace OAI.NumberTheory.Transcendence.Curves.RCost

open Cover
open scoped Classical

section Retraction

variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]

structure Retraction (α : AbsoluteValue k ℝ) (f : V →ₗ[k] (I → k)) where
  back : (I → k) →ₗ[k] V
  left : ∀ x, back (f x) = x
  bound : ∀ j i, α (f (back (Pi.single j 1)) i) ≤ 1
  diff : ∀ j i, α ((Pi.single j 1 : I → k) i - f (back (Pi.single j 1)) i) ≤ 1

namespace Retraction

variable {α : AbsoluteValue k ℝ} {f : V →ₗ[k] (I → k)} (p : Retraction α f)

def mat (i j : I) : k :=
  f (p.back (Pi.single j 1)) i

def diffMat (i j : I) : k :=
  (Pi.single j 1 : I → k) i - p.mat i j

end Retraction
end Retraction

end OAI.NumberTheory.Transcendence.Curves.RCost
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Echelon
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois-compatible triangular projection

Given coordinates of an arithmetic subspace, pivot projection gives an
operator of controlled height onto that subspace. We wish to preserve:
* Prescribed vanishing (coordinates zero before a cutoff).
* Invariance under semilinear symmetries (permuting coordinates).

We accept a whole family of coordinate orders to achieve both: average
the echelon projections arranged by those orders. This is useful when
a finite Galois set gives a compatible family, with polynomially many
orders.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Echelon

open Function Module Real
open scoped Classical

variable {K V J S T : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder S]

section

variable (key : J → S) (f : V →ₗ[K] J → K)

def poles : Set J :=
  {j | ∃ x : V, f x j ≠ 0 ∧ ∀ i, key i < key j → f x i = 0}

def select : V →ₗ[K] poles key f → K where
  toFun x j := f x j
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable {key f} [Fintype J]

theorem vanishes {x : V} {Z : Set J}
    (h : ∀ j ∈ Z, ∀ i, key i < key j → i ∈ Z)
    (hp : ∀ j ∈ poles key f, j ∈ Z → f x j = 0) :
    ∀ j ∈ Z, f x j = 0 := by
  by_contra! hn
  let bad := Finset.univ.filter fun j => j ∈ Z ∧ f x j ≠ 0
  obtain ⟨j,hj,hmin⟩ := bad.exists_min_image key (by simpa [bad,Finset.Nonempty])
  obtain ⟨_,hz,hne⟩ := Finset.mem_filter.mp hj
  refine hne (hp j ⟨x,hne,fun i hi => ?_⟩ hz)
  exact of_not_not fun he => hi.not_ge
    (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h j hz i hi,he⟩))

theorem bijective (hk : Injective key) (hf : Injective f) :
    Bijective (select key f) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hf
    rw [map_zero]
    exact funext fun j => vanishes (key := key) (Z := Set.univ) (by simp)
      (fun i hi _ => congrFun hx ⟨i,hi⟩) j trivial
  intro v
  suffices ∀ Z : Finset (poles key f), ∃ x, ∀ i ∈ Z, f x i = v i by
    obtain ⟨x,hx⟩ := this Finset.univ
    exact ⟨x, funext fun i => hx i (Finset.mem_univ _)⟩
  intro Z
  induction Z using Finset.induction_on_max_value (fun (j : poles key f) => key j.val) with
  | empty => exact ⟨0, by simp⟩
  | insert j Z hj le ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy,hy'⟩ := j.property
    refine ⟨x + ((v j - f x j) / f y j) • y, fun i hi => ?_⟩
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [div_mul_cancel₀ _ hy, add_sub_cancel]
    · have ne : key i ≠ key j := fun he => hj (Subtype.ext (hk he) ▸ hi)
      rw [hy' i (lt_of_le_of_ne (le i hi) ne), mul_zero, add_zero, hx i hi]

variable (hk : Injective key) (hf : Injective f)

def eqv : V ≃ₗ[K] poles key f → K :=
  LinearEquiv.ofBijective (select key f) (bijective hk hf)

def interpolate : (J → K) →ₗ[K] V :=
  (eqv hk hf).symm.toLinearMap ∘ₗ LinearMap.pi (fun i => LinearMap.proj i.val)

end

/-- A polynomial cost. -/
@[expose] def expense (N : ℝ) := N + (N + N * (N + (N + N*N)))

end OAI.NumberTheory.Transcendence.Arith.Echelon
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_RationalGrowth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Growth bounds over normed fields

Elementary inequalities for use in finite cover estimates. DFT bounding
coefficients by values. Bounding moduli by power sums. Growth of complex
sheet values in terms of distance from punctures.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace DiskEstimates

open Polynomial Filter
open scoped Topology

/-! ## Dense values and left limits -/

/-! ## Fourier bound -/

/-- Can find arbitrarily large numbers of summands for which averaging is contractive. -/
def Averaging (K : Type*) [NormedField K] : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, m < n ∧ 0 < ‖(n : K)‖ ∧
    ∀ (M : ℝ) (f : ℕ → K), (∀ j, ‖f j‖ ≤ M) →
      ‖∑ j ∈ Finset.range n, f j‖ ≤ M * ‖(n : K)‖

/-! ## Spectral radius by traces

If all the power sums tend to zero then 1 can't be among the points:
apply a polynomial in the shift operator to annihilate all points except 1.
-/

end DiskEstimates

open Polynomial

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Gauss_Core
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

namespace Gauss

open scoped NNReal

section Fractions

variable {A : Type*} [CommRing A] [Nontrivial A]
variable (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)

include hv in
/-- The valuation associated to a nonarchimedean absolute value. -/
def toValuation : Valuation A ℝ≥0 where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq (map_zero v)
  map_one' := NNReal.eq (map_one v)
  map_mul' a b := NNReal.eq (map_mul v a b)
  map_add_le_max' a b := hv a b

@[simp] theorem coe_toValuation (a : A) : (toValuation v hv a : ℝ) = v a := rfl

theorem toValuation_avoids : nonZeroDivisors A ≤ (toValuation v hv).supp.primeCompl :=
  fun _ ha he ↦ nonZeroDivisors.ne_zero ha ((v.eq_zero).mp (congrArg NNReal.toReal he))

variable {L : Type*} [Field L]

/-- A nonnegative-real-valued valuation as an absolute value. -/
def ofValuation (w : Valuation L ℝ≥0) : AbsoluteValue L ℝ where
  toFun x := w x
  map_mul' _ _ := congrArg NNReal.toReal (w.map_mul _ _)
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' _ := NNReal.coe_eq_zero.trans w.zero_iff
  add_le' x y := NNReal.coe_le_coe.mpr ((w.map_add x y).trans (max_le le_self_add le_add_self))

variable (L) [Algebra A L] [IsFractionRing A L]

/-- Extend a nonarchimedean absolute value to the fraction field. -/
def fracAbs : AbsoluteValue L ℝ :=
  ofValuation ((toValuation v hv).extendToLocalization (toValuation_avoids v hv) L)

@[simp] theorem fracAbs_algebraMap (a : A) :
    fracAbs v hv L (algebraMap A L a) = v a :=
  congrArg NNReal.toReal
    ((toValuation v hv).extendToLocalization_apply_map_apply (toValuation_avoids v hv) L a)

end Fractions

section Polynomial

variable {A : Type*} [CommRing A]
variable (v : AbsoluteValue A ℝ)

theorem gaussNorm_le_iff {f : A[X]} {r : ℝ} :
    f.gaussNorm v 1 ≤ r ↔ ∀ n, v (f.coeff n) ≤ r := by
  constructor
  · intro h n
    simpa only [one_pow, mul_one] using (f.le_gaussNorm v zero_le_one n).trans h
  · intro h
    obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm v 1
    rw [hi, one_pow, mul_one]
    exact h i

variable (hv : IsNonarchimedean v)

/-- Bundled Gauss norm (nonarchimedean). -/
def polyAbs : AbsoluteValue A[X] ℝ :=
  letI := gaussNorm_isAbsoluteValue hv zero_lt_one
  IsAbsoluteValue.toAbsoluteValue (gaussNorm v 1)

theorem nonarch_polyAbs : IsNonarchimedean (polyAbs v hv) :=
  isNonarchimedean_gaussNorm v hv zero_le_one

end Polynomial
end Gauss

variable {k : Type*} [Field k]

variable {Ω : Type*} [NormedField Ω]

/-- Says evaluation at `x` realizes the unit Gauss norm over `ι`. -/
structure IsGauss (ι : k →+* Ω) (x : Ω) : Prop where
  norm_eq_one : ‖x‖ = 1
  norm_coeff_le (f : k[X]) (i : ℕ) : ‖ι (f.coeff i)‖ ≤ ‖f.eval₂ ι x‖

namespace Gauss

variable {ι : k →+* Ω} {x : Ω}

/-- Absolute value induced by a normed-field embedding. -/
def pullAbs (ι : k →+* Ω) : AbsoluteValue k ℝ where
  toFun a := ‖ι a‖
  map_mul' a b := by simp
  nonneg' _ := norm_nonneg _
  eq_zero' a := by simp
  add_le' a b := by simpa using norm_add_le (ι a) (ι b)

@[simp] theorem pullAbs_apply (a : k) : pullAbs ι a = ‖ι a‖ := rfl

end Gauss

namespace IsGauss
variable {ι : k →+* Ω} {x : Ω} (hx : IsGauss ι x)
include hx

theorem eval_injective : Function.Injective (eval₂RingHom ι x) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  change f.eval₂ ι x = 0 at hf
  ext i
  have := hx.norm_coeff_le f i
  simpa [hf] using this

/-- Rational evaluation at a Gauss variable. -/
def evalRat : RatFunc k →+* Ω := IsFractionRing.lift hx.eval_injective

@[simp] theorem evalRat_polynomial (f : k[X]) :
    hx.evalRat (algebraMap k[X] (RatFunc k) f) = f.eval₂ ι x :=
  IsFractionRing.lift_algebraMap _ _

@[simp] theorem evalRat_C (a : k) : hx.evalRat (RatFunc.C a) = ι a := by
  rw [← RatFunc.algebraMap_C, evalRat_polynomial, eval₂_C]

@[simp] theorem evalRat_X : hx.evalRat RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, evalRat_polynomial, eval₂_X]

@[simp] theorem evalRat_algebraMap (a : k) :
    hx.evalRat (algebraMap k (RatFunc k) a) = ι a :=
  hx.evalRat_C a

end IsGauss

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Growth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

variable {k : Type}
  [Field k]
  [CharZero k]

variable {Ω : Type} [NontriviallyNormedField Ω]

/-! ## Gauss points of disks -/

section

variable {E : Type} [NormedField E]

/-- Evaluating a polynomial at z reads the Gauss norm on a disk. -/
structure ReadsDisk (ι : k →+* Ω) (c : Ω) (r : ℝ)
    (τ : k →+* E) (z : E) : Prop where
  pos : 0 < r
  eval (f : k[X]) {M : ℝ} :
    ‖f.eval₂ τ z‖ ≤ M ↔
      ∀ i, ‖(Polynomial.taylor c (f.map ι)).coeff i‖ * r^i ≤ M

end

end OAI.NumberTheory.Transcendence.Curves.Cover
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_TransferProof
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

variable {k : Type}
  [Field k]

variable [NumberField k]

variable (ρ)
  (a : k)

def Poly (f : ℝ → ℝ) := ∃ n : ℕ, ∀ x, 2 ≤ x → |f x| ≤ x^n

end OAI.NumberTheory.Transcendence.Curves.Cover.TransferProof
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Gauss_Overfield
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

open Topology UniformSpace

variable {k : Type u} [Field k]

/-- A norm-preserving embedding gives a normed algebra. -/
abbrev normedAlgebra {K L : Type*} [NormedField K] [NormedField L]
    (j : K →+* L) (hj : ∀ a, ‖j a‖ = ‖a‖) : NormedAlgebra K L :=
  letI := j.toAlgebra
  { norm_smul_le := fun a x ↦ le_of_eq (by
      change ‖j a * x‖ = _
      rw [norm_mul, hj]) }

end OAI.NumberTheory.Transcendence.Gauss

namespace OAI.NumberTheory.Transcendence.IsGauss

/-! Closed Gauss subfield, and density tools. -/

open Polynomial Topology

variable {k Ω : Type*} [Field k] [NormedField Ω] {ι : k →+* Ω} {x : Ω}
variable (hx : IsGauss ι x)

/-- Closed subfield generated by the Gauss variable over the constants. -/
def closedField : Subfield Ω :=
  hx.evalRat.fieldRange.topologicalClosure

theorem mem_closedField {a : Ω} :
    a ∈ hx.closedField ↔ a ∈ closure (Set.range hx.evalRat) := Iff.rfl

theorem evalRat_mem (f : RatFunc k) : hx.evalRat f ∈ hx.closedField :=
  hx.mem_closedField.mpr (subset_closure (Set.mem_range_self _))

/-- Rational evaluation into the closed Gauss field. -/
def evalClosed : RatFunc k →+* hx.closedField :=
  hx.evalRat.codRestrict _ hx.evalRat_mem

@[simp] theorem coe_evalClosed (f : RatFunc k) : (hx.evalClosed f : Ω) = hx.evalRat f := rfl

open IntermediateField

end OAI.NumberTheory.Transcendence.IsGauss
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Gauss_Laurent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- Bounded coefficients. -/
def LaurentBounded (v : AbsoluteValue k ℝ) (s : k⸨X⸩) : Prop :=
  ∃ R, ∀ i, v (s.coeff i) ≤ R

/-- Sup norm of a bounded series. -/
def laurentNorm (v : AbsoluteValue k ℝ) (s : k⸨X⸩) : ℝ :=
  ⨆ i, v (s.coeff i)

variable {v : AbsoluteValue k ℝ} {s t : k⸨X⸩}

theorem laurentBounded_iff :
    LaurentBounded v s ↔ BddAbove (Set.range fun i ↦ v (s.coeff i)) :=
  by simp [LaurentBounded, BddAbove, upperBounds, Set.Nonempty]

theorem LaurentBounded.le (h : LaurentBounded v s) (i : ℤ) :
    v (s.coeff i) ≤ laurentNorm v s :=
  le_ciSup (laurentBounded_iff.mp h) i

theorem LaurentBounded.nonneg (h : LaurentBounded v s) : 0 ≤ laurentNorm v s :=
  (v.nonneg _).trans (h.le 0)

theorem LaurentBounded.norm_le_iff (h : LaurentBounded v s) {R : ℝ} :
    laurentNorm v s ≤ R ↔ ∀ i, v (s.coeff i) ≤ R :=
  ⟨fun hR i ↦ (h.le i).trans hR, ciSup_le⟩

namespace Gauss

variable (v)

theorem le_single (i j : ℤ) (a : k) :
    v ((single i a).coeff j) ≤ v a := by
  rw [coeff_single]
  split
  · exact le_rfl
  · rw [map_zero]
    exact v.nonneg _

end Gauss

namespace LaurentBounded

variable (v)

theorem single (i : ℤ) (a : k) : LaurentBounded v (HahnSeries.single i a) :=
  ⟨_, fun j ↦ Gauss.le_single v i j a⟩

theorem C (a : k) : LaurentBounded v (HahnSeries.C a) := single v 0 a

theorem algebraMap (a : k) : LaurentBounded v (algebraMap k k⸨X⸩ a) := C v a

end LaurentBounded

@[simp] theorem laurentNorm_single (i : ℤ) (a : k) :
    laurentNorm v (single i a) = v a := by
  refine le_antisymm (ciSup_le fun j ↦ Gauss.le_single v i j a) ?_
  simpa using (LaurentBounded.single v i a).le i

@[simp] theorem laurentNorm_zero : laurentNorm v 0 = 0 := by simp [laurentNorm]

theorem LaurentBounded.norm_zero_iff (h : LaurentBounded v s) :
    laurentNorm v s = 0 ↔ s = 0 := by
  constructor
  · intro hz
    ext i
    exact v.eq_zero.mp (le_antisymm ((h.le i).trans_eq hz) (v.nonneg _))
  · rintro rfl; exact laurentNorm_zero

theorem laurentBounded_single_mul_iff (n : ℤ) :
    LaurentBounded v (single n 1 * s) ↔ LaurentBounded v s := by
  simp only [LaurentBounded, coeff_single_mul, one_mul]
  exact exists_congr fun _ ↦
    ⟨fun h i ↦ by simpa only [add_sub_cancel_right] using h (i + n), fun h i ↦ h _⟩

theorem laurentNorm_single_mul (n : ℤ) :
    laurentNorm v (single n 1 * s) = laurentNorm v s := by
  simp only [laurentNorm, coeff_single_mul, one_mul]
  exact (Equiv.subRight n).surjective.iSup_comp (fun i ↦ v (s.coeff i))

theorem coeff_coe_le_iff (f : k⟦X⟧) {R : ℝ} :
    (∀ i : ℤ, v ((f : k⸨X⸩).coeff i) ≤ R) ↔ ∀ n, v (PowerSeries.coeff n f) ≤ R := by
  constructor
  · intro h n
    simpa only [LaurentSeries.coeff_coe_powerSeries] using h n
  · intro h i
    rw [PowerSeries.coeff_coe]
    split
    · rw [map_zero]; exact (v.nonneg _).trans (h 0)
    · exact h _

theorem laurentBounded_coe_iff (f : k⟦X⟧) :
    LaurentBounded v (f : k⸨X⸩) ↔ ∃ R, ∀ n, v (PowerSeries.coeff n f) ≤ R :=
  exists_congr fun _ ↦ coeff_coe_le_iff f

/-- Identification with Mathlib's Gauss norm. -/
theorem LaurentBounded.norm_coe (f : k⟦X⟧) (h : LaurentBounded v (f : k⸨X⸩)) :
    laurentNorm v (f : k⸨X⸩) = PowerSeries.gaussNorm v 1 f := by
  simp only [PowerSeries.gaussNorm_eq, one_pow, mul_one]
  have hb : BddAbove (Set.range fun n ↦ v (PowerSeries.coeff n f)) := by
    obtain ⟨R, hR⟩ := (laurentBounded_coe_iff f).mp h
    exact ⟨R, Set.forall_mem_range.mpr hR⟩
  exact eq_of_forall_ge_iff fun _ ↦ by rw [h.norm_le_iff, ciSup_le_iff hb, coeff_coe_le_iff]

namespace Gauss

theorem abs_sum_le (hv : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → k)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ i ∈ s, v (f i) ≤ R) :
    v (∑ i ∈ s, f i) ≤ R := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

theorem coeff_mul_le (hv : IsNonarchimedean v) {R S : ℝ}
    (h : ∀ i, v (s.coeff i) ≤ R) (g : ∀ i, v (t.coeff i) ≤ S) (i : ℤ) :
    v ((s * t).coeff i) ≤ R * S := by
  have hR := (v.nonneg _).trans (h 0)
  rw [HahnSeries.coeff_mul]
  apply abs_sum_le hv _ _ (mul_nonneg hR ((v.nonneg _).trans (g 0)))
  intro j _
  rw [map_mul]
  exact mul_le_mul (h _) (g _) (v.nonneg _) hR

end Gauss

namespace LaurentBounded

theorem add (h : LaurentBounded v s) (g : LaurentBounded v t) :
    LaurentBounded v (s + t) :=
  ⟨laurentNorm v s + laurentNorm v t,
    fun i ↦ by rw [coeff_add]; exact (v.add_le _ _).trans (add_le_add (h.le i) (g.le i))⟩

theorem mul (h : LaurentBounded v s) (g : LaurentBounded v t) (hv : IsNonarchimedean v) :
    LaurentBounded v (s * t) :=
  ⟨_, Gauss.coeff_mul_le hv h.le g.le⟩

theorem norm_add (h : LaurentBounded v s) (g : LaurentBounded v t) (hv : IsNonarchimedean v) :
    laurentNorm v (s + t) ≤ max (laurentNorm v s) (laurentNorm v t) := by
  refine ciSup_le fun i ↦ ?_
  rw [coeff_add]
  exact (hv _ _).trans (max_le_max (h.le i) (g.le i))

end LaurentBounded

namespace Gauss

/-! The lower bound for products. Reduce to power series by shifting;
then truncate to polynomials at each radius r < 1. -/

open PowerSeries Filter Topology

variable {f g : k⟦X⟧} {R S T : ℝ}

theorem trunc_norm_le (hf : ∀ n, v (PowerSeries.coeff n f) ≤ R) (n : ℕ) :
    Polynomial.gaussNorm v 1 (trunc n f) ≤ R := by
  refine (gaussNorm_le_iff v).mpr fun i ↦ ?_
  rw [coeff_trunc]
  split
  · exact hf _
  · rw [map_zero]; exact (v.nonneg _).trans (hf i)

end Gauss

namespace Gauss

variable (v) (hv : IsNonarchimedean v)

/-- Bounded Laurent series as a subalgebra. -/
def boundedLaurent : Subalgebra k k⸨X⸩ where
  carrier := {s | LaurentBounded v s}
  algebraMap_mem' := LaurentBounded.algebraMap v
  add_mem' := LaurentBounded.add
  mul_mem' h g := LaurentBounded.mul h g hv

end Gauss

variable {Ω : Type*} [NormedField Ω]

/-- An embedding of the Laurent series field satisfying the Gauss
property on **all bounded** series. -/
def IsLaurentGauss (v : AbsoluteValue k ℝ) (σ : k⸨X⸩ →+* Ω) : Prop :=
  ∀ ⦃s⦄, LaurentBounded v s → ‖σ s‖ = laurentNorm v s

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_UltraDisk
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cauchy estimates on ultrametric disks

For ordinary disks of radius R:

1. Prove a priori Taylor bounds by lifting the Taylor series of the completed
   Gauss field to the fiber field. Spectral estimates let us use the resulting
   bounds at the center as well as the Gauss fiber. This gives the bound
   `coeff * (R * ‖g‖²)^i ≤ sup`.
2. At this smaller radius the series have bounded coefficients. Hence we can
   use them to evaluate over the Laurent series Gauss point, and identify
   spectral norm with the supremum of weighted coefficients (for radii in
   the value group).
3. For regular sections of degree n, use spectral growth to absorb the tail,
   so just the first n+1 coefficients at each sheet suffice.
4. Match sheets over this disk by Taylor evaluation.
-/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type}
  [Field k]
open PowerSeries

namespace UltraDisk

section

open scoped Polynomial

variable {F : Type} [Field F]

@[local simp] theorem rescale_C0 (s a : F) : rescale s (C a) = C a := by
  ext i
  by_cases h : i = 0 <;> simp [coeff_rescale, coeff_C, h]

@[local simp] theorem rescale_zero (s : F) (f : F⟦X⟧) :
    constantCoeff (rescale s f) = constantCoeff f := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul]

end

open DiskEstimates

open scoped LaurentSeries

end UltraDisk

end OAI.NumberTheory.Transcendence.Curves.Cover
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Et_Basis
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine étale neighborhood towers
-/

section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence.OverPoint

variable {X Y : Scheme.{0}}

namespace SmallAtlas

namespace Nbhd
variable {A x}

variable (A)

variable {A}

lemma factors_initial {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [IsCofiltered C] [F.Initial] {d : D} {c : C} (f : d ⟶ F.obj c) :
    ∃ k, ∃ u : k ⟶ c, ∃ v : F.obj k ⟶ d, v ≫ f = F.map u := by
  obtain ⟨a, ⟨g⟩⟩ := (F.initial_iff_of_isCofiltered.mp inferInstance).1 d
  obtain ⟨b, p, q, -⟩ := IsCofilteredOrEmpty.cone_objs a c
  obtain ⟨k, t, ht⟩ := Functor.Initial.exists_eq F (F.map p ≫ g ≫ f) (F.map q)
  exact ⟨k, t ≫ q, F.map t ≫ F.map p ≫ g, by rw [Category.assoc, Category.assoc, ht, F.map_comp]⟩

open Opposite

end Nbhd
end SmallAtlas

end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Et_Strict
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Strict local schemes

Use `IsStrictCenter a` if X is strictly local with closed point a;
if x is geometric we usually write `IsStrictCenter x.center`.

We also give the ring criterion for `StrictHenselian` used to
construct strict henselizations.
-/

section
open CategoryTheory Limits AlgebraicGeometry
open IsLocalRing
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X Y Z : Scheme.{0}} {R : Type} [CommRing R]

/-- Section of an unramified morphism is an open immersion. -/
lemma isOpenImmersion_of_section (f : Y ⟶ X)
    [IsOpenImmersion (pullback.diagonal f)] (s : X ⟶ Y) (hs : s ≫ f = 𝟙 _) :
    IsOpenImmersion s := by
  let P : MorphismProperty Scheme.{0} := @IsOpenImmersion
  have : P.HasOfPostcompProperty P.diagonal :=
    (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal ..).mpr le_rfl
  exact P.of_postcomp (W' := P.diagonal) s f (by rw [MorphismProperty.diagonal_iff]; unfold P; infer_instance)
    (by rw [hs]; exact P.id_mem _)

lemma section_rigidity (f : Y ⟶ X) (s : X ⟶ Y) [IsOpenImmersion s]
    (hs : s ≫ f = 𝟙 _) (g : Z ⟶ Y) (h : Set.range g ⊆ Set.range s) :
    (g ≫ f) ≫ s = g := by
  rw [← IsOpenImmersion.lift_fac s g h, Category.assoc _ _ f, hs, Category.comp_id]

/-- X is strictly local with closed point a. -/
structure IsStrictCenter (a : X) : Prop where
  section_through : ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y), f y = a →
    ∃ s : X ⟶ Y, s ≫ f = 𝟙 _ ∧ s a = y

namespace IsStrictCenter

variable {a : X} (ha : IsStrictCenter a)
include ha

lemma isIso (f : Y ⟶ X) [IsOpenImmersion f] (h : a ∈ Set.range f) : IsIso f := by
  obtain ⟨y, h⟩ := h
  obtain ⟨s, hs, -⟩ := ha.section_through f y h
  exact ⟨s, (cancel_mono f).mp (by simp [hs]), hs⟩

end IsStrictCenter

open Polynomial
open scoped Polynomial

namespace Hensel

variable {A : Type} [CommRing A] {K : Type} [Field K]

/-- A map from A to R has the étale lifting property (relative to v). -/
def EtaleLifting (i : A →+* R) (v : R →+* K) : Prop :=
  ∀ {B : Type} [CommRing B] (f : A →+* B), RingHom.Etale f →
    ∀ g : B →+* K, g.comp f = v.comp i →
      ∃ u : B →+* R, u.comp f = i ∧ v.comp u = g

namespace EtaleLifting

variable {i : A →+* R} {v : R →+* K} (h : EtaleLifting i v)

include h

lemma isUnit (a : A) (ha : IsUnit (v (i a))) : IsUnit (i a) := by
  obtain ⟨u, hu, -⟩ := h (algebraMap A (Localization.Away a))
    (RingHom.etale_algebraMap.mpr inferInstance)
    (IsLocalization.Away.lift a (g := v.comp i) ha) (by ext; simp)
  rw [← hu]
  exact (IsLocalization.Away.algebraMap_isUnit a).map u

lemma lift_simple (p : A[X]) (hp : p.Monic) (a : K)
    (ha : p.eval₂ (v.comp i) a = 0)
    (ha' : p.derivative.eval₂ (v.comp i) a ≠ 0) :
    ∃ r : R, (p.map i).IsRoot r ∧ v r = a := by
  let P : StandardEtalePair A := ⟨p, hp, derivative p, 1, 0, 1, by simp⟩
  let := (v.comp i).toAlgebra
  let g := P.lift a ⟨ha, isUnit_iff_ne_zero.mpr ha'⟩
  obtain ⟨u, h₁, h₂⟩ := h (algebraMap A P.Ring)
    (RingHom.etale_algebraMap.mpr inferInstance) g.toRingHom
    (RingHom.ext g.commutes)
  refine ⟨u P.X, ?_, (DFunLike.congr_fun h₂ _).trans (P.lift_X ..)⟩
  let := i.toAlgebra
  let f : P.Ring →ₐ[A] R := { u with commutes' := DFunLike.congr_fun h₁ }
  rw [Polynomial.IsRoot, eval_map]
  exact (P.hasMap_X.map f).1

end EtaleLifting
end Hensel

lemma isLocalRing_of_local {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] : IsLocalRing R := by
  have := f.domain_nontrivial
  apply of_isUnit_or_isUnit_of_isUnit_add
  intro x y h
  rw [← isUnit_map_iff f, ← isUnit_map_iff f y]
  exact isUnit_or_isUnit_of_isUnit_add (by rw [← map_add]; exact h.map f)

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Defs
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

variable {n : ℕ} {J : Type} [DecidableEq J] [Fintype J]

/-- Allowed integral translation vectors. -/
def Cube (ι : Type) (A : ℕ) :=
  {a : ι → ℤ // ∀ i, (a i).natAbs ≤ A}

instance instFintypeCube {A : ℕ} : Fintype (Cube ι A) := by
  let f : Cube ι A → ι → Set.Icc (-(A : ℤ)) (A : ℤ) :=
    fun a i => ⟨a.1 i, by have := a.2 i; constructor <;> omega⟩
  exact Fintype.ofInjective f fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Matrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix tensor operations and tensor expressions

Low-level API over arbitrary commutative rings. Column vectors.
* `FI` bundles finite index types.
* `glSum`, `glTens`, `glDual`: blocks, Kronecker product, contragredient,
  bundled as group morphisms.
* `TensorExpr`: formal +,⊗,dual expressions in a generator and the tensor unit.
  `TensorExpr.eval` on invertible matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker TensorProduct

/-- Bundle index types. Unlike `FintypeCat`, remembers both instances, so that
e.g. square matrices have definitionally the expected "one" and multiplication.
Use for quantification/packaging; ordinary declarations can just use unbundled
`(n : Type) [DecidableEq n] [Fintype n]`. -/
structure FI where
  α : Type
  [dec : DecidableEq α]
  [fin : Fintype α]

attribute [instance] FI.dec FI.fin

instance instCoeSortFIType : CoeSort FI Type := ⟨FI.α⟩

/-! ## Column vectors and the usual direct sum, tensor product and dual

We give the correspondence also on general rectangular matrices (not just GL).
-/

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Algebra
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

/-! ## Direct sums of affine actions -/

namespace Drive

/-! ## Representing polynomials -/

variable {K : IntermediateField ℚ ℂ}
variable {ι J W : Type} {d : J → Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J] [DecidableEq W] [Fintype W]
variable [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
variable (e : (Σ j, d j) ≃ ι)

/-! ## Direct sums of vertices -/

/-! ## Splitting a translation -/

omit [DecidableEq ι] [Fintype ι] [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)] in
section

variable {A : ℕ}

/-- Restrict a cube to a block. -/
def Cube.project (a : Cube ι A) (j : J) : Cube (d j) A :=
  ⟨fun i => a.1 (e ⟨j,i⟩), fun _ => a.2 _⟩

end

end Drive
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Basic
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
open MatrixApprox

variable {B : Type}
  [Fintype B]
  [DecidableEq B]
  {J : Type}

/-! ### Conventions -/

def UnitBound {ι K : Type} [Norm K] (u : ι → K) : Prop :=
  ∀ i, ‖u i‖ ≤ 1

def GLBound {K : Type} [CommRing K] [Norm K] (r : ℝ) (g : GL B K) : Prop :=
  (∀ i j, ‖g.val i j‖ ≤ exp r) ∧ (∀ i j, ‖(g⁻¹).val i j‖ ≤ exp r)

abbrev glCast (K : Type) [CommRing K] : GL B ℤ →* GL B K :=
  GeneralLinearGroup.map (Int.castRingHom K)

def reduce (n : ℕ) (v : B → ℤ) : B → ZMod n :=
  fun i => (v i : ZMod n)

def frac (n : ℕ) (v : B → ℤ) : B → ℂ :=
  fun i => (v i : ℂ) / n

/-! ### Good behavior -/

/-- Span test for the transported readers. -/
def reads (r : B) (T : B → GL B ℤ) : Matrix B B ℂ :=
  .of fun a i => ((T a).val r i : ℂ)

def SumPoint (P : GL B ℂ) (n : ℕ) (η : B → ℂ) (x : B → ℤ) : B → ℂ :=
  (P⁻¹).val *ᵥ η + frac n x

/-! ### Localization

Near any move we ask for a matrix supported on short transports. For
simplicity they are differences of local frames, chosen one per position;
thus a block of the matrix is supported on *one* path action. We need
no bound on the scalars multiplying these path substitutions.
-/

/-! ### Finite-system identifications -/

/-! ### Sample transitions -/

/-! ### Nonarchimedean transitions -/

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Scale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Turning runs into readiness

Criterion `ready_of_runs`: exhibit runs at bounded fee, for every precision
reserve. Includes basic estimates for scaling.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

variable {n d A c m : ℕ}

/-- The standard scaling condition. -/
structure Scale (n d A c m : ℕ) : Prop where
  n_ge : 2 ≤ n
  d_ge : 2 ≤ d
  a_ge : 2 ≤ A
  c_ge : 2 ≤ c
  m_ge : (n * d * A)^c ≤ m

/-- Unit cost in this scale. -/
def budget (n d A c m : ℕ) : ℝ := c * m * Real.log ((n : ℝ) * d * A)

namespace Scale

variable (s : Scale n d A c m)
include s

lemma base : 8 ≤ n * d * A :=
  Nat.mul_le_mul (Nat.mul_le_mul s.n_ge s.d_ge) s.a_ge

lemma two : 2 ≤ n * d * A := le_trans (by decide) s.base
lemma one : 1 ≤ n * d * A := le_trans (by decide) s.two

lemma log : 1 ≤ Real.log ((n : ℝ) * d * A) := by
  have h : (8 : ℝ) ≤ n * d * A := by exact_mod_cast s.base
  exact (Real.le_log_iff_exp_le (by positivity)).2 ((le_of_lt Real.exp_one_lt_three).trans
    (le_trans (by norm_num) h))

end Scale

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Deploy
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

variable {b : ι → ℕ}
  {Q : Prop}

lemma scale_mono (s : Scale N d A c m) {r : ℕ} (hr : 2 ≤ r) (hle : r ≤ c) :
    Scale N d A r m :=
  ⟨s.n_ge, s.d_ge, s.a_ge, hr, (Nat.pow_le_pow_right s.one hle).trans s.m_ge⟩

lemma budget_mono (s : Scale N d A c m) {r : ℕ} (hle : r ≤ c) :
    budget N d A r m ≤ budget N d A c m := by
  have := s.log
  unfold budget
  gcongr

end Affine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Spectator
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding a spectator register to a matrix

A matrix `M` on one register acts on a larger register split by `e`, using
the identity on the second factor (the spectator). We record estimates in
the form we will use them, including that this does not raise the joint
affine height and that it preserves relative rank losses.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

variable {R X S T : Type*} [DecidableEq S] (e : T ≃ X × S)

def withSpectator [Zero R] (M : Matrix X X R) : Matrix T T R :=
  (blockDiagonal (fun _ => M)).submatrix e e

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_ProdRightComm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Swapping the last two coordinates of a triple -/

section

namespace OAI.NumberTheory.Transcendence

variable (A B C : Type*)

/-- Flip the last two coordinates. -/
def prodRightComm : (A × B) × C ≃ (A × C) × B :=
  (Equiv.prodAssoc ..).trans
    ((Equiv.prodCongr (.refl _) (Equiv.prodComm ..)).trans (Equiv.prodAssoc ..).symm)

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Primitive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive readiness from arc packets

Main quantitative step: `Affine.Fits.deploy`. Given a path packet
(`Arc.Available`), the corresponding path move can be deployed. We
execute this move using the arc cut, with accuracy parameter widened
in order to pay for the norm of the jet translation and to be able to
also erase tile boundaries. Constants in the polynomial losses (on
space and jet length), budgets, and thresholds are all independent
of the growing representation.

Together with the direction transport argument this gives readiness
whenever the moves (and inverses) connect the vertex with one at which
there is a fixed direction, and the transports of that direction generate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox Arc

variable {ι : Type}
  [DecidableEq ι]
  [Fintype ι]
  {J : Type}
  [DecidableEq J]
  [Fintype J]
  {N A d m c C : ℕ}

namespace Scale

variable (s : Scale N d A C m)
include s

omit s in
def jetFee (c : ℕ) : ℝ := (1+1+c) + (c + c*c*2)

end Scale

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Exponential_Transport_LoopDress
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- Sheets, register and jets. -/
abbrev Wire (α Y : Type*) (m : ℕ) := (α × Y) × Fin m

/-- Swap jets and register. -/
def swap : Wire α Y m ≃ (α × Fin m) × Y where
  toFun i := ((i.1.1,i.2),i.1.2)
  invFun i := ((i.1.1,i.2),i.1.2)

section
variable [CommRing R]

open scoped PowerSeries

/-- The underlying sheet step, doing nothing on auxiliary register Y. -/
def widen (Y : Type*) [DecidableEq Y]
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    Matrix (Wire β Y m) (Wire α Y n) R :=
  (S ⊗ₖ (1 : Matrix Y Y R)).submatrix swap swap

end

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_Cx_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concrete cochain complexes

This is a lightweight interface to ℤ-graded cochain complexes of abelian groups.
See the Mathlib bridge for compatibility with `CochainComplex` in Mathlib.
We represent them concretely to permit
* mixed-universe maps (e.g., between Godement resolutions resized to
  different universes),
* explicit cycle manipulations with low defeq overhead through many
  iterated complexes, cones, pushforwards and changes of scalars.

`d` is indexed by *both* degrees, and an equality rather than a support
condition; this convention is used throughout `OAI.NumberTheory.Transcendence.Cx`.

`X ⟶ₖ Y` is a cochain map; `X ⟶ Y` is available too (definitionally
the same) if universes align. Compositions are `g.comp f` (`f ≫ g`
also for aligned universes). `ext` for maps gives element-wise goals.

`X.Cycle`, `X.Bdry` are cocycle and coboundary predicates.
`X.H i` is the cohomology group (opaque API). Use `X.cl x` for the
class of a cocycle `x` (function totalized to permit rewriting).
For a cochain map `f` use `f.H i` for the induced map on cohomology;
`f.Qiso` says it's a quasi-isomorphism.
Given `a : X.H i` use `obtain ⟨x, hx, rfl⟩ := X.cl_surj a`.
`apply Cx.H_ext; intro x hx; simp [hx]` tests equality of two maps
from cohomology on such classes and simplifies (provide known
cocycles `hx` as simp arguments).
-/

section

open CategoryTheory

universe u v w u'

namespace OAI.NumberTheory.Transcendence

/-- A cochain complex of abelian groups. -/
structure Cx where
  /-- Terms. -/
  E : ℤ → AddCommGrpCat.{u}
  /-- Differential. -/
  d {i j} (h : i + 1 = j) : E i →+ E j
  /-- d² = 0. -/
  d_d {i j k} (h : i + 1 = j) (g : j + 1 = k) (x : E i) : d g (d h x) = 0

attribute [simp] Cx.d_d

/-- A cochain map, possibly between universes. -/
structure Cx.Hom (X : Cx.{u}) (Y : Cx.{v}) where
  /-- Component maps. -/
  f (i : ℤ) : X.E i →+ Y.E i
  /-- Commutation with d. -/
  comm {i j} (h : i + 1 = j) (x : X.E i) : Y.d h (f i x) = f j (X.d h x)

scoped infixr:10 " ⟶ₖ " => Cx.Hom

attribute [simp] Cx.Hom.comm

namespace Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}

namespace Hom

lemma f_injective : Function.Injective (f : (X ⟶ₖ Y) → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext]
lemma ext {f g : X ⟶ₖ Y} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  f_injective (funext fun i => AddMonoidHom.ext (h i))

@[implicit_reducible] def id (X : Cx) : X ⟶ₖ X where
  f _ := AddMonoidHom.id _
  comm _ _ := rfl

def comp (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) : X ⟶ₖ Z where
  f i := (g.f i).comp (f.f i)
  comm _ _ := by simp

@[simp] lemma id_f (i : ℤ) : (id X).f i = AddMonoidHom.id _ := rfl

@[simp] lemma comp_f (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) (i : ℤ) :
    (g.comp f).f i = (g.f i).comp (f.f i) := rfl

@[simp] lemma id_comp (f : X ⟶ₖ Y) : (id Y).comp f = f := rfl
@[simp] lemma comp_id (f : X ⟶ₖ Y) : f.comp (id X) = f := rfl

instance instZero : Zero (X ⟶ₖ Y) := ⟨⟨0, by simp⟩⟩
instance instAdd : Add (X ⟶ₖ Y) := ⟨fun f g => ⟨f.f + g.f, by simp⟩⟩
instance instNeg : Neg (X ⟶ₖ Y) := ⟨fun f => ⟨-f.f, by simp⟩⟩
instance instSub : Sub (X ⟶ₖ Y) := ⟨fun f g => ⟨f.f - g.f, by simp⟩⟩
instance instSMulNat : SMul ℕ (X ⟶ₖ Y) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩
instance instSMulInt : SMul ℤ (X ⟶ₖ Y) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩

instance instAddCommGroup : AddCommGroup (X ⟶ₖ Y) :=
  Function.Injective.addCommGroup f f_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_f (i : ℤ) : (0 : X ⟶ₖ Y).f i = 0 := rfl
@[simp] lemma add_f (f g : X ⟶ₖ Y) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : X ⟶ₖ Y) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : X ⟶ₖ Y) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : X ⟶ₖ Y) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : X ⟶ₖ Y) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl

@[simp] lemma comp_zero (g : Y ⟶ₖ Z) : g.comp (0 : X ⟶ₖ Y) = 0 := by ext; simp
@[simp] lemma zero_comp (f : X ⟶ₖ Y) : (0 : Y ⟶ₖ Z).comp f = 0 := by ext; simp

end Hom

instance instCategory : Category.{u} Cx.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] lemma id_f (i : ℤ) : Hom.f (𝟙 X) i = AddMonoidHom.id _ := rfl

@[simp] lemma comp_f {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).f i = (g.f i).comp (f.f i) := rfl

section
variable {Y : Cx.{u}}

@[ext]
lemma cat_ext {f g : X ⟶ Y} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  Hom.ext h

end

end Cx
end OAI.NumberTheory.Transcendence

end

section
noncomputable section

open CategoryTheory
universe u v w u'

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
  {i j k : ℤ}

/-!
Implementation trick: keep H mostly opaque, for efficiency across many
layers of nested objects, but ensure `n •` with n : ℤ is definitionally
action by `n • id` (to avoid Module ℤ diamonds later).
The HCore names are internal.
-/
namespace HCore

@[expose, implicit_reducible] def reset {A : Type*} [g : AddCommGroup A]
    (f : ℤ → A → A) (eq : ∀ n a, f n a = n • a) : AddCommGroup A :=
  { g with
    zsmul := f
    zsmul_zero' := by
      intro a
      change f 0 a = 0
      rw [eq]
      exact SubNegMonoid.zsmul_zero' a
    zsmul_succ' := by
      intro n a
      change f n.succ a = f n a + a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_succ' n a
    zsmul_neg' := by
      intro n a
      change f (Int.negSucc n) a = -f n.succ a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_neg' n a }

end HCore

/-- Vanishing in low chain degrees. -/
@[expose] def IsGE (X : Cx) (b : ℤ) : Prop := ∀ i, i < b → Subsingleton (X.E i)

/-- Vanishing in high chain degrees. -/
@[expose] def IsLE (X : Cx) (b : ℤ) : Prop := ∀ i, b < i → Subsingleton (X.E i)

@[expose] def BoundedBelow (X : Cx) : Prop := ∃ b, X.IsGE b

end OAI.NumberTheory.Transcendence.Cx
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_Betti_Frame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cochains represented on generators, and their chains

A frame `F` is a functor in coefficients `A ↦ F.cochain A` (a cochain
complex) together with an identification degreewise with all functions
from a set of generators `F.gen i` to `A`.

This allows constructing a chain complex for `F` automatically: terms are
`F.gen i →₀ A`; mapping this out to `B` represents cochains with
coefficients in `A →+ B`. So we transpose the differential simply using
Yoneda; there are no finiteness conditions to check. Similarly any natural
map of cochains induces a chain map in the other direction.

We provide both orientations of the degrees:
* Natural orientation, degree i chains are `F.gen i →₀ A`.
  Boundary operator `F.boundary (h : i + 1 = j)`.
* As `F.chain A : Cx`, degrees negated. `F.chainEq i (h : i + j = 0)`
  identifies the term in cohomological degree j with `F.gen i →₀ A`.

This file provides the additive adjunction with `A →+ B`. See elsewhere
for duality over fields.
-/

section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Betti

/-- A cochain complex functor in coefficients, represented degreewise. -/
structure Frame where
  cochain (A : Type) [AddCommGroup A] : Cx.{0}
  post {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    cochain A ⟶ₖ cochain B
  gen : ℤ → Type
  eval {A : Type} [AddCommGroup A] {i : ℤ} : (cochain A).E i ≃+ (gen i → A)
  eval_post {A B : Type} [AddCommGroup A] [AddCommGroup B] {i : ℤ} (f : A →+ B)
      (x : (cochain A).E i) (s : gen i) :
    eval ((post f).f i x) s = f (eval x s)

namespace Frame

attribute [simp] eval_post

/-! ## Category of frames -/

/-! ## Chains and the evaluation adjunction -/

/-! ## Boundary operator -/

/-! ## Pushforward on chains -/

/-! ## Chain complex, in cohomological indexing -/

/-! ## Evaluation pairing -/

/-! ## Positive indexing: cycles and their classes -/

/-! ## Evaluation descends to (co)homology -/

/-! ## Compatibility with coefficient maps -/

end Frame
end OAI.NumberTheory.Transcendence.Betti
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_Cx_Actions
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar actions on Cx and natural transformations

* `X.Scalar R`, `Cx.ScalarF R P` give module structures on complexes,
  respectively diagrams of complexes. They supply the instance on
  terms and cohomology. When constructing instances take care about
  definitional compatibility with the canonical ℤ-module when R=ℤ.
  The canonical instance `X.scalarInt` can be activated locally;
  `moduleH` is defeq-compatible for this instance. Avoid *assuming*
  an abstract `[X.Scalar ℤ]` (would create a diamond).
* `f.Linear R`, `f.Semilinear σ` each unfold to ∀ i r x, ... .
  Use `rw [h]` or `simp [h.map_smul, h.H_smul]`. Use `f.HLinear h i`
  for the induced linear map.
* `NatX P Q` for mixed-universe natural transformations.

-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

/-- Action of R on a complex. Equivalently an R-module complex. -/
class Scalar (X : Cx) (R : Type*) [Ring R] where
  [inst (i : ℤ) : Module R (X.E i)]
  d_smul {i j : ℤ} (h : i + 1 = j) (r : R) (x : X.E i) :
    X.d h (r • x) = r • X.d h x

attribute [implicit_reducible] Scalar.inst
attribute [instance low] Scalar.inst

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {i j : ℤ} {R S T : Type*} [Ring R] [Ring S] [Ring T]

@[implicit_reducible]
def scalarInt (X : Cx) : X.Scalar ℤ where
  d_smul _ _ _ := map_zsmul ..

attribute [local instance] scalarInt

end OAI.NumberTheory.Transcendence.Cx
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_Cx_Ops
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic constructions: products, single

* `X.prod Y`: use `prod.fst`, `prod.snd`, `prod.mk`, not `.1` or raw
  pairs. Thus `ext` + `simp` works on the projections.
  `prod.π₁` and `prod.π₂` are the corresponding cochain maps.
* `pi X`: likewise `pi.eval`, `pi.mk`.
* `single n A`: `A` concentrated in degree `n`. Use `single.val`
  (coordinate, defined any degree), `single.mk n` (in degree n).
  `single.lift` for mapping into, `single.desc` for mapping out.

Cohomology computed by `HEquiv` in each namespace (`prod`, `pi`,
`single`).
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {R S : Type*} [Ring R] [Ring S] {i j k : ℤ}

/-! ## Binary product -/

@[implicit_reducible] def prod (X : Cx) (Y : Cx) : Cx where
  E i := .of (X.E i × Y.E i)
  d h := (X.d h).prodMap (Y.d h)
  d_d _ _ x := Prod.ext (X.d_d _ _ x.1) (Y.d_d _ _ x.2)

/-! ## Products -/

variable {ι : Type*}

@[implicit_reducible] def pi (X : ι → Cx) : Cx where
  E i := .of (∀ a, (X a).E i)
  d h := AddMonoidHom.pi (fun a => ((X a).d h).comp (Pi.evalAddMonoidHom _ a))
  d_d _ _ _ := funext (fun _ => d_d ..)

/-! ## Single -/

/-- Support subgroup (all if p, zero otherwise). -/
@[implicit_reducible] def supported (p : Prop) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | ¬p → x = 0}
  zero_mem' := fun _ => rfl
  add_mem' hx hy hn := by rw [hx hn, hy hn, add_zero]
  neg_mem' hx hn := by rw [hx hn, neg_zero]

@[implicit_reducible] def supportedSubmodule (R : Type*) [Ring R]
    (p : Prop) (A : Type*) [AddCommGroup A] [Module R A] : Submodule R A where
  __ := supported p A
  smul_mem' _ _ hx hn := by rw [hx hn, smul_zero]

/-- A group in degree n. -/
@[implicit_reducible] def single (n : ℤ) (A : Type*) [AddCommGroup A] : Cx where
  E i := .of (supported (i = n) A)
  d _ := 0
  d_d _ _ _ := rfl

namespace single

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {n : ℤ}

instance instScalarOfModule [Module R A] : (single n A).Scalar R where
  inst i := inferInstanceAs (Module R (supportedSubmodule R (i=n) A))
  d_smul _ r _ := Subtype.ext (smul_zero (A := A) r).symm

end single

end OAI.NumberTheory.Transcendence.Cx
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_Simplicial_Shuffle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shuffle signs

`sh h f` is a sum over signed paths in an `a` by `b` rectangle,
testing each path by applying `f` to its two coordinate maps in Δ.
It's defined by recursion (prepend a step) rather than choosing
a type for paths.

We prove the boundary formula in functional form. For positive
dimensions it is `sh_boundary`; at dimension zero the shuffle
simplifies to a single term (`sh_zero_left`, `sh_zero_right`).
We also prove symmetry and associativity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.SC

open CategoryTheory SimplexCategory Simplicial Cx

variable {n a b c : ℕ}

namespace Sh

/-- Function underlying a map in Δ. -/
@[expose] def val (α : ⦋n⦌ ⟶ ⦋a⦌) : Fin (n+1) → Fin (a+1) :=
  α.toOrderHom

@[simp] lemma val_id (i : Fin (n+1)) : val (𝟙 _) i = i := rfl

@[simp] lemma val_comp (α : ⦋n⦌ ⟶ ⦋a⦌) (β : ⦋a⦌ ⟶ ⦋b⦌) (i : Fin (n+1)) :
    val (α ≫ β) i = val β (val α i) := rfl

@[simp] lemma val_δ (j : Fin (n+2)) (i : Fin (n+1)) :
    val (δ j) i = j.succAbove i := rfl

end Sh

open _root_.OAI.NumberTheory.Transcendence.SC.Sh

@[expose] def collapse (n : ℕ) : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0

@[simp]
lemma comp_collapse (α : ⦋n⦌ ⟶ ⦋a⦌) : α ≫ collapse a = collapse n :=
  Subsingleton.elim _ _

@[simp]
lemma Sh.val_collapse (i : Fin (n+1)) : val (collapse n) i = 0 :=
  by rfl

variable {G : Type*} [AddCommGroup G]

/-- Induction on a split `a+b=n`. -/
@[elab_as_elim]
lemma Sh.induction {P : ∀ a b n : ℕ, a+b=n → Prop}
    (left : ∀ b, P 0 b b (Nat.zero_add b))
    (right : ∀ a, P a 0 a rfl)
    (step : ∀ (a b n : ℕ) (h : (a+1)+(b+1)=n+1),
      P a (b+1) n (by omega) → P (a+1) b n (by omega) → P (a+1) (b+1) (n+1) h)
    (a b n : ℕ) (h : a+b=n) :
    P a b n h := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    apply left
  | succ n ih =>
    cases a with
    | zero => obtain rfl : b = n+1 := by omega
              apply left
    | succ a =>
      cases b with
      | zero => obtain rfl : a = n := by omega
                apply right
      | succ b => exact step a b n h (ih _ _ (by omega)) (ih _ _ (by omega))

section Cut

/-- Front `a`-face for a cut at `a`. -/
@[expose] def front (h : a+b=n) : ⦋a⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => h⟩

/-- Back `b`-face for a cut at `a`. -/
@[expose] def back (h : a+b=n) : ⦋b⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨a + i.val, by omega⟩, fun _ _ h => Nat.add_le_add_left h _⟩

end Cut

end OAI.NumberTheory.Transcendence.SC
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Cell_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cell complexes

Here a `Cell C` is a formal finite complex of objects of a category
`C`. These formal complexes are our basic objects for many constructions:
* Cohomology (of varieties, pairs, etc.) and period comparisons by
  means of diagram-level zigzags;
* The category of geometric motives, essentially a localization on
  these formal complexes.

Concretely this is a strictly finite complex in the additive envelope of
`C`. For ease of use we keep a single index type and a degree function;
Mathlib's `Mat_` or similar constructions degree-by-degree tend to introduce
dependent types. Also this permits finite data (algorithmic use).

Grading convention: `deg` is the **chain** degree, so that a single
`X` in degree one corresponds in cohomological conventions to
the complex concentrated in degree −1, or `X[1]`. Consequently in
**cochains** `A.coh P`, the total (cohomological) degree is
`A.deg i + (internal degree)`. Total differential convention:
horizontal = cell direction (pull back by matrix entries),
vertical sign `(-1)^(A.deg i)`.

API:
* Notation `X ⟶ℤ Y` = `FreeAbelianGroup (X ⟶ Y)`, generators
  `FreeAbelianGroup.of`; `ZArrow.comp` for composition. No
  preadditive structure on `C` needed.
* `Cell C` is a preadditive category. Objects `A : Cell C`, matrix
  maps `f : A ⟶ B`; entries `f.f i j : A.X i ⟶ℤ B.X j`.
  `Cell.comp_f` expands a composite.
* `A.coh P` is a `Cx` for a presheaf complex `P : Cᵒᵖ ⥤ Cx`;
  use syntax `x : (A.coh P).E n` for cochains consistently
  (rather than definitionally equal `A.Cochain P n` syntax).
  Term `x.val i q` in degree `q` of `P(A.X i)`, zero unless
  `A.deg i + q = n` (`x.supp i q h`). Expand the differential
  with `Cell.val_d` (auto (q-1)) or `Cell.val_d'`.
* `Cell.pull P f : B.coh P ⟶ A.coh P`; `Cell.val_pull` to expand.

Tip: spell out the universes of `Cx` explicitly while proving
theorems if `simp` unexpectedly doesn't simplify, due to universe
metavariables.
-/

section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

universe v u w
variable {C : Type u} [Category.{v} C]

/-- Formal integral sums of arrows. -/
scoped notation:10 X:10 " ⟶ℤ " Y:11 => FreeAbelianGroup (X ⟶ Y)

open Opposite

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_Betti_Path
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path evaluation and first cohomology

`pathEval p c` evaluates a one-cochain at the singular simplex attached
to a path from its source to its target; `loopValue` pairs loops with
cohomology. We identify H¹ on path-connected spaces with additive
homomorphisms on the fundamental group via this pairing.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X}
  {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {R : Type} [Ring R]

open scoped unitInterval

lemma contractible_interval : ContractibleSpace I :=
  (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩

attribute [local instance] contractible_interval

/-! ### Loops -/

/-! ### Identification with fundamental group characters -/

end OAI.NumberTheory.Transcendence.Betti
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_Affine_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine algebraic sets in a fixed ambient field: definitions

This file houses definitions about affine algebraic sets with complex coordinates and fields
of definition inside ℂ, in particular for affine algebraic groups.

* A `Preaffine` space `X` is a set equipped with a subalgebra of functions `X → ℂ`, the
  **regular** functions. Affine spaces, invertible matrices, affine varieties in these, and
  even arbitrary subsets of these, are preaffine. On a subset we always give functions
  restricting from the ambient, even for non-closed subsets (unless the subset appears
  via a separate type, e.g. `GL`). This is not a quasi-affine space convention.
* An `Affine` space is one of the form "complex points of an affine variety of finite type".
  Specifically, its regular functions form a finitely generated ℂ-algebra; the space consists
  exactly of all ℂ-points of this algebra, its coordinate ring. This concrete model works
  directly with matrices, subspaces, products and subsets.
* `Regular f`: morphism, i.e. preserves regular functions by pullback.
* `ZClosed s`, `zClosure s`, etc.: Zariski topology via the regular functions.
  Explicit topology argument, no global instance.
* We usually work inside a space (like `GL`) equipped with a ℚ-form. We encode this via
  `HasSigma`, an action of the automorphism group of ℂ, and `RationalFrame`, a predicate
  asserting that the coordinate ring has generators over ℚ (equivariant functions).
  These live on the ambient space and not on subsets. Given `K` a field with embedding in ℂ,
  we have `DefinedOver K s`, i.e. stable under automorphisms over `K`,
  `zClosureOver K s`: closure including such conjugates, and
  `rcoords K s`, the coordinate ring over `K` (functions equivariant for automorphisms over `K`).
  By descent these agree with the concrete descriptions via polynomial equations over `K`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Matrix

/-! ## Preaffine spaces -/

/-! ## Standard preaffine structures -/

/-! ## Zariski topology and dimension -/

/-! ## Fields of definition -/

/-- Field automorphisms of ℂ. -/
abbrev GalC := ℂ ≃+* ℂ

/-- Action of field automorphisms. -/
class HasSigma (X : Type) where
  /-- The action. -/
  twist : GalC → X → X
  twist_refl (x : X) : twist (.refl _) x = x
  twist_trans (σ τ : GalC) (x : X) : twist (σ.trans τ) x = twist τ (twist σ x)

export HasSigma (twist twist_refl twist_trans)

instance instHasSigmaComplex : HasSigma ℂ where
  twist σ x := σ x
  twist_refl _ := rfl
  twist_trans _ _ _ := rfl

instance instHasSigmaProd {X Y : Type} [HasSigma X] [HasSigma Y] : HasSigma (X × Y) where
  twist σ p := (twist σ p.1, twist σ p.2)
  twist_refl _ := Prod.ext (twist_refl _) (twist_refl _)
  twist_trans _ _ _ := Prod.ext (twist_trans _ _ _) (twist_trans _ _ _)

instance instHasSigmaForall {ι : Type} {X : ι → Type} [∀ i, HasSigma (X i)] : HasSigma (∀ i, X i) where
  twist σ x i := twist σ (x i)
  twist_refl _ := funext fun _ => twist_refl _
  twist_trans _ _ _ := funext fun _ => twist_trans _ _ _

instance instHasSigmaMatrix {m n X : Type} [HasSigma X] : HasSigma (Matrix m n X) :=
  inferInstanceAs (HasSigma (m → n → X))

instance instHasSigmaUnitsComplex : HasSigma ℂˣ where
  twist σ u := Units.map σ.toRingHom.toMonoidHom u
  twist_refl _ := Units.ext rfl
  twist_trans _ _ _ := Units.ext rfl

instance instHasSigmaGeneralLinearGroupComplex {n : Type} [Fintype n] [DecidableEq n] : HasSigma (GL n ℂ) where
  twist σ g := GeneralLinearGroup.map σ.toRingHom g
  twist_refl _ := Units.ext rfl
  twist_trans _ _ _ := Units.ext rfl

/-- An automorphism fixes K pointwise (under a given embedding). -/
def Fixes (σ : GalC) (K : Type) [Field K] [Algebra K ℂ] : Prop :=
  ∀ x : K, σ (algebraMap K ℂ x) = algebraMap K ℂ x

end OAI.NumberTheory.Transcendence.Groups
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_Affine_Twist
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois action on ambient spaces

Elementary lemmas on automorphisms of ℂ acting on spaces, and on sets and
points defined over a given field inside ℂ. Recall that these definitions
make sense even on spaces without any geometric structure. Later files
deal with the relationship to polynomial equations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Matrix

variable {X Y Z : Type} [HasSigma X] [HasSigma Y] [HasSigma Z]

/-! ## Actions -/

@[simp] theorem twist_refl_apply (x : X) : twist (.refl _) x = x :=
  twist_refl x

@[simp] theorem twist_symm_twist (σ : GalC) (x : X) :
    twist σ.symm (twist σ x) = x := by
  rw [← twist_trans, RingEquiv.self_trans_symm, twist_refl]

@[simp] theorem twist_twist_symm (σ : GalC) (x : X) :
    twist σ (twist σ.symm x) = x := by
  rw [← twist_trans, RingEquiv.symm_trans_self, twist_refl]

/-! ## Algebraic operations -/

/-- The action preserves addition. -/
class TwistAdd (X : Type) [HasSigma X] [Add X] : Prop where
  twist_add : ∀ (σ : GalC) (x y : X), twist σ (x + y) = twist σ x + twist σ y

/-- The action preserves multiplication. -/
@[to_additive existing]
class TwistMul (X : Type) [HasSigma X] [Mul X] : Prop where
  twist_mul : ∀ (σ : GalC) (x y : X), twist σ (x * y) = twist σ x * twist σ y

export TwistMul (twist_mul)
export TwistAdd (twist_add)

attribute [simp] twist_mul twist_add

/-! ## Fixing a field -/

/-! ## Change of field -/

/-! ## Sets -/

/-! ## Points -/

/-! ## Functions -/

end OAI.NumberTheory.Transcendence.Groups
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Injective Surjective)

/-- A framed comparison system. The Betti realization is `n → ℚ`, the de Rham realization
`n → K`, and their complexifications identified by `P`. Also, one has extra operators
`T i` on the complex Betti realization. -/
@[ext]
structure RSys (K : IntermediateField ℚ ℂ) (I : Type*) (n : Type)
    [DecidableEq n] [Fintype n] where
  /-- Comparison (Betti to de Rham). -/
  P : GL n ℂ
  /-- Operators. -/
  T : I → GL n ℂ

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m)

/-! ## Morphisms, subobjects, subquotients -/

/-! ## Tensor operations -/

variable (K I n) in
/-- Trivial system. -/
@[simps]
def trivialSys : RSys K I n where
  P := 1
  T _ := 1

variable (K I) in
/-- Unit system. -/
@[simps]
def unit : RSys K I Unit where
  P := 1
  T _ := 1

/-! ## Other operations -/

/-! ## Predicates on systems -/

/-! ## Groups, torsors -/

/-- Index type for generators. -/
abbrev Gen (K : IntermediateField ℚ ℂ) (I : Type*) :=
  I ⊕ {σ : GalC // Fixes σ K}

end RSys

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_Hodge_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mixed Hodge structures; compatibility with comparison systems

We work with rational mixed Hodge structures in coordinates. The rational vector space is
`n → ℚ` and its complexification is `n → ℂ` (column vectors). We specify the weight
filtration by complex subspaces defined over ℚ (equivalently, base-changed from ℚ; general
linear descent). For the abstract definition of opposition and Deligne pieces, see
`Groups.Hodge.OpposedDefs`.

We define the torus action via the Deligne splitting. Our sign convention is
`z₁^p z₂^q` on bidegree `(p,q)`; in particular `z₁⁻¹ z₂⁻¹` for Tate(1).
Using the negatives instead just precomposes the torus parameterization by inversion and
does not change the image. The Mumford–Tate group here is given by the smallest rational
algebraic subgroup containing this action. Its tensor characterization is separate.

`RSys.HasMHS` expresses compatibility: the operators in designated slots are the Hodge
torus, and the Hodge filtration in de Rham coordinates is defined over the coefficient
field. In particular, on the Betti side, this says that the data of a rational mixed Hodge
structure can be read off from the operators; in the API one need not keep the mixed Hodge
structure as separate data. Other conditions (e.g. that the weight filtration gives
subobjects) can be imposed separately.

This file gives definitions; see later files for theory (Deligne splitting, tensor
compatibility, strictness, etc.).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-- Complex points of the bigrading torus. -/
abbrev HT := ℂˣ × ℂˣ

/-! ## The Hodge torus and Mumford–Tate group -/

/-! ## Systems and mixed Hodge structures -/

end OAI.NumberTheory.Transcendence.Groups
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_TateDefs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twists by lines

For a comparison system `X` and any system `t` on a line (index type `Unit`):

* `X.lineTwist t`: tensor product, indexed just like `X`.
* `t.linePow a`: integer tensor power.
* `X.tateTwist t a` = `X.lineTwist (t.linePow a)`; to use with Tate line.

Includes compatibility with morphisms, subobjects, subquotients and tensor operations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

section matrix

variable {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]

/-- One-by-one invertible matrices are units. -/
def gl1 : GL Unit R ≃* Rˣ :=
  Units.mapEquiv Matrix.uniqueRingEquiv.toMulEquiv

lemma gl1_val (g : GL Unit R) : (gl1 g).val = g.val () () := rfl

@[simp] lemma gl1_smul (a : Rˣ) (g : GL Unit R) :
    gl1 (a • g) = a * gl1 g := Units.ext rfl

@[simp] lemma gl1_scalar (a : Rˣ) : gl1 (GeneralLinearGroup.scalar Unit a) = a :=
  Units.ext (Matrix.diagonal_apply_eq (fun _ => a.val) ())

end matrix

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Lefschetz_Space
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Families of topological spaces

This file provides a lightweight wrapper `SpaceOver` for spaces over
a topological base and their total space (`forget`), restriction
(`onSet`), fibre (`fiber`), and pullback (`probe`). These are used to
express results like monodromy for families of diagrams. -/
section

open CategoryTheory Topology

namespace OAI.NumberTheory.Transcendence.Betti

/-- A space over the topological base `B`. -/
structure SpaceOver (B : Type) [TopologicalSpace B] where
  X : Type
  [inst : TopologicalSpace X]
  π : C(X, B)

namespace SpaceOver

attribute [instance] inst

variable {B S T U : Type} [TopologicalSpace B] [TopologicalSpace S]
    [TopologicalSpace T] [TopologicalSpace U]
    {Y Z W : SpaceOver B}

structure Hom (Y Z : SpaceOver B) where
  hom : C(Y.X, Z.X)
  «over» (y : Y.X) : Z.π (hom y) = Y.π y

attribute [simp] Hom.over

instance instCategory : Category (SpaceOver B) where
  Hom := Hom
  id Y := ⟨ContinuousMap.id Y.X, fun _ ↦ rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun _ ↦ (g.over _).trans (f.over _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] lemma Hom.ext {f g : Y ⟶ Z} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

@[simp] lemma id_hom : (𝟙 Y : Y ⟶ Y).hom = ContinuousMap.id _ := rfl

@[simp] lemma comp_hom (f : Y ⟶ Z) (g : Z ⟶ W) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-! ## Functors -/

/-! ## Transformations -/

/-! ## Change of base and constant family -/

end SpaceOver
end OAI.NumberTheory.Transcendence.Betti
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Route
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrices routing blocks

`route f A` applies `A i` to block `i` and sends the result into
block `f i`. This generalizes `blockDiagonal`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker

variable {m n p q ι κ τ R S : Type*}

def blockAt (A : Matrix (m × κ) (n × ι) R) (j : κ) (i : ι) : Matrix m n R :=
  A.submatrix (fun x => (x, j)) fun y => (y, i)

@[simp] theorem blockAt_apply (A : Matrix (m × κ) (n × ι) R) (j i x y) :
    blockAt A j i x y = A (x,j) (y,i) := rfl

theorem block_ext {A B : Matrix (m × κ) (n × ι) R}
    (h : ∀ j i, blockAt A j i = blockAt B j i) : A = B := by
  ext ⟨x, j⟩ ⟨y, i⟩
  exact congrFun (congrFun (h j i) x) y

theorem blockAt_mul [Fintype n] [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix (m × κ) (n × ι) R) (B : Matrix (n × ι) (p × τ) R) (j l) :
    blockAt (A * B) j l = ∑ i, blockAt A j i * blockAt B i l := by
  ext x y
  simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]

section Def

variable [Zero R] [DecidableEq κ] (f : ι → κ) (A : ι → Matrix m n R)

def route : Matrix (m × κ) (n × ι) R :=
  .of fun a b => if a.2 = f b.2 then A b.2 a.1 b.1 else 0

theorem route_apply (a b) :
    route f A a b = if a.2 = f b.2 then A b.2 a.1 b.1 else 0 := rfl

theorem blockAt_route (j i) :
    blockAt (route f A) j i = if j = f i then A i else 0 := by
  ext
  rw [blockAt_apply, route_apply]
  split_ifs <;> rfl

theorem route_id (B : κ → Matrix m n R) : route id B = blockDiagonal B := by
  ext ⟨x,j⟩ ⟨y,i⟩
  simp [route_apply, blockDiagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

theorem route_one [One R] [DecidableEq m] :
    route id (fun _ : κ => (1 : Matrix m m R)) = 1 := by
  rw [route_id]
  exact blockDiagonal_one

end Def

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- Nonempty, lexicographically smaller than each proper nonempty suffix. -/
def Lyndon (w : List Bool) : Prop :=
  w ≠ [] ∧ ∀ v, v ≠ [] → v ≠ w → v <:+ w → w < v

/-- Lyndon words with at least two threes. -/
abbrev Multi := {w : List Bool // Lyndon w ∧ 2 ≤ w.count false}

/-- The family S in `thm:mzv-generators`. -/
def genS : ℕ ⊕ Multi → ℂ
  | .inl n => riemannZeta (2 * n + 3)
  | .inr w => hoffman w.1

/-- π² together with S. -/
def generators : Option (ℕ ⊕ Multi) → ℂ
  | none => (Real.pi : ℂ) ^ 2
  | some j => genS j

def generatorsWeight : Option (ℕ ⊕ Multi) → ℕ
  | none => 2
  | some (.inl n) => 2 * n + 3
  | some (.inr w) => weight w.1

variable (E : Type*) [Field E] [Algebra E ℂ]

def FreeGeneratorsOver : Prop :=
  AlgebraicIndependent E generators ∧
  mzvAlgebra E = Algebra.adjoin E (Set.range generators) ∧
  ∀ n, mzvSpace E n =
    Submodule.span E
      ((fun d : Option (ℕ ⊕ Multi) →₀ ℕ => d.prod (fun i k => generators i ^ k)) ''
        {d | d.sum (fun i k => generatorsWeight i * k) = n})

/-! ## Targets -/

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_KZ
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- The regularized limit at 1 (from the left). -/
def RegAt (f : ℝ → ℂ) (z : ℂ) : Prop :=
  ∃ p : Polynomial ℂ, p.eval 0 = z ∧
    Tendsto (fun t => f t - p.eval (Real.log (1 - t) : ℂ)) (𝓝[<] 1) (𝓝 0)

def dual (w : List Bool) : List Bool := w.reverse.map Bool.not

/-- Symbol of an index (entries are positive). -/
def code (s : List ℕ) : List Bool :=
  s.reverse.flatMap (fun k => List.replicate (k - 1) false ++ [true])

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Actor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

open OAI.NumberTheory.Transcendence.Curves

/-- Period of a positive loop. -/
def period : ℂ := 2 * Real.pi * Complex.I

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Actor_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

open Curves Function

/-- Graph of a partial specialization. -/
structure Graph where
  edge : ℂ → ℂ → Prop
  rat (q : ℚ) : edge q q
  add {a a' b b'} : edge a a' → edge b b' → edge (a+b) (a'+b')
  mul {a a' b b'} : edge a a' → edge b b' → edge (a*b) (a'*b')
  eq_zero {b} : edge 0 b → b = 0

namespace Graph

variable (g : Graph) {a a' b b' : ℂ}

theorem zero : g.edge 0 0 := by simpa using g.rat 0
theorem one : g.edge 1 1 := by simpa using g.rat 1

theorem neg (h : g.edge a a') : g.edge (-a) (-a') := by
  simpa using g.mul (g.rat (-1)) h

/-- Close under fractions with nonzero specialized denominator. -/
def frac : Graph where
  edge x y := ∃ a b, g.edge a b ∧ b ≠ 0 ∧ g.edge (a*x) (b*y)
  rat q := ⟨1, 1, g.one, one_ne_zero, by simpa using g.rat q⟩
  eq_zero := by
    rintro y ⟨a, b, _, hb, h⟩
    rw [mul_zero] at h
    exact (mul_eq_zero.mp (g.eq_zero h)).resolve_left hb
  mul := by
    rintro x y z w ⟨a, b, h, hb, h'⟩ ⟨c, d, k, hd, k'⟩
    refine ⟨_, _, g.mul h k, mul_ne_zero hb hd, ?_⟩
    first | (convert g.mul h' k' using 1 <;> first | (with_reducible_and_instances rfl) | ring) | exact (le_of_eq (by ring)).trans ((g.mul h' k').trans (le_of_eq (by ring)))
  add := by
    rintro x y z w ⟨a, b, h, hb, h'⟩ ⟨c, d, k, hd, k'⟩
    refine ⟨_, _, g.mul h k, mul_ne_zero hb hd, ?_⟩
    first | (convert g.add (g.mul h' k) (g.mul h k') using 1 <;> first | (with_reducible_and_instances rfl) | ring) | exact (le_of_eq (by ring)).trans ((g.add (g.mul h' k) (g.mul h k')).trans (le_of_eq (by ring)))

open scoped ComplexConjugate

def starGraph : Graph where
  edge x y := conj x = y
  rat _ := by simp
  add h k := by simp [h, k]
  mul h k := by simp [h, k]
  eq_zero h := by simpa using h.symm

/-- Conjugate then specialize. -/
def preStar : Graph where
  edge x y := g.edge (conj x) y
  rat q := by simpa using g.rat q
  add h k := by simpa using g.add h k
  mul h k := by simpa using g.mul h k
  eq_zero h := g.eq_zero (by simpa using h)

def Conjugates : Prop := ∀ a, g.edge a (conj a)

open Filter in
/-- Eventual part of a sequence of graphs. -/
def eventual (G : ℕ → Graph) : Graph where
  edge x y := ∀ᶠ n in atTop, (G n).edge x y
  rat q := Eventually.of_forall fun n => (G n).rat q
  add h k := (h.and k).mono fun n e => (G n).add e.1 e.2
  mul h k := (h.and k).mono fun n e => (G n).mul e.1 e.2
  eq_zero h := let ⟨n, e⟩ := h.exists; (G n).eq_zero e

/-- Subring of pairs. -/
def pairs : Subring (ℂ × ℂ) where
  carrier := {p | g.edge p.1 p.2}
  zero_mem' := g.zero
  one_mem' := g.one
  add_mem' := g.add
  mul_mem' := g.mul
  neg_mem' := g.neg

def first : g.pairs →+* ℂ :=
  (RingHom.fst ℂ ℂ).comp g.pairs.subtype

def second : g.pairs →+* ℂ :=
  (RingHom.snd ℂ ℂ).comp g.pairs.subtype

end Graph

/-! ## Transfer calculation -/

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Cell_Map
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applying functors to cells

* `ZArrow.mapZ`.
* `A.map F`, `Cell.mapMap F f`, `A.mapTrans τ`, `A.mapCompIso F G`.
* `mapSingleIso`, `mapConeIso`, `mapPairIso`, `mapShiftIso`.

Also API `Cell.Hom.Spot` asserting a matrix has given `ij`
entry, isolated in both row and column. This composes and is
preserved by many operations. Handy for coherence checks: reduce
to comparing entries by `ext`, then compute composite `Spot`s
and use `.compare`, `.post`, `.pre`. See e.g. `mapTrans_naturality`.

Tip: when composing spot facts, give the morphism and index
explicitly in the `*_spot` facts (so elaboration doesn't try
inferring a morphism from reduced entries). For coherence
related to map composition, consider
`attribute [local implicit_reducible] CategoryTheory.Functor.comp CategoryTheory.Functor.id`
`attribute [local simp] Cell.functor_comp_obj Cell.functor_id_obj`.
-/

section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence

universe v u v' u' v'' u''
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]


/-- Version of `Functor.comp_obj` for dsimp, to use with
`attribute [local implicit_reducible] CategoryTheory.Functor.comp`. -/
lemma Cell.functor_comp_obj (F : C ⥤ D) (G : D ⥤ E) (X : C) :
    (F ⋙ G).obj X = G.obj (F.obj X) := rfl
lemma Cell.functor_id_obj (X : C) : (𝟭 C).obj X = X := rfl
attribute [local simp] Cell.functor_comp_obj Cell.functor_id_obj

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Cell_CohNat
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Naturality of cell cochains, and scalars

* `A.cohNat (α : NatX P Q)` the induced map `A.coh P ⟶ₖ A.coh Q`.
  `A.cohTrans` categorical spelling (same universe).
* `A.cohMapIso F Q : (A.map F).coh Q ≅ A.coh (F.op ⋙ Q)`.
* `A.cohAlong F (α : NatX P (F.op ⋙ Q))` the map
  `A.coh P ⟶ₖ (A.map F).coh Q`.
* Scalar action instance `[ScalarF R P] → (A.coh P).Scalar R`.
-/

section
noncomputable section
open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence

attribute [local simp] Cell.functor_comp_obj

universe v u v' u' v'' u'' w z t
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]
variable {P : Cᵒᵖ ⥤ Cx.{w}} {Q : Cᵒᵖ ⥤ Cx.{z}} {n : ℤ}

lemma Cell.functor_op_obj_op (F : C ⥤ D) (X : C) :
    F.op.obj (op X) = op (F.obj X) := rfl

attribute [local simp] Cell.functor_op_obj_op

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Cell_CohOps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cohomology of cells: singleton, shift and cone

With our totalization conventions, shifting a cell by `s` simply
reindexes cochains (with sign on d, but **no** sign in the formula of
the isomorphism). The cochains on a cone are the fiber, again no
sign. On cohomology the boundary of `coneLES` is **minus** projection
pullback; this agrees with `Cx.fiber.δ`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite
universe v u w z

/-! ### Some iso API for Cx -/

namespace Cx
variable {X Y : Cx.{u}} {i : ℤ}


/-- An iso of complexes from degreewise equivalences; both maps
definitionally those of the given equivalences. -/
@[simps! hom_f_apply inv_f_apply]
def isoOfEquiv (e : ∀ i, X.E i ≃+ Y.E i)
    (h : ∀ {i j} (w : i+1=j) x, Y.d w (e i x) = e j (X.d w x)) : X ≅ Y where
  hom := ⟨fun i => (e i).toAddMonoidHom, h⟩
  inv := ⟨fun i => (e i).symm.toAddMonoidHom, by
    intro i j w x
    change X.d w ((e i).symm x) = (e j).symm _
    apply (e j).injective
    rw [← h, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]⟩
  hom_inv_id := Hom.ext fun i _ => (e i).symm_apply_apply _
  inv_hom_id := Hom.ext fun i _ => (e i).apply_symm_apply _

end Cx

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Action
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {Γ : Type*}
  [Group Γ]
  [TopologicalSpace Γ]
variable {m n d e : ℕ} {s t : Γ}

variable {R : Type*} [CommRing R]

section filtration

/-- Specifies the words tested and a notion of weight. -/
structure Probe where
  sees : List Bool → Prop
  factor {u v} : sees (u ++ v) → sees u ∧ sees v
  rank : List Bool → ℕ
  rank_add (u v) : rank (u ++ v) = rank u + rank v

end filtration

section commutator

/-- Group commutator, in the orientation used here. -/
def comm (s t : Γ) : Γ := (s*t)/(t*s)

end commutator

end Actor

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_PolylogCoeff
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An elementary three-letter polylogarithm, via series

Preparations for the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719. We will only need
confluence for certain words and give a direct proof with series.

Our polylogarithms are functions of a parameter t, with the three
letters corresponding to poles at 0, 1 and 1/t (the third letter
comes in many colors for combinatorial purposes). We use the power
series in the **endpoint** variable; here we give definitions,
bounds and continuity, including the asymptotic needed when the last
two poles merge. The differential formula comes later.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

/-! ## Index encoding -/

variable {s : List ℕ}

@[simp] theorem code_nil : code [] = [] := rfl

namespace Confluence

/-! ## Alphabet -/

inductive Letter
  | X
  | Y
  | Z (i : ℕ)
deriving DecidableEq

open Letter

abbrev W := List Letter

def merge : Letter → Bool
  | X => false
  | _ => true

def pureLetter : Bool → Letter
  | false => X
  | true => Y

def aux : Bool → Letter
  | false => X
  | true => Z 0

@[simp] theorem merge_aux (b : Bool) : merge (aux b) = b := by cases b <;> rfl
@[simp] theorem merge_false (a : Letter) : merge a = false ↔ a = X := by
  cases a <;> simp [merge]

def EndOK (w : W) : Prop := w.getLast? ≠ some X

structure Legal (w : W) : Prop where
  ok : EndOK w
  first : w.head? ≠ some Y

/-- The first run (until X) has no Y. -/
def Safe : W → Prop
  | [] => True
  | X :: _ => True
  | Y :: _ => False
  | Z _ :: w => Safe w

def IsPure (w : W) : Prop := ∀ i, Z i ∉ w

variable {w : W} {a : Letter} {v : List Bool}

@[simp] theorem legal_nil : Legal [] := ⟨by simp [EndOK], by simp⟩

/-! ## Coefficients -/

open Finset

/-- Inverse pole (only for nonzero pole). -/
def r (a : Letter) (t : ℝ) : ℝ := if a = Y then 1 else t

def f (t : ℝ) : W → ℕ → ℝ
  | [] => fun n => if n = 0 then 1 else 0
  | a :: w => fun n =>
      if a = X then f t w n / n
      else -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) / n

@[simp] theorem f_nil (t : ℝ) (n : ℕ) : f t [] n = if n = 0 then 1 else 0 := rfl

@[simp] theorem f_X (t : ℝ) (w : W) (n : ℕ) :
    f t (X :: w) n = f t w n / n := rfl

@[simp] theorem f_zero (t : ℝ) (w : W) : f t w 0 = if w = [] then 1 else 0 := by
  cases w <;> rw [f] <;> simp

/-! ## Bounds -/

variable {t : ℝ} {n : ℕ}

/-- A convenient majorant, the inverse square root shape being preserved by averaging. -/
def major (d n : ℕ) : ℝ := (4:ℝ)^d / Real.sqrt (n + 1)

/-! ## Convergence -/

open Filter Topology

/-- A is a compact parameter interval bound, which can extend to 1 for
words not beginning with a nonzero pole letter. -/
def Usable (w : W) (A : ℝ) : Prop :=
  A ∈ Set.Ico (0:ℝ) 1 ∨ (A = 1 ∧ w.head?.getD X = X)

/-- Three-letter polylogarithm (for legal w and usable parameter t). -/
def G (w : W) (t : ℝ) : ℝ := ∑' n, f t w n

@[simp] theorem G_nil (t : ℝ) : G [] t = 1 := by simp [G]

variable {A : ℝ}

/-! ## Merger at 1 -/

def merged (w : W) : W := (w.map merge).map aux

@[simp] theorem merged_nil : merged [] = [] := rfl

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Deletion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- Integral polynomials in the letters (we don't need multiplication). -/
abbrev Poly := W →₀ ℤ

def word (w : W) : Poly := Finsupp.single w 1

@[simp] theorem word_apply (v w : W) : word v w = if v = w then 1 else 0 :=
  Finsupp.single_apply

variable {P Q : Poly} {w : W} {a b l : Letter}

section
variable {M : Type*} [AddCommGroup M]

/-- Linear extension. -/
def extend (f : W → M) : Poly →+ M := (Finsupp.linearCombination ℤ f).toAddMonoidHom

@[simp] theorem extend_word (f : W → M) (w : W) : extend f (word w) = f w := by
  simp [extend, word]

end

/-- Polynomial supported on the indicated words. -/
def On (p : W → Prop) (P : Poly) : Prop := ∀ ⦃w⦄, P w ≠ 0 → p w

namespace On

variable {p q : W → Prop}

@[elab_as_elim] theorem induct (h : On p P)
    {motive : Poly → Prop}
    (zero : motive 0)
    (word : ∀ w, p w → motive (word w))
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (neg : ∀ P, motive P → motive (-P)) : motive P := by
  let H : AddSubgroup Poly :=
    ⟨⟨⟨{P | motive P}, add _ _⟩, zero⟩, neg _⟩
  change P ∈ H
  rw [← P.sum_single, Finsupp.sum]
  refine H.sum_mem fun w hw => ?_
  replace hw := word w (h (Finsupp.mem_support_iff.mp hw))
  simpa [Confluence.word] using H.zsmul_mem (show Confluence.word w ∈ H from hw) (P w)

end On

@[elab_as_elim] theorem poly_induction {motive : Poly → Prop}
    (zero : motive 0) (word : ∀ w, motive (word w))
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (neg : ∀ P, motive P → motive (-P))
    (P : Poly) : motive P :=
  (show On (fun _ => True) P from fun _ _ => trivial).induct zero (fun w _ => word w) add neg

def cons (a : Letter) := extend (fun w => word (a :: w))

@[simp] theorem cons_word (a : Letter) (w : W) : cons a (word w) = word (a :: w) :=
  extend_word ..

/-! ## Deletion -/

abbrev Weight := Letter → Letter → ℤ

def head (w : W) : Letter := w.head?.getD X

@[simp] theorem head_nil : head [] = X := rfl
@[simp] theorem head_cons (a : Letter) (w : W) : head (a :: w) = a := rfl

def delAux (p : Weight) : W → Letter → Poly
  | [] => fun _ => 0
  | a :: w => fun l =>
      cons a (delAux p w a) + (p a l - p a (head w)) • word w

/-- Delete a letter a with coefficient p(a,left) − p(a,right),
where the left boundary is l, right boundary X. -/
def del (p : Weight) (l : Letter) : Poly →+ Poly :=
  extend fun w => delAux p w l

variable {p q : Weight}

@[simp] theorem del_nil (p : Weight) (l : Letter) : del p l (word []) = 0 := by
  rw [del, extend_word]; rfl

def prev (l : Letter) (u : W) : Letter := u.getLast?.getD l

@[simp] theorem prev_nil : prev l [] = l := rfl
@[simp] theorem prev_cons : prev l (a :: w) = prev a w := by
  cases w <;> simp [prev]
  rw [List.getLast?_eq_some_getLast (by simp)]
  rfl

def Cut (p : Weight) (l : Letter) (w w' : W) : Prop :=
  ∃ u a v, w = u ++ a :: v ∧ w' = u ++ v ∧ p a (prev l u) ≠ p a (head v)

/-! ## Pure projection -/

open scoped Classical in
def proj : Poly →+ Poly :=
  extend fun w => if IsPure w then word w else 0

def Base (a : Letter) : Prop := a = X ∨ a = Y

/-- Unordered pair kernel. -/
def pair (a b : Letter) : Weight :=
  fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

abbrev D (a b : Letter) : Poly →+ Poly := del (pair a b) Y

/-! ## Local second derivative and commutation -/

/-- Corner scalar in the second derivative. -/
def corner (p q : Weight) (l a b : Letter) : ℤ :=
  (q a l - q a b) * (p b l - p b a)

/-! ## Kernel

Fix an axis label (X or Y in applications). The kernel imposes that the
projection is even, and likewise after any succession of deletions using
pairs through the axis. -/

def level (a : Letter) : ℕ → AddSubgroup Poly
  | 0 => ⊤
  | n+1 =>
    let G := level a n
    { carrier := {P | Even (proj P) ∧ ∀ b, b ≠ a → D a b P ∈ G}
      zero_mem' := ⟨by simp, fun b _ => by rw [map_zero]; exact G.zero_mem⟩
      add_mem' := by
        rintro _ _ ⟨hp,h⟩ ⟨hq,g⟩
        exact ⟨by rw [map_add]; exact hp.add hq,
          fun b ne => by rw [map_add]; exact G.add_mem (h b ne) (g b ne)⟩
      neg_mem' := by
        rintro _ ⟨hp,h⟩
        exact ⟨by rw [map_neg]; exact hp.neg,
          fun b ne => by rw [map_neg]; exact G.neg_mem (h b ne)⟩ }

/-- Test to all orders. -/
def kernel (a : Letter) : AddSubgroup Poly := ⨅ n, level a n

variable {n : ℕ}

/-! ## Doubling

Insert X before each letter. We verify that the kernel test survives
doubling (on legal inputs). The local congruence is Hirose's Lemma 10
[cf. (4.2)], here derived by a corner computation.
-/

def twice : W → W
  | [] => []
  | a :: w => X :: a :: twice w

@[simp] theorem length_twice (w : W) : (twice w).length = 2 * w.length := by
  induction w <;> simp [twice, *, Nat.mul_add]

@[simp] theorem head_twice (w : W) : head (twice w) = X := by cases w <;> rfl

@[simp] theorem twice_nil : twice w = [] ↔ w = [] := by cases w <;> simp [twice]

@[simp] theorem twice_pure (w : W) : IsPure (twice w) ↔ IsPure w := by
  have pure (a : Letter) (v : W) : IsPure (a :: v) ↔ (∀ i, Z i ≠ a) ∧ IsPure v := by
    simp [IsPure, forall_and]
  induction w with
  | nil => rfl
  | cons => simp [twice, *]

def doubleOp : Poly →+ Poly := extend fun w => word (twice w)

@[simp] theorem double_word (w : W) : doubleOp (word w) = word (twice w) :=
  extend_word ..

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Reduction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Combinatorial part of the confluence reduction

Based on Minoru Hirose, *Confluence relations, Hoffman basis over
ℤ_(2), and the Deligne–Drinfeld conjecture*, arXiv:2610.23719.
We streamline some of the induction and keep track of an extra
safety property so as to require only a simple case of analytic
confluence.

* Under the kernel congruence, words without Y can be replaced
  with polynomials without X.
* After doubling, this means inputs with all block lengths even
  reduce to combinations of alternating words.
* To treat an odd block, we need to delete a letter. This works
  up to an error term pushing the odd block further along. The
  colors of Z let us do it locally. An invariant ensures that
  even through these deletions, any Y is preceded (somewhere)
  by X; this crucial property ('safety') will be needed for
  merger.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence

open Letter
variable {w : W} {a b : Letter} {P Q : Poly} {n : ℕ}

/-! ## Finite alphabets -/

def Uses (s : Finset Letter) (w : W) : Prop := ∀ a ∈ w, a ∈ s

/-! ## Axis change -/

structure Face (a : Letter) (n : ℕ) (w : W) : Prop where
  legal : Legal w
  len : w.length = n
  avoid : a ∉ w

def antid (a : Letter) : Poly →+ Poly := extend fun w => - word (w ++ [a])

@[simp] theorem antid_word (a : Letter) (w : W) :
    antid a (word w) = -word (w ++ [a]) := extend_word ..

end Confluence

/-- No two consecutive occurrences. -/
abbrev Gap {α : Type*} (a : α) := List.IsChain (fun i j => i = a → j ≠ a)

namespace Confluence

open Letter
variable {a : Letter} {v w : W} {i j n : ℕ} {P Q : Poly}

/-! ## Safety -/

def live (i : ℕ) : Letter → Bool
  | Z j => decide (i ≤ j)
  | _ => false

/-- Every Y is preceded by more X's than live Z's. -/
def Guard (i : ℕ) (w : W) : Prop :=
  ∀ u v : W, w = u ++ Y :: v → u.countP (live i) < u.count X

/-! ## Shape of output -/

structure Good (i n k : ℕ) (w : W) : Prop where
  len : w.length = n
  excess : n ≤ 2 * w.count X + k
  legal : Legal w
  gap : Gap X w
  guard : Guard i w

variable {k : ℕ}

def Red (i n k : ℕ) (P : Poly) : Prop :=
  ∃ Q, On (Good i n k) Q ∧ P - Q ∈ kernel X

/-! ## Odd-block step -/

/-- When we cut at a specified color, there may be a second term depending
on the next letter. -/
def correction (i : ℕ) (u : W) : W → Poly
  | [] => 0
  | a :: v => word (u ++ X :: (if a = X then Z i else a) :: v)

/-! ## Coding -/

/-- Block with k copies of X. -/
def block (i k : ℕ) : W := List.replicate k X ++ [Z i]

@[simp] theorem len_block (i k : ℕ) : (block i k).length = k+1 := by simp [block]

def colored : List ℕ → W
  | [] => []
  | k :: s => block s.length (k-1) ++ colored s

def odds (s : List ℕ) : ℕ := (s.map (·%2)).sum

@[simp] theorem odds_nil : odds [] = 0 := rfl

@[simp] theorem odds_reverse (s : List ℕ) : odds s.reverse = odds s := by simp [odds]

variable {s : List ℕ}

/-- Already processed prefix. -/
structure Start (i : ℕ) (w : W) : Prop where
  base : ∃ v, w = twice v ∧ Face Y v.length v
  avoid : ∀ j < i, Z j ∉ w

/-! ## Reduction -/

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_PolylogDeriv
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivative of the auxiliary polylogarithms

For the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.

We prove the differential equation for G in terms of deletion
operators. To keep the analytic prerequisites light, we work
directly with the expansion f in the endpoint variable, say z:
it has a simple recursion under (z-p)∂_z, where p is the pole
associated to the leading letter.

With a correction for the moving endpoint pole (an arbitrary
left boundary label in the recursion), the error in the desired
equation satisfies the same recursion and zero initial data.
Then we take left boundary pole 1, sum the expansion at z=1,
and the correction vanishes in the sum.

We also identify this solution with the KZ path functions in
an appropriate special case.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence

open Letter Filter Topology Finset
variable {a : Letter} {w : W} {t : ℝ} {P : Poly}

/-! ## Pole and velocity -/

def pole (t : ℝ) : Letter → ℝ
  | X => 0
  | Y => 1
  | Z _ => t⁻¹

def vel (t : ℝ) : Letter → ℝ
  | X => 0
  | Y => 0
  | Z _ => -(t^2)⁻¹

abbrev wx := pair Y X

/-- Pair weight pairing Y with any Z. -/
def wy : Weight
  | Y, Z _ => 1
  | Z _, Y => 1
  | _, _ => 0

/-- Logarithmic derivative of pole difference (an arbitrary
extension on coincident poles). -/
def ld (t : ℝ) (a b : Letter) : ℝ :=
  t⁻¹ * wx a b + (t-1)⁻¹ * wy a b - t⁻¹

/-! ## Series recursion -/

def dz (g : ℕ → ℝ) (n : ℕ) : ℝ := (n+1) * g (n+1)

/-- (z-p) d/dz. -/
def step (p : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun g n := n * g n - p * dz g n
  map_add' := by intros; ext; simp [dz] <;> ring
  map_smul' := by intros; ext; simp [dz] <;> ring

def ft (t : ℝ) (w : W) (n : ℕ) : ℝ := deriv (fun s => f s w n) t

/-! ## Differential formula -/

def err (t : ℝ) (l : Letter) (w : W) :=
  ft t w + ld t l (head w) • step (pole t l) (f t w) + vel t l • dz (f t w)
    - t⁻¹ • extend (f t) (del wx l (word w))
    - (t-1)⁻¹ • extend (f t) (del wy l (word w))

/-! ## Sum the series -/

def ps (k : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ n ∈ range k, g n
  map_add' := fun _ _ => sum_add_distrib
  map_smul' := fun _ _ => by rw [smul_sum]; rfl

/-! ## Kernel -/

end Confluence

/-! ## Identification with KZ functions -/

open OAI.NumberTheory.Transcendence.Curves Filter Topology

open Confluence Letter

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Series
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiple zeta series convergence

We check it using the coefficient bounds and at the same time relate the
three-letter series to actual MZVs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace SeriesProof

open Finset Filter Topology
open Confluence Letter

abbrev Tuple (d : ℕ) := {m : Fin d → ℕ // StrictMono m}

variable {d : ℕ}

def Below (n : ℕ) (m : Tuple d) : Prop := ∀ i, m.val i < n

theorem finite_below (d n : ℕ) : Set.Finite {m : Tuple d | Below n m} := by
  exact ((Set.Finite.pi fun _ : Fin d => Set.finite_Iio n).preimage
    (Subtype.val_injective (p := StrictMono)).injOn).subset (fun m hm i _ => hm i)

def box (d n : ℕ) : Finset (Tuple d) := (finite_below d n).toFinset

theorem mem_box {m : Tuple d} {n : ℕ} : m ∈ box d n ↔ Below n m :=
  Set.Finite.mem_toFinset _

def init (m : Tuple (d+1)) : Tuple d :=
  ⟨fun i => m.val i.castSucc, fun _ _ h => m.2 h⟩

def snoc {n : ℕ} (m : Tuple d) (hm : m ∈ box d n) : Tuple (d+1) :=
  ⟨Fin.snoc m.val n, by
    intro i j h
    cases i using Fin.lastCases with
    | last => exact ((Fin.le_last j).not_gt h).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa using mem_box.mp hm i
      | cast j => simpa using m.2 (show i < j from h)⟩

def partialValue (s : Fin d → ℕ) (n : ℕ) : ℝ :=
  ∑ m ∈ box d n, ∏ i : Fin d, 1 / ((m.val i : ℝ) + 1) ^ s i

end SeriesProof

open SeriesProof Filter Topology Confluence

variable {s : List ℕ}

@[simp] theorem admissible_nil : Admissible [] := by simp [Admissible]

@[simp] theorem admissible_singleton {k : ℕ} : Admissible [k] ↔ 2 ≤ k := by
  simp [Admissible]; omega

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Lyndon
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lyndon factorization and the Hoffman weights

We need existence of descending factorization (to compare dimensions), not
uniqueness. Also we need a Lyndon-bracketing split respecting whether the
word has one or multiple threes. We give the resulting dimension
comparison in a reusable form: if the weight spaces defined by Hoffman
spans are multiplicative, and a family of numerical values indexed by
Lyndon words is algebraically independent up to a given weight, we
can express every Hoffman value up to that weight by a homogeneous
polynomial. With independence in all weights this also gives the
linear independence of the whole Hoffman family at once.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

variable {u v w : List Bool}

@[simp] theorem digit_false : digit false = 3 := rfl
@[simp] theorem digit_true : digit true = 2 := rfl

@[simp] theorem digits_nil : digits [] = [] := rfl
@[simp] theorem digits_cons (b : Bool) (w : List Bool) :
    digits (b :: w) = digit b :: digits w := rfl
@[simp] theorem digits_append (u v : List Bool) :
    digits (u ++ v) = digits u ++ digits v := List.map_append
@[simp] theorem digits_length (w : List Bool) : (digits w).length = w.length :=
  by simp [digits]

@[simp] theorem weight_nil : weight [] = 0 := rfl
@[simp] theorem weight_cons (b : Bool) (w : List Bool) :
    weight (b :: w) = digit b + weight w := by simp [weight]
@[simp] theorem weight_append (u v : List Bool) : weight (u ++ v) = weight u + weight v := by
  simp [weight]

abbrev Ly := {w : List Bool // Lyndon w}

theorem Lyndon_singleton (b : Bool) : Lyndon [b] := by
  refine ⟨by simp, ?_⟩
  intro v hn hne hs
  exact False.elim (hne (hs.eq_of_length_le (List.length_pos_iff.mpr hn)))

/-- The Lyndon word `3` followed by `k` twos. -/
def singleThree (k : ℕ) : List Bool :=
  false :: List.replicate k true

@[simp] theorem singleThree_count (k : ℕ) :
    (singleThree k).count false = 1 := by
  simp [singleThree, List.count_replicate]

theorem singleThree_lyndon (k : ℕ) : Lyndon (singleThree k) := by
  refine ⟨by simp [singleThree], ?_⟩
  rintro (_|⟨b,v⟩) hn hne h
  · exact (hn rfl).elim
  have sf : b :: v <:+ List.replicate k true := by
    rcases h with ⟨(_ | ⟨a,p⟩),he⟩
    · exact (hne he).elim
    exact ⟨p,(List.cons.inj he).2⟩
  have bt : b = true := (List.mem_replicate.mp (sf.subset (by simp : b ∈ b :: v))).2
  rw [bt, singleThree]
  exact List.cons_lt_cons_iff.mpr (.inl (by decide))

def twoLetter : Ly := ⟨[true], Lyndon_singleton true⟩

def oneThree (k : ℕ) : Ly := ⟨singleThree k, singleThree_lyndon k⟩

def Multi.ly (w : Multi) : Ly := ⟨w.1, w.2.1⟩

def generatorLy : Option (ℕ ⊕ Multi) → Ly
  | none => twoLetter
  | some (.inl k) => oneThree k
  | some (.inr w) => w.ly

abbrev HWords (n : ℕ) := {w : List Bool // weight w = n}

section count

variable {I : Type*} {n : ℕ}

abbrev Exponents (d : I → ℕ) (n : ℕ) :=
  {a : I →₀ ℕ // Finsupp.weight d a = n}

end count

section hilbert

variable {I : Type*} {E : Type*} [Field E] [Algebra E ℂ]

def monomial (g : I → ℂ) (a : I →₀ ℕ) : ℂ :=
  a.prod (fun i k => g i ^ k)

def hoffSpan (E : Type*) [Field E] [Algebra E ℂ] (n : ℕ) :=
  Submodule.span E (Set.range (fun w : HWords n => hoffman w.val))

/-- Multiplicativity of the weight spaces. -/
structure HoffMul (E : Type*) [Field E] [Algebra E ℂ] : Prop where
  one : 1 ∈ hoffSpan E 0
  mul {m n : ℕ} {x y : ℂ} : x ∈ hoffSpan E m → y ∈ hoffSpan E n →
    x*y ∈ hoffSpan E (m+n)

variable {d : I → ℕ} {g : I → ℂ}

structure HoffSpans (E : Type*) [Field E] [Algebra E ℂ] : Prop extends HoffMul E where
  space (n : ℕ) : mzvSpace E n = hoffSpan E n
  gen (i) : generators i ∈ hoffSpan E (generatorsWeight i)

end hilbert

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Spanning
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-! ## Words with gaps -/

namespace Gap
variable {α : Type*} {a b : α} {u v : List α}

@[simp] theorem cons_iff :
    Gap a (b :: v) ↔ Gap a v ∧ (b = a → v.head? ≠ some a) := by
  rw [Gap,List.isChain_cons]
  simp only [Option.mem_def]
  grind

theorem append_iff :
    Gap a (u ++ v) ↔ Gap a u ∧ Gap a v ∧ (u.getLast? = some a → v.head? ≠ some a) := by
  unfold Gap
  rw [List.isChain_append]
  simp only [Option.mem_def]
  grind

theorem left (h : Gap a (u ++ v)) : Gap a u := (append_iff.mp h).1
theorem right (h : Gap a (u ++ v)) : Gap a v := (append_iff.mp h).2.1

@[simp] theorem singleton : Gap a [b] := List.isChain_singleton _

@[simp] theorem reverse_iff : Gap a v.reverse ↔ Gap a v := by
  unfold Gap
  rw [List.isChain_reverse]
  exact ⟨List.IsChain.imp (fun _ _ h x y => h y x), List.IsChain.imp (fun _ _ h x y => h y x)⟩

end Gap

variable {w v : List Bool}

def Spaced (w : List Bool) : Prop := Gap true (true :: w)

@[simp] theorem spaced_nil : Spaced [] := Gap.singleton

def EndGap (w : List Bool) : Prop := Gap false (w ++ [false])

@[simp] theorem endGap_true : EndGap (true :: w) ↔ EndGap w := by
  simp [EndGap]

@[simp] theorem dual_length (w : List Bool) : (dual w).length = w.length := by simp [dual]

/-! ## Integral regularization -/

/-! ## Hoffman words -/

def symbol (w : List Bool) := code (digits w)

@[simp] theorem symbol_nil : symbol [] = [] := rfl

open Confluence

variable (E : Type*) [Field E] [Algebra E ℂ]

/-! ## The generators -/

/-- Length grading on the symbol side is weight on the digit side. -/
def degLy (l : Ly) : ℕ := weight l.1

def Several (l : Ly) : Prop := 2 ≤ l.1.count false

open scoped Classical in
/-- The modified family of symbols, using ordinary zeta for the Lyndon
words with fewer than two 3's. -/
def modified (l : Ly) : List Bool :=
  if Several l then symbol l.1 else code [degLy l]

@[simp] theorem degLy_two : degLy twoLetter = 2 := rfl

@[simp] theorem not_several_two : ¬Several twoLetter := by simp [Several,twoLetter]

@[simp] theorem not_several_oneThree (k : ℕ) : ¬Several (oneThree k) := by
  simp [Several,oneThree]

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Lead
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {Γ : Type*}
  [Group Γ]
  [TopologicalSpace Γ]
variable {m n d e : ℕ} {s t : Γ}


abbrev F := ZMod 2

def red : ℤ_[2] →+* F := PadicInt.toZMod

/-! ## Integral lifting

For the degree n IA layers, tests of triangularity imply full
surjectivity on designated coordinates. Smaller-degree lifting and
_detection_ (the condition that these coordinates on IA are complete
in each degree) in turn permit construction of the new tests. This is
the group-theoretic side of our induction.
-/

def ordinary (l : Ly) : List Bool := symbol l.1

end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Independence
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

variable {Γ : Type*}
  [Group Γ]
  [TopologicalSpace Γ]
variable {I : Type*} {n : ℕ}

variable {L : Ly → List Bool}

abbrev Through (n : ℕ) := {l // degLy l ≤ n}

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

/-- Nominal memory alphabet size. -/
irreducible_def alphabet (s : ℕ) : ℕ := 2 ^ (s ^ 10000)

/-- Number of p-adic digits we try to eliminate. -/
irreducible_def digits (s : ℕ) : ℕ := s ^ 20000

/-- Primary part of the modulus, controlling each correction's numerator. -/
def primary (s : ℕ) (p : Nat.Primes) : ℕ := p.val ^ digits s

/-- Smaller auxiliary factor: we accept a residual uncertainty of labels at
this level. Its role is to make the corrections tiny at infinity. -/
irreducible_def extra (s : ℕ) : ℕ := 2 ^ (s ^ 5000) + 1

def level (s : ℕ) (p : Nat.Primes) : ℕ := primary s p * extra s

theorem primary_dvd_level (s : ℕ) (p : Nat.Primes) : primary s p ∣ level s p :=
  dvd_mul_right ..

instance instNeZeroNatAlphabet (s : ℕ) : NeZero (alphabet s) :=
  ⟨by rw [alphabet_def]; positivity⟩

instance instNeZeroNatPrimary (s : ℕ) (p : Nat.Primes) : NeZero (primary s p) :=
  ⟨pow_ne_zero _ p.2.ne_zero⟩

instance instNeZeroNatExtra (s : ℕ) : NeZero (extra s) :=
  ⟨by rw [extra_def]; exact Nat.succ_ne_zero _⟩

instance instNeZeroNatLevel (s : ℕ) (p : Nat.Primes) : NeZero (level s p) :=
  ⟨mul_ne_zero (NeZero.ne (primary s p)) (NeZero.ne (extra s))⟩

/-- Terminal number of allowed distinct labels. -/
irreducible_def lastWidth (s : ℕ) : ℕ := 2 ^ (s ^ 6000)

/-- Requested precision / height ratio. -/
irreducible_def precision (s : ℕ) : ℝ := Real.exp ((s:ℝ) ^ 30000)

variable (s : ℕ) (p : Nat.Primes) (K : IntermediateField ℚ ℂ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def project (s : ℕ) (p : Nat.Primes) : ZMod (level s p) →+* ZMod (primary s p) :=
  ZMod.castHom (primary_dvd_level s p) _

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Kalman_Game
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

def proj (x : ι → ZMod (level s p)) : ι → ZMod (primary s p) :=
  fun i => project s p (x i)

/-! ## A covering lemma -/

/-! ## Layers -/

/-! ## Estimates -/

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_World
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

/-- Budget of smaller-order logarithmic errors (e.g. dimension costs). -/
irreducible_def overhead (s : ℕ) (B : ℝ) : ℝ :=
  exp ((s:ℝ)^25000) * B

/-- Move height ceiling. -/
irreducible_def hcap (s : ℕ) (B : ℝ) : ℝ :=
  precision s * B / exp ((s:ℝ)^90)

/-- Large frame budget (amplification only). -/
irreducible_def ampFrame (s : ℕ) : ℝ := (s:ℝ)^12000

/-- Allows grid separation even a bit below requested precision! -/
def ampU (s : ℕ) (B : ℝ) : ℝ := 2 * (precision s * B)

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt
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

/-- Short sawtooth (not necessarily a lift of `x`). -/
def saw (k : ℕ) (x : ZMod n) : ℤ := ((k*x).val : ℤ) / k

@[simp] lemma saw_one (x : ZMod n) : saw 1 x = x.val := by simp [saw]

variable [NeZero n]

variable {I : Type*} [Fintype I]

/-- With exceptional fraction at most `δ`. -/
def Mostly (δ : ℝ) (P : I → Prop) : Prop :=
  ∃ s : Finset I, (s.card : ℝ) ≤ δ * Fintype.card I ∧ ∀ i ∉ s, P i

end Saw

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

/-- Vector analogue of `MatSmall`. -/
def VecSmall {R : Type} [Norm R] (r : ℝ) (x : B → R) : Prop :=
  ∀ i, ‖x i‖ ≤ exp r

namespace VecSmall

lemma mono {R : Type} [Norm R] {x : B → R}
    (hx : VecSmall r x) (hrs : r ≤ s) : VecSmall s x :=
  fun i => (hx i).trans (Real.exp_le_exp.mpr hrs)

variable {K : Type} [NormedField K] {x y : B → K}

lemma add (hx : VecSmall r x) (hy : VecSmall s y) :
    VecSmall (max r s + 1) (x + y) :=
  fun i => norm_add_le_exp (hx i) (hy i)

lemma neg (hx : VecSmall r x) : VecSmall r (-x) :=
  fun i => by simpa using hx i

lemma sub (hx : VecSmall r x) (hy : VecSmall s y) :
    VecSmall (max r s + 1) (x - y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

end VecSmall

lemma glCast_apply [Fintype B] [DecidableEq B] (R : Type) [CommRing R]
    (g : GL B ℤ) (i j) :
    (glCast R g).val i j = (g.val i j : R) := rfl

namespace GLBound

variable [Fintype B] [DecidableEq B]

variable {K : Type} [NormedField K]

lemma complex {g : GL B ℤ} (h : GLBound r g) : GLBound r (glCast ℂ g) := by
  constructor
  · intro i j
    rw [glCast_apply, Complex.norm_intCast]
    exact h.1 i j
  · rw [← _root_.map_inv]
    intro i j
    rw [glCast_apply, Complex.norm_intCast]
    exact h.2 i j

end GLBound

namespace Layout

lemma gsmul {R : Type} [CommRing R] [Fintype B] [DecidableEq B]
    (g : GL B R) (x : B → R) : g • x = g.val *ᵥ x := rfl

end Layout

section Reduce
variable (n : ℕ) (x y : B → ℤ)

lemma frac_add : frac n (x+y) = frac n x + frac n y := by ext; simp [frac, add_div]

lemma frac_gsmul [Fintype B] [DecidableEq B] (g : GL B ℤ) :
    frac n (g • x) = glCast ℂ g • frac n x := by
  have e (t : B → ℤ) : frac n t = (n : ℂ)⁻¹ • (Int.castRingHom ℂ ∘ t) := by
    ext
    simp [frac, div_eq_inv_mul]
  rw [e, e, Layout.gsmul, Layout.gsmul, mulVec_smul]
  congr 1
  exact funext (RingHom.map_mulVec (Int.castRingHom ℂ) g.val x)

lemma norm_frac (i) : ‖frac n x i‖ = |(x i : ℝ)| / n := by simp [frac]

lemma cast_mul_frac [NeZero n] (i) : (n : ℂ) * frac n x i = x i := by
  exact mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)

open Layout

end Reduce

namespace Layout

variable {n : ℕ}

def vals (x : B → ZMod n) : B → ℤ := fun i => (x i).val

/-- Carry incurred in reducing an integral vector to its least nonnegative lift. -/
def excess (n : ℕ) (x : B → ℤ) (i : B) : ℤ :=
  (vals (reduce n x) i - x i) / n

variable [NeZero n]

@[simp] lemma reduce_vals (x : B → ZMod n) : reduce n (vals x) = x := by
  ext i; exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)

lemma vals_bound (x : B → ZMod n) : VecSmall 0 (frac n (vals x)) := by
  intro i
  rw [Real.exp_zero, norm_frac, div_le_one (by exact_mod_cast NeZero.pos n)]
  unfold vals
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (x i).val_lt.le

lemma excess_eq (x : B → ℤ) (i) :
    n * excess n x i = vals (reduce n x) i - x i := by
  unfold excess
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  exact congrFun (reduce_vals (reduce n x)) i

lemma cast_excess (x : B → ℤ) (i) :
    (excess n x i : ℂ) = frac n (vals (reduce n x)) i - frac n x i := by
  apply mul_left_cancel₀ (show (n : ℂ) ≠ 0 from by exact_mod_cast NeZero.ne n)
  rw [mul_sub, cast_mul_frac, cast_mul_frac]
  exact_mod_cast excess_eq x i

lemma excess_bound {x : B → ℤ} (hx : VecSmall r (frac n x)) :
    VecSmall (max 0 r + 1) (excess n x) := by
  intro i
  change |((excess n x i : ℤ) : ℝ)| ≤ _
  rw [← Complex.norm_intCast, cast_excess]
  exact (vals_bound _).sub hx i

abbrev Box (r : ℝ) := ↥(Finset.Icc (-⌈exp r⌉) ⌈exp r⌉)

def box {x : ℤ} (h : ‖x‖ ≤ exp r) : Box r :=
  ⟨x, Finset.mem_Icc.mpr (abs_le.mp (by
    have h' : |(x:ℝ)| ≤ (⌈exp r⌉ : ℤ) := h.trans (Int.le_ceil _)
    exact_mod_cast h'))⟩

end Layout

section SawVec
variable {n : ℕ}

/-- Vector of saws at log frequency `r`. -/
def sawVec (r : ℝ) (x : B → ZMod n) (i : B) : ℤ :=
  saw ⌈exp r⌉₊ (x i)

end SawVec

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Graph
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

section Skew

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Division-free parametrization of the kernel. -/
def skew (f x y : B → R) : B → R :=
  (f ⬝ᵥ x) • y - (f ⬝ᵥ y) • x

end Skew

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_WorldProof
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

/-- Minor bit budget covering functional coefficients. -/
def bits (s : ℕ) (B : ℝ) : ℝ := 2 ^ s * B

end OAI.NumberTheory.Transcendence.LoopD

end
end

noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)

variable {s : ℕ} {p : Nat.Primes} {B : ℝ} {b : Type}

section Multiples

/-- Ordinary integer numerator lift. -/
def multiple (t : ℕ) (v : b → ℤ) : b → ℤ :=
  fun i => t * v i

end Multiples

/-! ## Tiny shifts -/

/-! ## Applying the test data -/

/-! ## Grids -/

/-! ## Terminality and collapse -/

/-! ## World laws -/

end OAI.NumberTheory.Transcendence.LoopD
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Engine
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

open Matrix MatrixApprox Mobile Arith Drive MixedTate.Kalman Filter
open Real (exp log)
open Fintype (card)

namespace Engine

/-! ## Scalar bookkeeping -/

section

/-- Localization budget (ordinary). -/
irreducible_def small (s : ℕ) : ℕ := 2^(s^120)

/-- Localization budget (amplified). We can re-use it for complexity. -/
irreducible_def large (s : ℕ) : ℕ := 2^(s^11000)

/-- Jet length. -/
irreducible_def jets (s : ℕ) (B : ℝ) : ℕ :=
  ⌈precision s * B / exp ((s:ℝ)^100)⌉₊

def cost (ι : Type) [Fintype ι] (d : ℕ) (H : ℝ) : ℝ :=
  d * (card ι + H)

def actionCost (ι : Type) [Fintype ι] (s : ℕ) : ℝ :=
  (s:ℝ) + s + log (card ι) + s + log (card ι)

end

/-! ## Representation costs -/

/-! ## Spanning probes by evaluating on a grid -/

/-! ## Building the world -/

/-! ## Consequences -/

end Engine

open _root_.OAI.NumberTheory.Transcendence.LoopD.Engine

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

open Matrix Groups MvPolynomial Arith
open Real (exp log)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-! ## Trace vector -/

namespace Trace

variable {σ : Type}

section
variable [Fintype σ]

/-- Sum of the first powers (0 through d) of a linear form. -/
def series (d : ℕ) (x : σ → ℂ) : MvPolynomial σ ℂ :=
  ∑ n ∈ Finset.range (d + 1), (∑ i, x i • X i)^n

end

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
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Costs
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

open Matrix MatrixApprox
open scoped Kronecker
open Real (exp log)

variable {K : Type}
  [NormedField K]
  {δ a b c : ℝ}
  {I J S U V : Type}

/-! ## Size -/

/-- A factor for archimedean overhead: one, or optionally zero
in the ultrametric case. -/
def Fee (K : Type) [NormedField K] (δ : ℝ) : Prop :=
  δ = 1 ∨ δ = 0 ∧ IsUltrametricDist K

/-! ## Perturbations -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

/-- Data in a single slot, or the combined data of a tree of slots. -/
structure Event {α : Type u} (l : Filter α) where
  predicate : α → Prop
  proof : l.Eventually predicate

variable {α : Type u} {l : Filter α}

abbrev Event.merge (left right : Event l) : Event l where
  predicate i := left.predicate i ∧ right.predicate i
  proof := left.proof.and right.proof

abbrev Event.empty : Event l where
  predicate _ := True
  proof := Eventually.of_forall (fun _ => True.intro)

/-- This one-field wrapper is the marker in the tactic's local context. -/
structure At (events : Event l) (i : α) : Prop where
  holds : events.predicate i

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Ideal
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

section Play
variable {S U V W : Type} [Fintype U] [Fintype V]

/-- Play in forward convention. -/
def Sends (A : Matrix (S × V) (S × U) ℂ) (s : S) (x : U → ℂ) (t : S) (y : V → ℂ) : Prop :=
  Plays Aᵀ s x t y

end Play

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
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Rect
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sum versus product monomial coordinates

Use row selections along the two embeddings to pass between joint and
rectangular degrees.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction.Rect

open Matrix
open scoped Kronecker

variable {I J K R : Type*}

open Classical in
def select (R : Type*) [Zero R] [One R] (f : I → J) : Matrix I J R :=
  (1 : Matrix J J R).submatrix f id

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {a b d : ℕ}

lemma degree_sumElim (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (m.sumElim n).degree = m.degree + n.degree := by
  simp [Finsupp.degree_eq_sum, Fintype.sum_sum_type]

end OAI.NumberTheory.Transcendence.PolyAction.Rect
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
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

@[reducible] noncomputable def ec99905_771_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_771_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_771_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_4

@[reducible] noncomputable def ec99905_771_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec99905_771_1_11

@[reducible] noncomputable def ec99905_771_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) ec99905_771_1_3

@[reducible] noncomputable def ec99905_771_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec99905_771_1_8

@[reducible] noncomputable def ec99905_771_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) ec99905_771_1_7

@[reducible] noncomputable def ec99905_771_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_771_1_9

@[reducible] noncomputable def ec99905_771_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_771_1_10

@[reducible] noncomputable def ec99905_771_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_771_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_771_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_14

@[reducible] noncomputable def ec99905_771_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) ec99905_771_1_16

@[reducible] noncomputable def ec99905_771_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_771_1_21

@[reducible] noncomputable def ec99905_771_1_29 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_771_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec99905_771_1_15

@[reducible] noncomputable def ec99905_771_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_771_1_20

@[reducible] noncomputable def ec99905_771_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) ec99905_771_1_18

@[reducible] noncomputable def ec99905_771_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec99905_771_1_17

@[reducible] noncomputable def ec99905_771_1_50 :
    Real :=
  ec99905_771_1_5 ec99905_771_1_22

@[reducible] noncomputable def ec99905_771_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_26

@[reducible] noncomputable def ec99905_771_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec99905_771_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17177120410173440))

@[reducible] noncomputable def ec99905_771_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7077892))

@[reducible] noncomputable def ec99905_771_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))

@[reducible] noncomputable def ec99905_771_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4980740))

@[reducible] noncomputable def ec99905_771_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4718596))

@[reducible] noncomputable def ec99905_771_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148))

@[reducible] noncomputable def ec99905_771_1_105 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_771_1_137 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_1511_1_14 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_1511_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))

@[reducible] noncomputable def ec99905_1511_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_1511_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_1511_1_40 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_1511_1_50 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_1511_1_55 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_1511_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_125 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_1511_1_126 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec99905_1511_1_193 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_1511_1_36))))

@[reducible] noncomputable def ec99905_1511_1_216 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_1511_1_193

@[reducible] noncomputable def ec99905_1801_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_1801_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_1801_1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_1801_1_31 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec99905_1801_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1801_1_114 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_1801_1_122 :
    Real :=
  Real.exp ec99905_1801_1_114

@[reducible] noncomputable def ec99905_1801_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_1801_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1801_1_122

@[reducible] noncomputable def ec99905_1892_1_3 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_1892_1_6 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec99905_1892_1_7 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_1892_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_1892_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_1892_1_28 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_1892_1_39 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_1892_1_41 :
    Real :=
  Real.exp ec99905_1892_1_39

@[reducible] noncomputable def ec99905_1892_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1892_1_41

@[reducible] noncomputable def ec99905_2041_1_17 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_2041_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_2041_1_49 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_2041_1_62 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_2041_1_70 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_2041_1_77 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec99905_2041_1_88 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_2041_1_132 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_2041_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_152 :
    Real :=
  ec99905_2041_1_17 ec99905_2041_1_49

@[reducible] noncomputable def ec99905_2041_1_155 :
    Real :=
  ec99905_2041_1_17 ec99905_2041_1_62

@[reducible] noncomputable def ec99905_2041_1_159 :
    Real :=
  ec99905_2041_1_17 ec99905_2041_1_77

@[reducible] noncomputable def ec99905_2041_1_354 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_2041_1_507 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99905_2041_1_530 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec99905_2041_1_77 (@Nat.instNeZeroSucc ec99905_2041_1_49))))

@[reducible] noncomputable def ec99905_2041_1_537 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_2041_1_530

@[reducible] noncomputable def ec99905_2041_1_541 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_2041_1_530

@[reducible] noncomputable def ec99905_2545_1_6 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_2545_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec99905_2545_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_2545_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_2545_1_26 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_2545_1_31 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_2545_1_35 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_2545_1_38 :
    Real :=
  ec99905_2545_1_6 ec99905_2545_1_19

@[reducible] noncomputable def ec99905_2545_1_80 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_2545_1_83 :
    Real :=
  Real.exp ec99905_2545_1_80

@[reducible] noncomputable def ec99905_2545_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_2545_1_20))))

@[reducible] noncomputable def ec99905_2545_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2545_1_83

@[reducible] noncomputable def ec99905_2639_1_17 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_2639_1_20 :
    [Pow Real Nat] → HPow Real Nat Real :=
  @instHPow Real Nat

@[reducible] noncomputable def ec99905_2639_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec99905_2639_1_26 :
    Nat → Real :=
  fun (m : Nat) ↦ ec99905_2639_1_17 m

@[reducible] noncomputable def ec99905_2639_1_27 :
    [self : HPow Real Nat Real] → Real → Nat → Real :=
  @HPow.hPow Real Nat Real

@[reducible] noncomputable def ec99905_2639_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec99905_2639_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_2639_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_2639_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_2639_1_53 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_26 m)

@[reducible] noncomputable def ec99905_2639_1_62 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_2639_1_99 :
    Real :=
  ec99905_2639_1_17 ec99905_2639_1_32

@[reducible] noncomputable def ec99905_2639_1_164 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec99905_2639_1_62 (ec99905_2639_1_26 m)

@[reducible] noncomputable def ec99905_2639_1_232 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_2639_1_238 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec99905_2639_1_242 :
    Real :=
  Real.exp ec99905_2639_1_232

@[reducible] noncomputable def ec99905_2639_1_252 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2639_1_238

@[reducible] noncomputable def ec99905_2639_1_256 :
    Real :=
  @Inv.inv Real Real.instInv ec99905_2639_1_238

@[reducible] noncomputable def ec99905_2639_1_257 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2639_1_242

@[reducible] noncomputable def ec99905_3645_1_19 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_3645_1_27 :
    Int → Real :=
  @Int.cast Real Real.instIntCast

@[reducible] noncomputable def ec99905_3645_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_3645_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_3645_1_40 :
    Int :=
  @OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))

@[reducible] noncomputable def ec99905_3645_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_3645_1_55 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_3645_1_58 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec99905_3645_1_91 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_3645_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_102 :
    Real :=
  @OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (⟨by decide⟩ : Nat.AtLeastTwo (4 + 1)))

@[reducible] noncomputable def ec99905_3645_1_111 :
    Real :=
  ec99905_3645_1_27 ec99905_3645_1_40

@[reducible] noncomputable def ec99905_3645_1_211 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec99905_3645_1_213 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_3645_1_263 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_3645_1_270 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_3645_1_30)))

@[reducible] noncomputable def ec99905_3645_1_274 :
    Real :=
  Real.exp ec99905_3645_1_263

@[reducible] noncomputable def ec99905_3645_1_282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_3645_1_270

@[reducible] noncomputable def ec99905_3645_1_292 :
    Real :=
  @Inv.inv Real Real.instInv ec99905_3645_1_270

@[reducible] noncomputable def ec99905_3645_1_296 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_3645_1_274

@[reducible] noncomputable def ec99905_5177_1_13 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_5177_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec99905_5177_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_5177_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_5177_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_5177_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_5177_1_45 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_5177_1_53 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_5177_1_63 :
    Real :=
  ec99905_5177_1_13 ec99905_5177_1_29

@[reducible] noncomputable def ec99905_5177_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_117 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_5177_1_164 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_5177_1_166 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_5177_1_32)))

@[reducible] noncomputable def ec99905_5177_1_173 :
    Real :=
  Real.exp ec99905_5177_1_164

@[reducible] noncomputable def ec99905_5177_1_182 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5177_1_166

@[reducible] noncomputable def ec99905_5177_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5177_1_173

@[reducible] noncomputable def ec99905_5177_1_191 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_5177_1_182

@[reducible] noncomputable def ec99905_5177_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec99905_5177_1_182

@[reducible] noncomputable def ec99905_5981_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_5981_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_5981_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_5981_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_5981_1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_5981_1_32 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_5981_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5981_1_25

@[reducible] noncomputable def ec99905_5981_1_69 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_5981_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_6225_1_0 :
    (X : Type) → Fintype X → Nat :=
  fun (X : Type) (ec_h1 : Fintype X) ↦ @Fintype.card X ec_h1

@[reducible] noncomputable def ec99905_6225_1_15 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_6225_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec99905_6225_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_6225_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_6225_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_6225_1_44 :
    (X : Type) → Fintype X → Real :=
  fun (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_15 (ec99905_6225_1_0 X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_54 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_6225_1_63 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_6225_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_81 :
    Real :=
  ec99905_6225_1_15 ec99905_6225_1_27

@[reducible] noncomputable def ec99905_6225_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_85 :
    (X : Type) → Fintype X → Real :=
  fun (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_44 X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_143 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_6225_1_192 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_6225_1_203 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_6225_1_223 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_6225_1_203

@[reducible] noncomputable def ec99905_6761_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_6761_1_7 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec99905_6761_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec99905_6761_1_14 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_6761_1_18 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_6761_1_21 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_6761_1_28 :
    Real :=
  ec99905_6761_1_5 ec99905_6761_1_7

@[reducible] noncomputable def ec99905_6761_1_30 :
    Real :=
  ec99905_6761_1_5 ec99905_6761_1_11

@[reducible] noncomputable def ec99905_7019_1_2 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_7019_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec99905_7019_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_7019_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))

@[reducible] noncomputable def ec99905_7019_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_7019_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_7019_1_32 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_7019_1_36 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_7019_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_87 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_7019_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

/-! ## Rank losses -/

@[reducible] noncomputable def ec99905_8209_1_2 :
    [self : OfNat Real (nat_lit 2)] → Real :=
  @OfNat.ofNat Real (nat_lit 2)

@[reducible] noncomputable def ec99905_8209_1_14 :
    Real → Real :=
  @Neg.neg Real Real.instNeg

@[reducible] noncomputable def ec99905_8209_1_20 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_8209_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_51 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat Real (nat_lit 2) :=
  @instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast

@[reducible] noncomputable def ec99905_8209_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_8209_1_59 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_8209_1_60 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec99905_8209_1_68 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec99905_8209_1_78 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec99905_8209_1_82 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))

@[reducible] noncomputable def ec99905_8209_1_86 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_8209_1_111 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_8209_1_145 :
    Real :=
  ec99905_8209_1_20 ec99905_8209_1_68

@[reducible] noncomputable def ec99905_8209_1_148 :
    Real :=
  ec99905_8209_1_20 ec99905_8209_1_78

@[reducible] noncomputable def ec99905_8209_1_149 :
    Real :=
  @ec99905_8209_1_2 (@ec99905_8209_1_51 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec99905_8209_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_302 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_8209_1_411 :
    Real :=
  @ec99905_8209_1_2 (@ec99905_8209_1_51 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec99905_8209_1_424 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_8209_1_427 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec99905_8209_1_58 (@Nat.instNeZeroSucc ec99905_8209_1_59)))

@[reducible] noncomputable def ec99905_8209_1_439 :
    Real :=
  Real.exp ec99905_8209_1_424

@[reducible] noncomputable def ec99905_8209_1_446 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8209_1_411

@[reducible] noncomputable def ec99905_8209_1_478 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8209_1_439

@[reducible] noncomputable def ec99905_8209_1_487 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_8209_1_446

@[reducible] noncomputable def ec99905_8209_1_513 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec99905_8209_1_446

/-! ## Precision costs at the sample scale -/

@[reducible] noncomputable def ec99905_8566_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_8566_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_8566_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_8566_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_8566_1_14 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_8566_1_16 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_8566_1_25 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_8566_1_32 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_8566_1_35 :
    Real :=
  Real.exp ec99905_8566_1_32

@[reducible] noncomputable def ec99905_8566_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8566_1_35

@[reducible] noncomputable def ec99905_8828_1_2 :
    [self : OfNat Real (nat_lit 2)] → Real :=
  @OfNat.ofNat Real (nat_lit 2)

@[reducible] noncomputable def ec99905_8828_1_12 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_8828_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10)

@[reducible] noncomputable def ec99905_8828_1_36 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat Real (nat_lit 2) :=
  @instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast

@[reducible] noncomputable def ec99905_8828_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_44 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_8828_1_48 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_8828_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_8828_1_53 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec99905_8828_1_59 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_8828_1_61 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_8828_1_77 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_8828_1_78 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_8828_1_79 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec99905_8828_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_95 :
    Real :=
  ec99905_8828_1_12 ec99905_8828_1_53

@[reducible] noncomputable def ec99905_8828_1_96 :
    Real :=
  @ec99905_8828_1_2 (@ec99905_8828_1_36 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec99905_8828_1_100 :
    Real :=
  ec99905_8828_1_12 ec99905_8828_1_50

@[reducible] noncomputable def ec99905_8828_1_104 :
    Real :=
  @OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (⟨by decide⟩ : Nat.AtLeastTwo (4 + 1)))

@[reducible] noncomputable def ec99905_8828_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_158 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_8828_1_216 :
    Real :=
  @ec99905_8828_1_2 (@ec99905_8828_1_36 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_8828_1_59)))

@[reducible] noncomputable def ec99905_8828_1_217 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99905_8828_1_238 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8828_1_216

@[reducible] noncomputable def ec99905_8828_1_246 :
    Real :=
  @Inv.inv Real Real.instInv ec99905_8828_1_217

@[reducible] noncomputable def ec99905_8828_1_251 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_8828_1_238

@[reducible] noncomputable def ec99905_8828_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_8828_1_238

@[reducible] noncomputable def ec99905_9030_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_9030_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10)

@[reducible] noncomputable def ec99905_9030_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_9030_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_9030_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_9030_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_9030_1_28 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_9030_1_40 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_9030_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99905_9030_1_51 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9030_1_52 :
    Real :=
  Real.exp ec99905_9030_1_51

@[reducible] noncomputable def ec99905_9030_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_9030_1_57 :
    Real :=
  @Inv.inv Real Real.instInv ec99905_9030_1_49

@[reducible] noncomputable def ec99905_9030_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9030_1_52

@[reducible] noncomputable def ec99905_9176_1_15 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_9176_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_9176_1_33 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec99905_9176_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_9176_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_9176_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_9176_1_49 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec99905_9176_1_52 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_9176_1_58 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_9176_1_69 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_9176_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_95 :
    Real :=
  ec99905_9176_1_15 ec99905_9176_1_33

@[reducible] noncomputable def ec99905_9176_1_161 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_9176_1_215 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc ec99905_9176_1_49)))

@[reducible] noncomputable def ec99905_9176_1_224 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec99905_9176_1_49 (@Nat.instNeZeroSucc ec99905_9176_1_40))))

@[reducible] noncomputable def ec99905_9416_1_0 :
    Real → Real :=
  fun (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false a

@[reducible] noncomputable def ec99905_9416_1_2 :
    [self : OfNat Real (nat_lit 2)] → Real :=
  @OfNat.ofNat Real (nat_lit 2)

@[reducible] noncomputable def ec99905_9416_1_3 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_9416_1_31 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat Real (nat_lit 2) :=
  @instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast

@[reducible] noncomputable def ec99905_9416_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec99905_9416_1_38 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec99905_9416_1_52 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_9416_1_63 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_9416_1_75 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec99905_9416_1_89 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_9416_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_95 :
    Real :=
  ec99905_9416_1_3 ec99905_9416_1_34

@[reducible] noncomputable def ec99905_9416_1_96 :
    Real :=
  ec99905_9416_1_3 ec99905_9416_1_38

@[reducible] noncomputable def ec99905_9416_1_104 :
    Real :=
  @ec99905_9416_1_2 (@ec99905_9416_1_31 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec99905_9416_1_245 :
    Real :=
  @ec99905_9416_1_2 (@ec99905_9416_1_31 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec99905_9416_1_249 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9416_1_256 :
    Real :=
  Real.exp ec99905_9416_1_249

@[reducible] noncomputable def ec99905_9416_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9416_1_245

@[reducible] noncomputable def ec99905_9416_1_268 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9416_1_256

@[reducible] noncomputable def ec99905_9416_1_278 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_9416_1_262

@[reducible] noncomputable def ec99905_9416_1_285 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_9416_1_262

@[reducible] noncomputable def ec99905_9642_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_9642_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_9642_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_9642_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_9642_1_21 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_9642_1_26 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9642_1_28 :
    Real :=
  Real.exp ec99905_9642_1_26

@[reducible] noncomputable def ec99905_9642_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9642_1_28

@[reducible] noncomputable def ec99905_9724_1_2 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_9724_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_9724_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_9724_1_20 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_9724_1_27 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_9724_1_30 :
    Real :=
  ec99905_9724_1_2 ec99905_9724_1_13

@[reducible] noncomputable def ec99905_9724_1_45 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_9724_1_53 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99905_9724_1_56 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9724_1_58 :
    Real :=
  Real.exp ec99905_9724_1_56

@[reducible] noncomputable def ec99905_9724_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_9724_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9724_1_58

@[reducible] noncomputable def ec99905_9818_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_9818_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_9818_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_9818_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_9818_1_16 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_9818_1_24 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_9818_1_32 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9818_1_33 :
    Real :=
  Real.exp ec99905_9818_1_32

@[reducible] noncomputable def ec99905_9818_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9818_1_33

/-! ## Terminal compilation -/

@[reducible] noncomputable def ec99905_10398_1_17 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_10398_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_52 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec99905_10398_1_56 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec99905_10398_1_62 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_10398_1_71 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_10398_1_72 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_10398_1_81 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec99905_10398_1_86 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_10398_1_116 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec99905_10398_1_117 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_10398_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_159 :
    Real :=
  ec99905_10398_1_17 ec99905_10398_1_52

@[reducible] noncomputable def ec99905_10398_1_169 :
    Real :=
  ec99905_10398_1_17 ec99905_10398_1_56

@[reducible] noncomputable def ec99905_10398_1_172 :
    Real :=
  ec99905_10398_1_17 ec99905_10398_1_71

@[reducible] noncomputable def ec99905_10398_1_303 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_10398_1_392 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_10398_1_393 :
    Real :=
  @OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec99905_10398_1_56 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))

@[reducible] noncomputable def ec99905_10398_1_396 :
    Real :=
  @OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec99905_10398_1_52 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))

@[reducible] noncomputable def ec99905_10398_1_410 :
    Real :=
  Real.exp ec99905_10398_1_392

@[reducible] noncomputable def ec99905_10398_1_429 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_10398_1_71))))

@[reducible] noncomputable def ec99905_10398_1_433 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_410

@[reducible] noncomputable def ec99905_10398_1_460 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_10398_1_429

@[reducible] noncomputable def ec99905_10398_1_463 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10398_1_429

@[reducible] noncomputable def ec99905_10578_1_12 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_10578_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_33 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_10578_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_10578_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec99905_10578_1_41 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec99905_10578_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec99905_10578_1_50 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_10578_1_56 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_10578_1_67 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_10578_1_71 :
    Real :=
  ec99905_10578_1_12 ec99905_10578_1_34

@[reducible] noncomputable def ec99905_10578_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_84 :
    Real :=
  ec99905_10578_1_12 ec99905_10578_1_41

@[reducible] noncomputable def ec99905_10578_1_89 :
    Real :=
  ec99905_10578_1_12 ec99905_10578_1_36

@[reducible] noncomputable def ec99905_10578_1_92 :
    Real :=
  ec99905_10578_1_12 ec99905_10578_1_42

@[reducible] noncomputable def ec99905_10578_1_207 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99905_10578_1_34))))

@[reducible] noncomputable def ec99905_11045_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec99905_11045_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_11045_1_4 :
    AddGroupWithOne Real :=
  @Ring.toAddGroupWithOne Real Real.instRing

@[reducible] noncomputable def ec99905_11045_1_7 :
    [self : HSub Real Real Real] → Real → Real → Real :=
  @HSub.hSub Real Real Real

@[reducible] noncomputable def ec99905_11045_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_11045_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_11045_1_14 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_11045_1_16 :
    Real → Real → Real :=
  @ec99905_11045_1_7 (@instHSub Real Real.instSub)

@[reducible] noncomputable def ec99905_11045_1_18 :
    Real :=
  ec99905_11045_1_1 ec99905_11045_1_10

@[reducible] noncomputable def ec99905_11045_1_25 :
    Nat → Real :=
  @Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddGroupWithOne.toAddMonoidWithOne Real ec99905_11045_1_4))

@[reducible] noncomputable def ec99905_11045_1_36 :
    Real :=
  ec99905_11045_1_25 (Nat.succ ec99905_11045_1_10)

@[reducible] noncomputable def ec99905_11045_1_44 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_11045_1_49 :
    Real :=
  Real.exp ec99905_11045_1_44

@[reducible] noncomputable def ec99905_11045_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_11045_1_49

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Good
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
open PolyAction MatrixApprox Compiler
open Real (exp log)

section Demo

@[reducible] noncomputable def ec12990_1245_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_1245_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_1245_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_1245_1_14 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_1245_1_16 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_1245_1_26 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_1245_1_32 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_1245_1_34 :
    Real :=
  Real.exp ec12990_1245_1_32

@[reducible] noncomputable def ec12990_1245_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1245_1_34

@[reducible] noncomputable def ec12990_1337_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_1337_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec12990_1337_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec12990_1337_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_1337_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_1337_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec12990_1337_1_32 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_1337_1_35 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_1337_1_37 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec12990_1337_1_40 :
    Real :=
  ec12990_1337_1_1 ec12990_1337_1_19

@[reducible] noncomputable def ec12990_1337_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1337_1_32

@[reducible] noncomputable def ec12990_1337_1_55 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_1337_1_67 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_1337_1_71 :
    Real :=
  Real.exp ec12990_1337_1_67

@[reducible] noncomputable def ec12990_1337_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec12990_1337_1_26))))

@[reducible] noncomputable def ec12990_1337_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1337_1_71

@[reducible] noncomputable def ec12990_1786_1_12 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_1786_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_1786_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_1786_1_54 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec12990_1786_1_56 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec12990_1786_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec12990_1786_1_65 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_1786_1_92 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec12990_1786_1_95 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec12990_1786_1_96 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_1786_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_107 :
    Real :=
  ec12990_1786_1_12 ec12990_1786_1_56

@[reducible] noncomputable def ec12990_1786_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_187 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_1786_1_253 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec12990_1786_1_58 (@Nat.instNeZeroSucc ec12990_1786_1_54)))

@[reducible] noncomputable def ec12990_1786_1_254 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc ec12990_1786_1_58)))

@[reducible] noncomputable def ec12990_1786_1_270 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1786_1_253

@[reducible] noncomputable def ec12990_1786_1_287 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_1786_1_270

@[reducible] noncomputable def ec12990_1786_1_288 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec12990_1786_1_270

@[reducible] noncomputable def ec12990_2713_1_15 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_2713_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 4)

@[reducible] noncomputable def ec12990_2713_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_2713_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec12990_2713_1_41 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_2713_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec12990_2713_1_45 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_2713_1_58 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_2713_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_118 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_2713_1_164 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec12990_2713_1_42 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def ec12990_2713_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec12990_2713_1_177 :
    Real :=
  @Inv.inv Real Real.instInv ec12990_2713_1_164

@[reducible] noncomputable def ec12990_2926_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_2926_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_2926_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec12990_2926_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_2926_1_35 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_2926_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_2926_1_27

@[reducible] noncomputable def ec12990_2926_1_81 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_2926_1_124 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec12990_2926_1_125 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec12990_2926_1_127 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_2926_1_130 :
    Real :=
  Real.exp ec12990_2926_1_127

@[reducible] noncomputable def ec12990_2926_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_2926_1_125

@[reducible] noncomputable def ec12990_2926_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_2926_1_130

@[reducible] noncomputable def ec12990_3722_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_3722_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_3722_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_3722_1_88 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_3847_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_3847_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec12990_3847_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_3847_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 4)

@[reducible] noncomputable def ec12990_3847_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec12990_3847_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_3847_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_3847_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_3847_1_24 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_3847_1_40 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_3847_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_3847_1_50 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc ec12990_3847_1_13)))

@[reducible] noncomputable def ec12990_3847_1_55 :
    Real :=
  Real.exp ec12990_3847_1_49

@[reducible] noncomputable def ec12990_3847_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec12990_3847_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_3847_1_55

@[reducible] noncomputable def ec12990_3847_1_59 :
    Real :=
  @Inv.inv Real Real.instInv ec12990_3847_1_50

end Demo

/-! ## Amplification -/

variable {F U : ℝ}

@[reducible] noncomputable def ec12990_5829_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_5829_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec12990_5829_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec12990_5829_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_5829_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_5829_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec12990_5829_1_38 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_5829_1_44 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_5829_1_48 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec12990_5829_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_94 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_5829_1_127 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_5829_1_131 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec12990_5829_1_133 :
    Real :=
  Real.exp ec12990_5829_1_127

@[reducible] noncomputable def ec12990_5829_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec12990_5829_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_5829_1_133

@[reducible] noncomputable def ec12990_6413_1_3 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_6413_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_6413_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_6413_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_6413_1_21 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_6413_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_6413_1_29 :
    Real :=
  Real.exp ec12990_6413_1_27

@[reducible] noncomputable def ec12990_6413_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_6413_1_29

@[reducible] noncomputable def ec12990_6584_1_0 :
    Real → Real :=
  fun (F : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false F

@[reducible] noncomputable def ec12990_6584_1_5 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))

@[reducible] noncomputable def ec12990_6584_1_6 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_6584_1_26 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_6584_1_27 :
    Real :=
  Real.exp ec12990_6584_1_26

@[reducible] noncomputable def ec12990_6584_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_6584_1_27

@[reducible] noncomputable def ec12990_6844_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_6844_1_9 :
    Real → Real :=
  fun (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false U

@[reducible] noncomputable def ec12990_6844_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_6844_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec12990_6844_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))

@[reducible] noncomputable def ec12990_6844_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec12990_6844_1_32 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_6844_1_38 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_6844_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_81 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_6844_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec12990_6844_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec12990_6844_1_129

@[reducible] noncomputable def ec12990_7183_1_1 :
    Real → Real :=
  fun (F : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false F

@[reducible] noncomputable def ec12990_7183_1_4 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec12990_7183_1_5 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))

@[reducible] noncomputable def ec12990_7183_1_7 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_7183_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_7183_1_29 :
    Real :=
  Real.exp ec12990_7183_1_27

@[reducible] noncomputable def ec12990_7183_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7183_1_29

@[reducible] noncomputable def ec12990_7330_1_6 :
    Real → Real :=
  fun (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false U

@[reducible] noncomputable def ec12990_7330_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_7330_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_7330_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec12990_7330_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))

@[reducible] noncomputable def ec12990_7330_1_30 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec12990_7330_1_35 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_7330_1_39 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_7330_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_64 :
    Real → Real → Real :=
  fun (U : Real) ↦ ec12990_7330_1_39 U

@[reducible] noncomputable def ec12990_7330_1_111 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_7330_1_159 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec12990_7330_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec12990_7330_1_159

@[reducible] noncomputable def ec12990_7543_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_7543_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec12990_7543_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec12990_7543_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_7543_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec12990_7543_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec12990_7543_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_7543_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_7543_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_7543_1_33 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_7543_1_34 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec12990_7543_1_36 :
    Real :=
  ec12990_7543_1_1 ec12990_7543_1_16

@[reducible] noncomputable def ec12990_7543_1_41 :
    Real :=
  ec12990_7543_1_1 ec12990_7543_1_19

@[reducible] noncomputable def ec12990_7543_1_53 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_7543_1_64 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_7543_1_67 :
    Real :=
  Real.exp ec12990_7543_1_64

@[reducible] noncomputable def ec12990_7543_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec12990_7543_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7543_1_67

@[reducible] noncomputable def ec12990_7844_1_17 :
    Real → Real :=
  fun (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false U

@[reducible] noncomputable def ec12990_7844_1_21 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_7844_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_7844_1_48 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec12990_7844_1_52 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec12990_7844_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec12990_7844_1_59 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec12990_7844_1_64 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_7844_1_73 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_7844_1_76 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec12990_7844_1_78 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec12990_7844_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_95 :
    Real :=
  ec12990_7844_1_21 ec12990_7844_1_52

@[reducible] noncomputable def ec12990_7844_1_145 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_7844_1_185 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec12990_7844_1_59)))

@[reducible] noncomputable def ec12990_7844_1_202 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7844_1_185

@[reducible] noncomputable def ec12990_7844_1_226 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_7844_1_202

@[reducible] noncomputable def ec12990_7844_1_256 :
    Real → Real :=
  ec12990_7844_1_73 ec12990_7844_1_185

@[reducible] noncomputable def ec12990_8035_1_2 :
    Real → Real :=
  fun (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false U

@[reducible] noncomputable def ec12990_8035_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_8035_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_8035_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec12990_8035_1_12 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_8035_1_22 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_8035_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_8035_1_30 :
    Real :=
  Real.exp ec12990_8035_1_27

@[reducible] noncomputable def ec12990_8035_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_8035_1_30

@[reducible] noncomputable def ec12990_8766_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_8766_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_8766_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_8766_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_8766_1_21 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_8766_1_26 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_8766_1_28 :
    Real :=
  Real.exp ec12990_8766_1_26

@[reducible] noncomputable def ec12990_8766_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_8766_1_28

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Steps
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
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {t r : ℝ}
  {K : Type}
  [NormedField K]
  [CharZero K]

@[reducible] noncomputable def ec48820_1754_1_4 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec48820_1754_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec48820_1754_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec48820_1754_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec48820_1754_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec48820_1754_1_12 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec48820_1754_1_15 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec48820_1754_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec48820_1754_1_30 :
    Real :=
  Real.exp ec48820_1754_1_27

@[reducible] noncomputable def ec48820_1754_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec48820_1754_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48820_1754_1_30

@[reducible] noncomputable def ec48820_2358_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec48820_2358_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec48820_2358_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec48820_2358_1_35 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec48820_2358_1_39 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec48820_2358_1_45 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec48820_2358_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48820_2358_1_35

@[reducible] noncomputable def ec48820_2358_1_90 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec48820_2358_1_135 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec48820_2358_1_138 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec48820_2358_1_140 :
    Real :=
  Real.exp ec48820_2358_1_135

@[reducible] noncomputable def ec48820_2358_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec48820_2358_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48820_2358_1_140

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Transfer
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
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb

variable {t r : ℝ}

@[reducible] noncomputable def ec23643_5585_1_3 :
    [self : OfNat Real (nat_lit 2)] → Real :=
  @OfNat.ofNat Real (nat_lit 2)

@[reducible] noncomputable def ec23643_5585_1_7 :
    [NatCast Real] → [Nat.AtLeastTwo (nat_lit 2)] → OfNat Real (nat_lit 2) :=
  @instOfNatAtLeastTwo Real (nat_lit 2)

@[reducible] noncomputable def ec23643_5585_1_9 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec23643_5585_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec23643_5585_1_21 :
    [self : HMul Real Real Real] → Real → Real → Real :=
  @HMul.hMul Real Real Real

@[reducible] noncomputable def ec23643_5585_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec23643_5585_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec23643_5585_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec23643_5585_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec23643_5585_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec23643_5585_1_50 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_5585_1_68 :
    Real :=
  ec23643_5585_1_9 ec23643_5585_1_34

@[reducible] noncomputable def ec23643_5585_1_90 :
    Real :=
  ec23643_5585_1_9 ec23643_5585_1_31

theorem ec23643_5585_1_155 :
    Nat.AtLeastTwo (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))

@[reducible] noncomputable def ec23643_5585_1_197 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_5585_1_200 :
    Real :=
  Real.exp ec23643_5585_1_197

@[reducible] noncomputable def ec23643_5585_1_204 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@ec23643_5585_1_3 (@ec23643_5585_1_7 Real.instNatCast ec23643_5585_1_155))

@[reducible] noncomputable def ec23643_5585_1_209 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_5585_1_200

@[reducible] noncomputable def ec23643_5585_1_231 :
    Real :=
  @ec23643_5585_1_3 (@ec23643_5585_1_7 (@AddMonoidWithOne.toNatCast Real (@AddCommMonoidWithOne.toAddMonoidWithOne Real (@NonAssocSemiring.toAddCommMonoidWithOne Real (@Semiring.toNonAssocSemiring Real Real.semiring)))) ec23643_5585_1_155)

@[reducible] noncomputable def ec23643_5955_1_3 :
    Real → Real :=
  fun (d : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false d

@[reducible] noncomputable def ec23643_5955_1_7 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec23643_5955_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec23643_5955_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec23643_5955_1_18 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_5955_1_20 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec23643_5955_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_5955_1_58 :
    Real :=
  Real.exp ec23643_5955_1_49

@[reducible] noncomputable def ec23643_5955_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_5955_1_58

@[reducible] noncomputable def ec23643_6442_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec23643_6442_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec23643_6442_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec23643_6442_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_6442_1_15 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec23643_6442_1_24 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec23643_6442_1_33 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_6442_1_34 :
    Real :=
  Real.exp ec23643_6442_1_33

@[reducible] noncomputable def ec23643_6442_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_6442_1_34

@[reducible] noncomputable def ec23643_6659_1_5 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec23643_6659_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec23643_6659_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec23643_6659_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec23643_6659_1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_6659_1_32 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec23643_6659_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_120 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23643_6659_1_22 (@Nat.instNeZeroSucc ec23643_6659_1_17)))

@[reducible] noncomputable def ec23643_6659_1_124 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec23643_6659_1_125 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_6659_1_128 :
    Real :=
  Real.exp ec23643_6659_1_125

@[reducible] noncomputable def ec23643_6659_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_6659_1_124

@[reducible] noncomputable def ec23643_6659_1_141 :
    Real :=
  ec23643_6659_1_5 ec23643_6659_1_120

@[reducible] noncomputable def ec23643_6659_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_6659_1_128

@[reducible] noncomputable def ec23643_6659_1_143 :
    Real :=
  ec23643_6659_1_5 ec23643_6659_1_124

/-! ## The mobile obstruction -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_PadicLogarithms_AffRep
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine representation with probes

Interface used on both sides of the logarithm argument: the mobile system works for
any representation of this type; the application uses a particular one containing
all multinomial coordinates in a box of bounded degree.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open scoped Matrix

/-- Integral representation of the group `x ↦ c*x + a` of affine homotheties.
Equipped with probes: selected integral translations such that pulling back
a distinguished weight-0 coordinate under them gives a basis in characteristic zero. -/
structure AffRep (I B : Type) [Fintype B] [DecidableEq B] where
  mat {R : Type} [CommRing R] (c : Rˣ) (a : I → R) : Matrix B B R
  map_mat {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (c : Rˣ) (a : I → R) :
    (mat c a).map f = mat (Units.map f.toMonoidHom c) (fun i => f (a i))
  mat_one {R : Type} [CommRing R] : mat (1 : Rˣ) 0 = 1
  mul_mat {R : Type} [CommRing R] (c : Rˣ) (a : I → R) (d : Rˣ) (b : I → R) :
    mat c a * mat d b = mat (c * d) (a + (c : R) • b)
  reader : B
  read_mat {R : Type} [CommRing R] (c : Rˣ) (x : B → R) : (mat c 0 *ᵥ x) reader = x reader
  probe : B → I → ℤ
  probe_det : (Matrix.of fun b b' => mat 1 (probe b) reader b').det ≠ 0

namespace AffRep

attribute [simp] mat_one read_mat

end AffRep

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_PadicLogarithms_Consequences_GrossKuzmin
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gross–Kuz'min from specialization

* Group embeddings by their induced place over p; local norms are
  products over one such part.
* Specialize the norm logarithm to the group sum of the centered
  log absolute value. On generators of powers of primes, before
  centering this is diagonal.
* Every cofactor of the specialized matrix is nonzero: a relation on
  restricted columns holds on all rows by column sums, and is trivial
  by the diagonal shape up to centering terms.
* So the original cofactors are nonzero too. This gives full span in
  the sum-zero hyperplane.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open NumberField Arith PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]

namespace NormLog

/-- Centered specialization of a whole column. -/
@[expose] def column (x : F) (v : PPlace F p) : ℝ :=
  v.val.deg * (Real.log (v.val.abv x) -
    Real.log ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ x)‖ / Module.finrank ℚ F)

/-- A column for a generator of (a positive power of) the prime at w. -/
@[expose] def Principal (x : F) (w : PPlace F p) : Prop :=
  ∃ (a : 𝓞 F) (n : ℕ), IsUniformizerPower w.val a n ∧ (a : F) = x

end NormLog

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_PadicLogarithms_PolyRep
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Box of monomials representation

This is a cyclic (also dual-cyclic) variant of the total-degree representation on
monomials (`OAI.NumberTheory.Transcendence.PolyAction`). We need the box instead of a total-degree
truncation to probe all coordinates with a **single** top entry. We also twist by
a character to make this top entry weight zero.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open scoped Matrix
open MvPolynomial

variable {I : Type}

/-- Box of monomials dividing d. -/
@[ext]
structure Box (d : I →₀ ℕ) where
  val : I →₀ ℕ
  le : val ≤ d

namespace Box

variable {d : I →₀ ℕ}

instance instZero : Zero (Box d) := ⟨⟨0, bot_le⟩⟩

instance instTop : Top (Box d) := ⟨⟨d, le_rfl⟩⟩

@[simp] lemma val_zero : (0 : Box d).val = 0 := rfl

@[simp] lemma val_top : (⊤ : Box d).val = d := rfl

instance instInhabited : Inhabited (Box d) := ⟨0⟩

instance instDecidableEq : DecidableEq (Box d) := Classical.typeDecidableEq _

end Box
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_AnalyticMatrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Analyticity of matrix expressions, entrywise
-/

section

namespace OAI.NumberTheory.Transcendence

open Matrix

variable {m n p 𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : E}
    [Fintype n]

lemma analyticAt_matrix_mul (A : E → Matrix m n 𝕜) (B : E → Matrix n p 𝕜)
    (hA : ∀ i j, AnalyticAt 𝕜 (fun z => A z i j) x)
    (hB : ∀ i j, AnalyticAt 𝕜 (fun z => B z i j) x) (i : m) (j : p) :
    AnalyticAt 𝕜 (fun z => (A z * B z) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hA i k).mul (hB k j)

variable [DecidableEq n]

section

variable (A : E → Matrix n n 𝕜)
    (hA : ∀ i j, AnalyticAt 𝕜 (fun z => A z i j) x)
include hA

lemma analyticAt_det : AnalyticAt 𝕜 (fun z => (A z).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hA (σ i) i)

lemma analyticAt_adjugate (i j) :
    AnalyticAt 𝕜 (fun z => (A z).adjugate i j) x := by
  simp only [adjugate_apply]
  apply analyticAt_det
  intro i' j'
  by_cases h : i' = j
  · subst i'
    simp only [updateRow_self]
    exact analyticAt_const
  · simp only [updateRow_ne h]
    exact hA i' j'

lemma analyticAt_matrix_inv (hne : (A x).det ≠ 0) (i j) :
    AnalyticAt 𝕜 (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((analyticAt_det A hA).inv hne).mul (analyticAt_adjugate A hA i j)

end

lemma analyticAt_GL_inv (A : E → GL n 𝕜)
    (hA : ∀ i j, AnalyticAt 𝕜 (fun z => (A z).val i j) x) (i j) :
    AnalyticAt 𝕜 (fun z => (A z)⁻¹.val i j) x := by
  simp only [GeneralLinearGroup.coe_inv]
  exact analyticAt_matrix_inv _ hA (Matrix.isUnits_det_units (A x)).ne_zero i j

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Batcher
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PowBound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracking polynomial growth

Similar to `ExpBound` but for absorbing costs into a polynomial in
the scale. Also works if the scale is bounded.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter

variable {α : Type*}

/-- Absolute value is bounded by a polynomial in a scale. -/
@[fun_prop] def PowBound (f B : α → ℝ) : Prop :=
  ∃ n : ℕ, ∀ x, |f x| ≤ (max 2 |B x|)^n

namespace PowBound

variable {B f g : α → ℝ}

@[fun_prop] lemma const (c : ℝ) : PowBound (B := B) (fun _ => c) := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt |c| one_lt_two
  exact ⟨n, fun _ => h.le.trans (pow_le_pow_left₀ zero_le_two (le_max_left ..) _)⟩

@[fun_prop] lemma mul (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x * g x) := by
  obtain ⟨m,h⟩ := hf
  obtain ⟨n,k⟩ := hg
  refine ⟨m+n, fun x => ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul (h x) (k x) (abs_nonneg _) ((abs_nonneg _).trans (h x))

@[fun_prop] lemma pow (hf : PowBound f B) (m : ℕ) :
    PowBound (B := B) (fun x => f x ^ m) := by
  obtain ⟨n,h⟩ := hf
  refine ⟨n*m, fun x => ?_⟩
  rw [abs_pow, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) _

end PowBound

/-! Typical use. -/

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_SpectralBooks_Fermion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

noncomputable def listWeight (l : List ℕ) := (l.map (fun r ↦ 2*r+1)).sum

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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_SpectralBooks_Energy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_SpectralBooks_Wick
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_SpectralBooks_Kernel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_SpectralBooks_Extraction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_SpectralBooks_Rigidity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_SpectralBooks_Sector
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DSL
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-- Binary presentation of a type of legal labels. -/
structure Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : Function.Injective val

attribute [instance] Codec.finite

namespace Codec

variable {β : Type} (c : Codec α)

def len : ℕ := Nat.card c.idx

/-- Encoder outputs. -/
def ofFn (x : σ → α) : Signals σ := Set.range fun i s => c.val (x s) i

/-- Cost per encoded bit of a label-valued function. -/
def Easy (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → α) : Prop :=
  ∀ i, Bit w S k (fun s => c.val (x s) i)

/-! ### Codecs -/

end Codec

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

theorem sub (h : Makes w S k D) (he : E ⊆ D) : Makes w S k E :=
  h.weaken le_rfl Set.subset_union_left le_rfl (he.trans Set.subset_union_left)

theorem keep (h : Makes w S k D) : Makes w S k (S ∪ D) :=
  h.weaken le_rfl Set.subset_union_left le_rfl
    (Set.union_subset (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left)

theorem trans {k' : ℕ} (h : Makes w S k D) (g : Makes w D k' E) : Makes w S (k + k') E := by
  induction h with
  | stop hs =>
    exact g.weaken le_rfl hs (Nat.le_add_left ..) Set.subset_union_left
  | step hn A hA f _ ih =>
    rw [Nat.succ_add]
    exact step hn A hA f (ih g)

theorem bit (h : Makes w S k D) {b : σ → Bool} (hb : b ∈ D) : Bit w S k b :=
  h.sub (Set.singleton_subset_iff.mpr hb)

end Makes

/-! ### Monotonicity for per-bit forms

For each of `Bit`, `Test`, `Digits`, `Codec.Easy`, the same names:
`mono` in cost, `widen` in gate arity, `more` inputs, `const`, `congr`, `after`
(postcompose a derivation). -/

namespace Bit
variable {b : σ → Bool}

theorem after (h : Bit w D k b) {j : ℕ} (g : Makes w S j D) : Bit w S (j+k) b :=
  g.trans h

end Bit

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DSLLogic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-! ### Decisions -/

/-! ### Structured labels -/

/-! ### Array indexing on derived values -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_Map
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

variable {G} {x y z : V}

@[refl] theorem Reach.refl (x : V) : G.Reach x x := Relation.ReflTransGen.refl

@[simp] theorem reach_refl (G : Map V) (x : V) : G.Reach x x := .refl x

end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_Disk
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

@[simp] theorem flip_root (i : Fin b) : G.flip (h.root i,0) = (h.root i,0) :=
  h.stub _ (by simp [h.terminal_root])

end Panel

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DiskWindow
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

end Window
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_GrammarSocket
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

theorem inBal_count [DecidableEq K] {s : Multiset (Socket K)} :
    InBal s ↔ ∀ k, s.count k.swap = s.count k := by
  rw [InBal, Multiset.ext]
  have H (k : Socket K) := Multiset.count_map_eq_count' Prod.swap s Prod.swap_injective k.swap
  simp only [Prod.swap_swap] at H
  simp_rw [H]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchLocal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseA
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

set_option exponentiation.threshold 6000

abbrev p := (10:ℕ)^1300

end PhaseA

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Layout
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

structure Layout (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)

variable {S S' X Y Z I K : Type}

namespace Layout

@[ext]
theorem ext {L M : Layout S X} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L = M := by
  have : L.rel = M.rel := by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl

@[simp, refl]
theorem refl (L : Layout S X) (s : S) (x : X) : L.rel s x x :=
  (L.equivalence s).refl x

theorem symm (L : Layout S X) {s : S} {x y : X} (h : L.rel s x y) : L.rel s y x :=
  (L.equivalence s).symm h

theorem trans (L : Layout S X) {s : S} {x y z : X}
    (h : L.rel s x y) (k : L.rel s y z) : L.rel s x z :=
  (L.equivalence s).trans h k

/-- Everything at a single site. -/
def atom (s : S) (X : Type) : Layout S X where
  rel t x y := t = s → x = y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨_, fun _ e => congrArg f e.symm⟩

@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl

/-- Canonical layout on trivial formats. -/
def subsingle (S X : Type) [Subsingleton X] : Layout S X where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => ⟨⟩, id, fun _ => id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x, fun _ => ⟨⟩⟩

def prod (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨fun a => ⟨L.refl s a.1, M.refl s a.2⟩,
      fun h => ⟨L.symm h.1, M.symm h.2⟩,
      fun h k => ⟨L.trans h.1 k.1, M.trans h.2 k.2⟩⟩
  separate h := Prod.ext (L.separate fun s => (h s).1) (M.separate fun s => (h s).2)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 fun s => (f s).1
    obtain ⟨y,hy⟩ := M.glue a.2 fun s => (f s).2
    exact ⟨(x,y), fun s => ⟨hx s, hy s⟩⟩

def pi {A : I → Type} (L : ∀ i, Layout S (A i)) : Layout S (∀ i, A i) where
  rel s a b := ∀ i, (L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x, fun s i => hx i s⟩

/-- Rename or merge sites. -/
def map (L : Layout S X) (f : S → S') : Layout S' X where
  rel t x y := ∀ s, f s = t → L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h := L.separate fun s => h (f s) s rfl
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x fun s => g (f s)
    exact ⟨y, fun t s e => e ▸ hy s⟩

abbrev pow (L : Layout S X) (n : ℕ) : Layout S (Fin n → X) := pi (fun _ => L)

abbrev wire (s t : S) (X : Type) := (atom s X).prod (atom t X)

variable (L : Layout S X) (M : Layout S Y)

@[simp]
theorem rel_subsingle [Subsingleton X] (s : S) (x y : X) :
    (subsingle S X).rel s x y := trivial

@[simp]
theorem rel_prod (s : S) (a b : X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl

@[simp]
theorem rel_pi {A : I → Type} (Ls : ∀ i, Layout S (A i)) (s : S) (a b : ∀ i, A i) :
    (pi Ls).rel s a b ↔ ∀ i, (Ls i).rel s (a i) (b i) := Iff.rfl

@[simp]
theorem rel_map (f : S → S') (t : S') (x y : X) :
    (L.map f).rel t x y ↔ ∀ s, f s = t → L.rel s x y := Iff.rfl

def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}

theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩

/-- A function depending only on the site `s`. -/
def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y

/-- A pure (simple) tensor: a finite product of site-local functions
times a scalar. Includes the zero tensor. -/
def Pure [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x

/-- Restriction in the direction `T` → `U`: apply a product of site-local
linear maps to `T`. For finite formats (as intended) `∑ᶠ` is just `∑`.
Using `∑ᶠ` keeps this definition independent of choices of `Fintype`s. -/
def Res (L : Layout S X) [CommSemiring K] (T : X → K)
    (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)

end Layout

/-! ## Tensor products -/

def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2

def tpi [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)

abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)

@[simp] theorem tmul_apply [Mul K] (T : X → K) (U : Y → K) (p : X × Y) :
    tmul T U p = T p.1 * U p.2 := rfl

@[simp] theorem tpi_apply [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) (x : ∀ i, A i) :
    tpi T x = ∏ i, T i (x i) := rfl

/-! ## Shared labels -/

open Classical

def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Layout_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩

/-! ## Map identities -/

@[simp] theorem map_id : L.map id = L := by
  ext s x y
  simp

@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  ext t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))

@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  ext s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩

@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  ext s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩

/-! ## Local maps -/

/-! ## Decomposition into site indices -/

def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩

/-- The actual index at one site: quotient by agreement there. -/
abbrev Leg (s : S) := Quotient (L.setoid s)

def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x

@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩

variable {L} in
def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h

variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl

theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _

instance instNonemptyLeg [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩

/-- Product decomposition, explicit when the format is nonempty. -/
def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)

@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl

/-- Decomposition over a site subset containing the support. -/
def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)

@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Price
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {S X : Type}

/-- Format size in bits. For empty (or infinite) types this defaults to 0. -/
def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)

structure Wires (S : Type) where
  E : Type
  [finE : Fintype E]
  src : E → S
  dst : E → S
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]

attribute [instance] Wires.finE Wires.finA Wires.nonempty

namespace Wires

variable (W : Wires S)

abbrev Index := ∀ i, W.alphabet i × W.alphabet i

def layout : Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)

def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K

def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)

end Wires

variable [Dist S]

/-- Exact restriction of wires costing at most `p`. -/
def Supply (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ W : Wires S, W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T

/-- Short sum of exact supplies; `r` is the log-cardinality budget (bits). -/
def ShortSupply (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → X → ℂ),
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^r ∧ (∀ i, Supply L (U i) p) ∧ T = ∑ i, U i

/-- Tensor price upper bound, via asymptotic supply. -/
def TP (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Price_Width
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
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

/-! ### Amplification -/

variable {n : ℕ}

/-! ### Short polygons -/

/-! ### Band: delivering data to a site

For network upper bounds where a site requires several inputs at once and
indices are moved among sites.
-/

variable {A B : Type}

/-- Supply the graph indicator for making `a` available at site `s`.
Used with finite `X,A`. -/
def Band (L : Layout S X) (s : S) (a : X → A) (p : ℝ) : Prop :=
  TP (L.prod (Layout.atom s A)) (fun u => if a u.1 = u.2 then 1 else 0) p

/-! ### Finiteness and closedness -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Robust_BlockSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The wire obstruction needed as input to robust pricing

`BlockObstruction` is the upstream interface. It disallows
asymptotic price savings for wires at unbounded precision, in
the block form convenient here.

Crucially, at each fixed precision and entropy we may choose
a fixed parallelism set `H` and a fixed finite approximation
alphabet of tensors; we must then have expansions for arbitrarily
many blocks using these *same* tensors.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor

/-- A saving of `δ` per copy, at precision `p` bits and entropy
budget `η` bits, for modular approximation of wires `W`.

A block consists of `H` copies of the wires. `z` is the alphabet
of tensors on this block format, with prices `price`. For each
number `k` of blocks, the approximation is a sum over some words
of length `k`. Each such word must *individually* achieve the
prescribed saving in total explicit price.

Both precision and entropy are per copy (not per block).
-/
structure BlockDiscount (W : Wires Plane) (δ : ℝ) (p : ℕ) (η : ℝ) where
  H : Type
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  I : Type
  [finI : Fintype I]
  [nonemptyI : Nonempty I]
  card_le : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H)
  z : I → (H → W.Index) → ℂ
  price : I → ℝ
  tp : ∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)
  expansion : ∀ k : ℕ, ∃ J : Finset (Fin k → I),
    (∀ f ∈ J, ∑ i, price (f i) ≤ (W.cost - δ) * k * Fintype.card H) ∧
    ∀ x : Fin k → H → W.Index, ∃ d : ℤ,
      ‖(∏ i, ∏ h, W.tensor ℂ (x i h)) -
        (∑ f ∈ J, ∏ i, z (f i) (x i)) -
        (2 : ℂ) ^ (p * k * Fintype.card H) * d‖ ≤
      ((2 : ℝ) ^ (p * k * Fintype.card H))⁻¹

attribute [instance] BlockDiscount.finH BlockDiscount.nonemptyH
  BlockDiscount.finI BlockDiscount.nonemptyI

/-- For fixed wires and positive saving, block discounts cannot exist
at all precisions and arbitrarily small entropies. -/
class BlockObstruction : Prop where
  forbid (W : Wires Plane) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ p η, 0 < η → Nonempty (BlockDiscount W δ p η)

end OAI.NumberTheory.Transcendence.Tensor
end
end


