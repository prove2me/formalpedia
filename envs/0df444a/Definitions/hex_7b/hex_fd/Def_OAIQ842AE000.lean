-- Prove2me | Definitions.hex_7b.hex_fd.Def_OAIQ842AE000
-- name    : OAIQ842AE000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:16:52.416225+00:00
-- url     : https://prove2.me/theorems/7bfd6426-7812-5b12-9d9f-046c84024b18
-- title:
--   Definitions bundle OAIQ842AE000 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2245 declarations of OpenAI's Lean: 1181 definitions, 84 inductive types or structures, 45 instances, 934 theorems and 1 other declaration. The definitions and types are `Finsupp.choose`, `Matrix.BlockStrictTriangular`, `Matrix.BlockUnitriangular`, `Matrix.blockDepth`, `Multiset.encoderOfCardBound`, `Multiset.tab`, `MvPolynomial.L1Aux.addNorm`, `MvPolynomial.hasse`, `MvPolynomial.hasseSeries`, `MvPolynomial.l1`, `MvPolynomial.radiusWeight`, `MvPolynomial.translate`, `OAI.LinearAlgebra.Unitriangular`, `OAI.LinearAlgebra.Unitriangular.UpperIndex`, `OAI.LinearAlgebra.Unitriangular.actVec`, `OAI.LinearAlgebra.Unitriangular.lastCol`, `OAI.LinearAlgebra.Unitriangular.leadingBlock`, `OAI.LinearAlgebra.Unitriangular.map`, `OAI.LinearAlgebra.Unitriangular.ofUpper`, `OAI.LinearAlgebra.Unitriangular.scale`, `OAI.LinearAlgebra.Unitriangular.snoc`, `OAI.LinearAlgebra.Unitriangular.upperEquiv`, `OAI.NumberTheory.ABC.Assembly.Fits`, `OAI.NumberTheory.ABC.Cost.Activation`, `OAI.NumberTheory.ABC.Cost.Bonus`, `OAI.NumberTheory.ABC.Cost.BoundSpec`, `OAI.NumberTheory.ABC.Cost.Data`, `OAI.NumberTheory.ABC.Cost.Data.Base`, `OAI.NumberTheory.ABC.Cost.Data.Blocks`, `OAI.NumberTheory.ABC.Cost.Data.C`, `OAI.NumberTheory.ABC.Cost.Data.DN`, `OAI.NumberTheory.ABC.Cost.Data.Decodable`, `OAI.NumberTheory.ABC.Cost.Data.InRange`, `OAI.NumberTheory.ABC.Cost.Data.MLeg`, `OAI.NumberTheory.ABC.Cost.Data.MinusN`, `OAI.NumberTheory.ABC.Cost.Data.P`, `OAI.NumberTheory.ABC.Cost.Data.PlusN`, `OAI.NumberTheory.ABC.Cost.Data.Residue`, `OAI.NumberTheory.ABC.Cost.Data.Tall`, `OAI.NumberTheory.ABC.Cost.Data.U` and 1225 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Assembly_Plan`, `ABC_Certificate`, `ABC_Cost_Bonus`, `ABC_Cost_Data`, `ABC_Cost_FinalAssembly`, `ABC_Cost_FocusAct`, `ABC_Cost_FocusDefs`, `ABC_Cost_FocusLower`, `ABC_Cost_FocusPlay`, `ABC_Cost_FocusSpec`, `ABC_Cost_MarkedResult`, `ABC_Cost_MarkedSpec`, `ABC_Cost_MarkedTensor`, `ABC_Cost_RestoreDecoder`, `ABC_Cost_RestoreRoute`, `ABC_Cost_RestoreSpec`, `ABC_Cost_RestoreTest`, `ABC_Cost_Scene`, `ABC_Cost_Stack`, `ABC_Cost_StackBoundInterface`, `ABC_Cost_StackBoundSpec`, `ABC_Cost_Tail`, `ABC_Cost_TailCuts`, `ABC_Cost_TailSpec`, `ABC_Cost_TailSplit`, `ABC_Cost_UpperCold`, `ABC_Cost_UpperDefs`, `ABC_Cost_UpperLift`, `ABC_Count_Concentration`, `ABC_Count_Encoding`, `ABC_Count_Pull`, `ABC_Count_Statement`, `ABC_Count_Tilt`, `ABC_Decoder_Block`, `ABC_Decoder_Decode`, `ABC_Decoder_Group`, `ABC_Decoder_GroupDefs`, `ABC_Decoder_Inflate`, `ABC_Decoder_JetDecode`, `ABC_Decoder_Orbit`, `ABC_Decoder_OrbitNormal`, `ABC_Decoder_OrbitWeights`, `ABC_Decoder_Packet`, `ABC_Decoder_PacketCartier`, `ABC_Decoder_PacketConstruct`, `ABC_Decoder_PacketFrame`, `ABC_Decoder_PacketStrong`, `ABC_Decoder_Root`, `ABC_Decoder_Slot`, `ABC_Decoder_SlotDefs`, `ABC_Decoder_Spec`, `ABC_Effective_Bounds`, `ABC_Effective_Controlled`, `ABC_Effective_Criterion`, `ABC_Effective_Fold_BoxScales`, `ABC_Effective_Fold_CongruentTransport`, `ABC_Effective_Fold_ElementaryMove`, `ABC_Effective_Fold_Encoding`, `ABC_Effective_Fold_ExpansionBounds`, `ABC_Effective_Fold_FoldableTransport`, `ABC_Effective_Fold_IdentityTransport`, `ABC_Effective_Fold_IntegralWord`, `ABC_Effective_Fold_Network`, `ABC_Effective_Fold_PaddedPath`, `ABC_Effective_Fold_Padding`, `ABC_Effective_Line_DegreeBound`, `ABC_Effective_Line_DerivativeBound`, `ABC_Effective_Line_DirectionalLoss`, `ABC_Effective_Line_Division`, `ABC_Effective_Line_FrobeniusEstimate`, `ABC_Effective_Line_FrobeniusExtraction`, `ABC_Effective_Line_GaussDerivation`, `ABC_Effective_Line_GenericSpan`, `ABC_Effective_Line_Saturation`, `ABC_Effective_Line_Specialization`, `ABC_Effective_Line_Statement`, `ABC_Effective_Line_Tangent`, `ABC_Effective_Line_TangentSupport`, `ABC_Effective_Line_TranslatedGaussNorm`, `ABC_Effective_Line_ValuationBounds`, `ABC_Effective_Line_ValuationInduction`, `ABC_Effective_Line_ValuedZeroEstimate`, `ABC_Effective_Params`, `ABC_Effective_Price_Obstruction`, `ABC_Effective_Rational_Case`, `ABC_Effective_Rational_Replacement`, `ABC_Effective_Statement`, `ABC_HeightPrice_Glue`, `ABC_HeightPrice_Offers`, `ABC_HeightPrice_Patched`, `ABC_HeightPrice_Spec`, `ABC_Homogeneous`, `ABC_Polar_DualAction`, `ABC_Polar_DualPairing`, `ABC_Polar_DualPrimitives`, `ABC_Polar_DualPull`, `ABC_Polar_DualPush`, `ABC_Polar_DualTransfer`, `ABC_Polar_DualWittAction`, `ABC_Polar_LinearCube`, `ABC_Polar_LinearRecurrence`, `ABC_Polar_LinearStatement`, `ABC_Polar_Moments`, `ABC_Polar_Retraction`, `ABC_Polar_RetractionDigit`, `ABC_Polar_RetractionDilate`, `ABC_Polar_RetractionExtend`, `ABC_Polar_RetractionSlot`, `ABC_Polar_RetractionTriangular`, `ABC_Polar_Statement`, `ABC_Probes`, `ABC_Rational_Base`, `ABC_Rational_Directions`, `ABC_Rational_Form`, `ABC_Rational_Probe`, `ABC_Rational_ProbesCodes`, `ABC_Rational_ProbesDigits`, `ABC_Rational_ProbesDivisor`, `ABC_Rational_ProbesGrouping`, `ABC_Rational_ProbesRecord`, `ABC_Rational_Representatives`, `ABC_Rational_ResidualCondition`, `ABC_Rational_ResidualLemma`, `ABC_Rational_Saving`, `ABC_Rational_Splitting`, `ABC_Residual_Formal`, `ABC_Scale`, `ABC_Seed`, `ABC_Split_Core`, `ABC_Split_Displacement`, `ABC_Split_Encode`, `ABC_Split_Pairing`, `ABC_Split_Rect`, `ABC_Split_Taylor`, `ABC_Transport_BoxArithmetic`, `ABC_Transport_BoxDilation`, `ABC_Transport_BoxSpec`, `ABC_Transport_BoxWord`, `ABC_Transport_Core`, `ABC_Transport_Defs`, `ABC_Transport_ExpansionPath`, `ABC_Transport_ExpansionSchedule`, `ABC_Transport_Good`, `ABC_Transport_HermiteLeakage`, `ABC_Transport_HermiteMain`, `ABC_Transport_HermiteMatrix`, `ABC_Transport_Match`, `ABC_Transport_Matrix`, `ABC_Transport_Ride`, `ABC_Transport_Shuttle`, `ABC_Vanishing_Bounds`, `ABC_Vanishing_Extract`, `ABC_Vanishing_Shear`, `ABC_Vanishing_Stability`, `ABC_Vanishing_Statement`, `ABC_Witt_AxisPowers`, `ABC_Witt_Basic`, `ABC_Witt_Bounds`, `ABC_Witt_Defs`, `ABC_Witt_Determinant`, `ABC_Witt_Eval`, `ABC_Witt_JetBasic`, `ABC_Witt_Ops`, `ABC_Witt_Translate`, `ABC_Witt_TranslateBounds`, `ABC_Witt_Vec`, `ABC_Witt_Weight`, `ABC_Witt_WeightsBasic`, `ABC_Witt_WeightsCoeffL`, `ABC_Witt_WeightsSubst`, `ABC_Witt_WeightsSupport`, `ABC_Zero_Tangent`, `AdditivePolynomial`, `ExtendedRiemannHypothesis_Price_Arch`, `ExtendedRiemannHypothesis_Price_Basic`, `ExtendedRiemannHypothesis_Price_BlockRestrictions`, `ExtendedRiemannHypothesis_Price_Defs`, `ExtendedRiemannHypothesis_Price_Direct`, `ExtendedRiemannHypothesis_Price_Envelope_Admissible`, `ExtendedRiemannHypothesis_Price_Envelope_Cost`, `ExtendedRiemannHypothesis_Price_Envelope_Extract`, `ExtendedRiemannHypothesis_Price_Envelope_Hull`, `ExtendedRiemannHypothesis_Price_Envelope_Minorant`, `ExtendedRiemannHypothesis_Price_Envelope_Score`, `ExtendedRiemannHypothesis_Price_Envelope_Wire`, `ExtendedRiemannHypothesis_Price_FlexTopology`, `ExtendedRiemannHypothesis_Price_Height_Amp`, `ExtendedRiemannHypothesis_Price_Height_Spec`, `ExtendedRiemannHypothesis_Price_IRes`, `ExtendedRiemannHypothesis_Price_IResAPI`, `ExtendedRiemannHypothesis_Price_ProductFormula`, `ExtendedRiemannHypothesis_Price_Restrict`, `ExtendedRiemannHypothesis_Price_Soft`, `ExtendedRiemannHypothesis_Price_Sum`, `ExtendedRiemannHypothesis_Price_View_API`, `ExtendedRiemannHypothesis_Price_View_Basic`, `ExtendedRiemannHypothesis_Price_View_Defs`, `LogValuation_Basic`, `LogValuation_Gauss`, `Transcendence_Arith_Adelic_Defs`, `Transcendence_Arith_Gauge_Basic`, `Transcendence_Arith_Gauge_Defs`, `Transcendence_Arith_Gauge_NF`, `Transcendence_Arith_Place_Approx`, `Transcendence_Arith_Place_Budget`, `Transcendence_Arith_Place_Defs`, `Transcendence_Arith_Place_Padic`, `Transcendence_Arith_Place_Product`, `Transcendence_Arith_Place_Value`, `Transcendence_Arith_Scl_Pack`, `Transcendence_Arith_Scl_Rules`, `Transcendence_MatrixApprox_Basic`, `Transcendence_MatrixApprox_Defs`, `Transcendence_MatrixApprox_Factor`, `Transcendence_MatrixApprox_PiKronecker`, `Transcendence_Schanuel_TensorPrice_Tensor`, `Transcendence_Schanuel_ThermalPrice_Eigenvector`, `Transcendence_Shared_GaussianAbsolute`, `Transcendence_Shared_Matrix_BlockUnitriangular`, `Transcendence_Shared_MvPolynomial_Coefficient`, `Transcendence_Shared_MvPolynomial_Hasse`, `Transcendence_Shared_MvPolynomial_Norm`, `Transcendence_Shared_MvPolynomial_Sum`, `Transcendence_Shared_MvPolynomial_Support`, `Transcendence_Shared_PolyAction_Coords`, `Transcendence_Shared_PolyAction_Defs`, `Transcendence_Shared_Rank`, `Transcendence_Tensor_Diagonal_GrammarSocket`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Flat_Defs`, `Transcendence_Tensor_Flat_Geometry`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Layout_Basic`, `Transcendence_Tensor_Layout_Restrictions`, `Transcendence_Tensor_Price`, `Transcendence_Tensor_Price_Basic`, `Transcendence_Tensor_Price_Sums`, `Unitriangular_Basic`.
--
--   **Imports.** It imports the published bundles `Def_ABCEffective` and `Def_ABCRadical`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ842AE003`, `OAIQ842AE004`, `OAIQ842AE005`, `OAIQ842AE006` and `OAIQ842AE007`; the statements `OAI_NumberTheory_ABC_Assembly_masked_decode`, `OAI.NumberTheory.ABC.Assembly.masked_decode_q842`, `OAI_NumberTheory_ABC_Assembly_packet_aspect`, `OAI.NumberTheory.ABC.Assembly.packet_aspect_q842`, `OAI_NumberTheory_ABC_Assembly_packet_size`, `OAI.NumberTheory.ABC.Assembly.packet_size_q842`, `OAI_NumberTheory_ABC_Assembly_split_of_composition`, `OAI.NumberTheory.ABC.Assembly.split_of_composition_q842`, `OAI_NumberTheory_ABC_Cost_Data_height_bound`, `OAI.NumberTheory.ABC.Cost.Data.height_bound_q842`, `OAI_NumberTheory_ABC_Cost_Data_layout_supp`, `OAI.NumberTheory.ABC.Cost.Data.layout_supp_q842`, `OAI_NumberTheory_ABC_Cost_Final_width`, `OAI.NumberTheory.ABC.Cost.Final.width_q842`, `OAI_NumberTheory_ABC_Cost_Scene_sites_nonempty`, `OAI.NumberTheory.ABC.Cost.Scene.sites_nonempty_q842`, `OAI_NumberTheory_ABC_Cost_boundSpec`, `OAI.NumberTheory.ABC.Cost.boundSpec_q842`, `OAI_NumberTheory_ABC_Cost_price_jump`, `OAI.NumberTheory.ABC.Cost.price_jump_q842`, `OAI_NumberTheory_ABC_Cost_prices`, `OAI.NumberTheory.ABC.Cost.prices_q842`, `OAI_NumberTheory_ABC_Decoder_central_comm`, `OAI.NumberTheory.ABC.Decoder.central_comm_q842`, `OAI_NumberTheory_ABC_Decoder_decoder`, `OAI.NumberTheory.ABC.Decoder.decoder_q842`, `OAI_NumberTheory_ABC_Decoder_simple_add`, `OAI.NumberTheory.ABC.Decoder.simple_add_q842`, `OAI_NumberTheory_ABC_Effective_Assembly_criterion_of_transport`, `OAI.NumberTheory.ABC.Effective.Assembly.criterion_of_transport_q842`, `OAI_NumberTheory_ABC_Effective_Fold_FamilyTrip_leftTranslate`, `OAI.NumberTheory.ABC.Effective.Fold.FamilyTrip.leftTranslate_q842`, `OAI_NumberTheory_ABC_Effective_Fold_FamilyTrip_of_trip`, `OAI.NumberTheory.ABC.Effective.Fold.FamilyTrip.of_trip_q842`, `OAI_NumberTheory_ABC_Effective_Fold_IdTrip_batch`, `OAI.NumberTheory.ABC.Effective.Fold.IdTrip.batch_q842`, `OAI_NumberTheory_ABC_Effective_Fold_IdTrip_mono`, `OAI.NumberTheory.ABC.Effective.Fold.IdTrip.mono_q842`, `OAI_NumberTheory_ABC_Effective_Fold_IdTrip_refl`, `OAI.NumberTheory.ABC.Effective.Fold.IdTrip.refl_q842`, `OAI_NumberTheory_ABC_Effective_Fold_IdTrip_rematch`, `OAI.NumberTheory.ABC.Effective.Fold.IdTrip.rematch_q842`, `OAI_NumberTheory_ABC_Effective_Fold_IdTrip_trans`, `OAI.NumberTheory.ABC.Effective.Fold.IdTrip.trans_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_affordable`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.affordable_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_canMove`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.canMove_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_ec70722_1642_1_505`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_505_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_fits_node`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.fits_node_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_move`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.move_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Pad_wrap`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.wrap_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_realize`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.realize_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Tiny_inv`, `OAI.NumberTheory.ABC.Effective.Fold.Tiny.inv_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Tiny_mono`, `OAI.NumberTheory.ABC.Effective.Fold.Tiny.mono_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Tiny_mul`, `OAI.NumberTheory.ABC.Effective.Fold.Tiny.mul_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Tiny_simple`, `OAI.NumberTheory.ABC.Effective.Fold.Tiny.simple_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Tiny_word`, `OAI.NumberTheory.ABC.Effective.Fold.Tiny.word_q842`, `OAI_NumberTheory_ABC_Effective_Fold_card`, `OAI.NumberTheory.ABC.Effective.Fold.card_q842`, `OAI_NumberTheory_ABC_Effective_Fold_exists_pad`, `OAI.NumberTheory.ABC.Effective.Fold.exists_pad_q842`, `OAI_NumberTheory_ABC_Effective_Fold_hermite_idTrip`, `OAI.NumberTheory.ABC.Effective.Fold.hermite_idTrip_q842`, `OAI_NumberTheory_ABC_Effective_Fold_initial_match`, `OAI.NumberTheory.ABC.Effective.Fold.initial_match_q842`, `OAI_NumberTheory_ABC_Effective_Fold_letter`, `OAI.NumberTheory.ABC.Effective.Fold.letter_q842`, `OAI_NumberTheory_ABC_Effective_Fold_repair`, `OAI.NumberTheory.ABC.Effective.Fold.repair_q842`, `OAI_NumberTheory_ABC_Effective_Fold_stable`, `OAI.NumberTheory.ABC.Effective.Fold.stable_q842`, `OAI_NumberTheory_ABC_Effective_Params_H_pos`, `OAI.NumberTheory.ABC.Effective.Params.H_pos_q842`, `OAI_NumberTheory_ABC_Effective_Params_T_lo`, `OAI.NumberTheory.ABC.Effective.Params.T_lo_q842`, `OAI_NumberTheory_ABC_Effective_Params_X_pos`, `OAI.NumberTheory.ABC.Effective.Params.X_pos_q842`, `OAI_NumberTheory_ABC_Effective_Params_bounds`, `OAI.NumberTheory.ABC.Effective.Params.bounds_q842`, `OAI_NumberTheory_ABC_Effective_Params_k_le_X`, `OAI.NumberTheory.ABC.Effective.Params.k_le_X_q842`, `OAI_NumberTheory_ABC_Effective_Params_one_le_X`, `OAI.NumberTheory.ABC.Effective.Params.one_le_X_q842`, `OAI_NumberTheory_ABC_Effective_Params_one_le_k`, `OAI.NumberTheory.ABC.Effective.Params.one_le_k_q842`, `OAI_NumberTheory_ABC_Effective_Params_prime`, `OAI_NumberTheory_ABC_Effective_Params_prime_hi`, `OAI.NumberTheory.ABC.Effective.Params.prime_hi_q842`, `OAI_NumberTheory_ABC_Effective_Params_prime_lo`, `OAI.NumberTheory.ABC.Effective.Params.prime_lo_q842`, `OAI.NumberTheory.ABC.Effective.Params.prime_q842`, `OAI_NumberTheory_ABC_Effective_Params_primes_card`, `OAI.NumberTheory.ABC.Effective.Params.primes_card_q842`, `OAI_NumberTheory_ABC_Effective_Params_s_le_k`, `OAI.NumberTheory.ABC.Effective.Params.s_le_k_q842`, `OAI_NumberTheory_ABC_Effective_Params_small_mod`, `OAI.NumberTheory.ABC.Effective.Params.small_mod_q842`, `OAI_NumberTheory_ABC_Effective_Params_tiny_box`, `OAI.NumberTheory.ABC.Effective.Params.tiny_box_q842`, `OAI_NumberTheory_ABC_Effective_Params_two_le_Q`, `OAI.NumberTheory.ABC.Effective.Params.two_le_Q_q842`, `OAI_NumberTheory_ABC_Effective_Price_height_gap`, `OAI.NumberTheory.ABC.Effective.Price.height_gap_q842`, `OAI_NumberTheory_ABC_Effective_Price_tall_height`, `OAI.NumberTheory.ABC.Effective.Price.tall_height_q842`, `OAI_NumberTheory_ABC_Effective_Price_transfer`, `OAI_NumberTheory_ABC_Effective_Price_transfer_cost_le_card_primes`, `OAI.NumberTheory.ABC.Effective.Price.transfer_cost_le_card_primes_q842`, `OAI.NumberTheory.ABC.Effective.Price.transfer_q842`, `OAI_NumberTheory_ABC_Effective_Rational_log_radical_bound_of_nonvanishing`, `OAI.NumberTheory.ABC.Effective.Rational.log_radical_bound_of_nonvanishing_q842`, `OAI_NumberTheory_ABC_Polar_polar`, `OAI.NumberTheory.ABC.Polar.polar_q842`, `OAI_NumberTheory_ABC_Polar_signs`, `OAI.NumberTheory.ABC.Polar.signs_q842`, `OAI_NumberTheory_ABC_Scale_N_pos`, `OAI.NumberTheory.ABC.Scale.N_pos_q842`, `OAI_NumberTheory_ABC_Scale_a_le`, `OAI.NumberTheory.ABC.Scale.a_le_q842`, `OAI_NumberTheory_ABC_Scale_a_pos`, `OAI.NumberTheory.ABC.Scale.a_pos_q842`, `OAI_NumberTheory_ABC_Scale_log_N_le`, `OAI.NumberTheory.ABC.Scale.log_N_le_q842`, `OAI_NumberTheory_ABC_Scale_mstar_le`, `OAI.NumberTheory.ABC.Scale.mstar_le_q842`, `OAI_NumberTheory_ABC_Scale_mstar_pos`, `OAI.NumberTheory.ABC.Scale.mstar_pos_q842`, `OAI_NumberTheory_ABC_Transport_BoxAux_Scales_of_ge`, `OAI.NumberTheory.ABC.Transport.BoxAux.Scales.of_ge_q842`, `OAI_NumberTheory_ABC_Transport_BoxAux_bound_dil_sub`, `OAI.NumberTheory.ABC.Transport.BoxAux.bound_dil_sub_q842`, `OAI_NumberTheory_ABC_Transport_Box_card_bound`, `OAI.NumberTheory.ABC.Transport.Box.card_bound_q842`, `OAI_NumberTheory_ABC_Transport_Box_match_right`, `OAI.NumberTheory.ABC.Transport.Box.match_right_q842`, `OAI_NumberTheory_ABC_Transport_EvenFibers_comp`, `OAI.NumberTheory.ABC.Transport.EvenFibers.comp_q842`, `OAI_NumberTheory_ABC_Transport_EvenFibers_exists_of_dvd`, `OAI.NumberTheory.ABC.Transport.EvenFibers.exists_of_dvd_q842`, `OAI_NumberTheory_ABC_Transport_EvenFibers_fst`, `OAI.NumberTheory.ABC.Transport.EvenFibers.fst_q842`, `OAI_NumberTheory_ABC_Transport_EvenFibers_snd`, `OAI.NumberTheory.ABC.Transport.EvenFibers.snd_q842`, `OAI_NumberTheory_ABC_Transport_Hermite_choose_parameters`, `OAI.NumberTheory.ABC.Transport.Hermite.choose_parameters_q842`, `OAI_NumberTheory_ABC_Transport_Routing_Shuttle_enlarge`, `OAI.NumberTheory.ABC.Transport.Routing.Shuttle.enlarge_q842`, `OAI_NumberTheory_ABC_Transport_Routing_Shuttle_leftTranslate`, `OAI.NumberTheory.ABC.Transport.Routing.Shuttle.leftTranslate_q842`, `OAI_NumberTheory_ABC_Transport_Routing_Shuttle_of_match`, `OAI.NumberTheory.ABC.Transport.Routing.Shuttle.of_match_q842`, `OAI_NumberTheory_ABC_Transport_Routing_Shuttle_symm`, `OAI.NumberTheory.ABC.Transport.Routing.Shuttle.symm_q842`, `OAI_NumberTheory_ABC_Transport_Routing_Shuttle_trans_same`, `OAI.NumberTheory.ABC.Transport.Routing.Shuttle.trans_same_q842`, `OAI_NumberTheory_ABC_Transport_boxTheorems`, `OAI.NumberTheory.ABC.Transport.boxTheorems_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natNLe`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_L_neg`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kinv`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_abs_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_neg_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_liftLe`, `OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_liftLt` and `OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842`; the proofs of `OAI_NumberTheory_ABC_Assembly_masked_decode`, `OAI.NumberTheory.ABC.Assembly.masked_decode_q842`, `OAI_NumberTheory_ABC_Assembly_packet_aspect`, `OAI.NumberTheory.ABC.Assembly.packet_aspect_q842`, `OAI_NumberTheory_ABC_Assembly_packet_size`, `OAI.NumberTheory.ABC.Assembly.packet_size_q842`, `OAI_NumberTheory_ABC_Assembly_split_of_composition`, `OAI.NumberTheory.ABC.Assembly.split_of_composition_q842`, `OAI_NumberTheory_ABC_Cost_Data_height_bound`, `OAI.NumberTheory.ABC.Cost.Data.height_bound_q842`, `OAI_NumberTheory_ABC_Cost_Data_layout_supp`, `OAI.NumberTheory.ABC.Cost.Data.layout_supp_q842`, `OAI_NumberTheory_ABC_Cost_Scene_sites_nonempty`, `OAI.NumberTheory.ABC.Cost.Scene.sites_nonempty_q842`, `OAI_NumberTheory_ABC_Decoder_central_comm`, `OAI.NumberTheory.ABC.Decoder.central_comm_q842`, `OAI_NumberTheory_ABC_Decoder_simple_add`, `OAI.NumberTheory.ABC.Decoder.simple_add_q842`, `OAI_NumberTheory_ABC_Effective_Fold_FamilyTrip_leftTranslate`, `OAI.NumberTheory.ABC.Effective.Fold.FamilyTrip.leftTranslate_q842`, `OAI_NumberTheory_ABC_Effective_Fold_FamilyTrip_of_trip`, `OAI.NumberTheory.ABC.Effective.Fold.FamilyTrip.of_trip_q842`, `OAI_NumberTheory_ABC_Effective_Fold_IdTrip_batch`, `OAI.NumberTheory.ABC.Effective.Fold.IdTrip.batch_q842`, `OAI_NumberTheory_ABC_Effective_Fold_IdTrip_mono`, `OAI.NumberTheory.ABC.Effective.Fold.IdTrip.mono_q842`, `OAI_NumberTheory_ABC_Effective_Fold_IdTrip_refl`, `OAI.NumberTheory.ABC.Effective.Fold.IdTrip.refl_q842`, `OAI_NumberTheory_ABC_Effective_Fold_IdTrip_rematch`, `OAI.NumberTheory.ABC.Effective.Fold.IdTrip.rematch_q842`, `OAI_NumberTheory_ABC_Effective_Fold_IdTrip_trans`, `OAI.NumberTheory.ABC.Effective.Fold.IdTrip.trans_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Tiny_inv`, `OAI.NumberTheory.ABC.Effective.Fold.Tiny.inv_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Tiny_mono`, `OAI.NumberTheory.ABC.Effective.Fold.Tiny.mono_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Tiny_mul`, `OAI.NumberTheory.ABC.Effective.Fold.Tiny.mul_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Tiny_simple`, `OAI.NumberTheory.ABC.Effective.Fold.Tiny.simple_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Tiny_word`, `OAI.NumberTheory.ABC.Effective.Fold.Tiny.word_q842`, `OAI_NumberTheory_ABC_Effective_Params_H_pos`, `OAI.NumberTheory.ABC.Effective.Params.H_pos_q842`, `OAI_NumberTheory_ABC_Effective_Params_T_lo`, `OAI.NumberTheory.ABC.Effective.Params.T_lo_q842`, `OAI_NumberTheory_ABC_Effective_Params_X_pos`, `OAI.NumberTheory.ABC.Effective.Params.X_pos_q842`, `OAI_NumberTheory_ABC_Effective_Params_bounds`, `OAI.NumberTheory.ABC.Effective.Params.bounds_q842`, `OAI_NumberTheory_ABC_Effective_Params_k_le_X`, `OAI.NumberTheory.ABC.Effective.Params.k_le_X_q842`, `OAI_NumberTheory_ABC_Effective_Params_one_le_X`, `OAI.NumberTheory.ABC.Effective.Params.one_le_X_q842`, `OAI_NumberTheory_ABC_Effective_Params_one_le_k`, `OAI.NumberTheory.ABC.Effective.Params.one_le_k_q842`, `OAI_NumberTheory_ABC_Effective_Params_prime`, `OAI_NumberTheory_ABC_Effective_Params_prime_hi`, `OAI.NumberTheory.ABC.Effective.Params.prime_hi_q842`, `OAI_NumberTheory_ABC_Effective_Params_prime_lo`, `OAI.NumberTheory.ABC.Effective.Params.prime_lo_q842`, `OAI.NumberTheory.ABC.Effective.Params.prime_q842`, `OAI_NumberTheory_ABC_Effective_Params_primes_card`, `OAI.NumberTheory.ABC.Effective.Params.primes_card_q842`, `OAI_NumberTheory_ABC_Effective_Params_s_le_k`, `OAI.NumberTheory.ABC.Effective.Params.s_le_k_q842`, `OAI_NumberTheory_ABC_Effective_Params_small_mod`, `OAI.NumberTheory.ABC.Effective.Params.small_mod_q842`, `OAI_NumberTheory_ABC_Effective_Params_tiny_box`, `OAI.NumberTheory.ABC.Effective.Params.tiny_box_q842`, `OAI_NumberTheory_ABC_Effective_Params_two_le_Q`, `OAI.NumberTheory.ABC.Effective.Params.two_le_Q_q842`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers`, `OAI.NumberTheory.ABC.Effective.primrec_optimum`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI_NumberTheory_ABC_Polar_signs`, `OAI.NumberTheory.ABC.Polar.signs_q842`, `OAI_NumberTheory_ABC_Scale_N_pos`, `OAI.NumberTheory.ABC.Scale.N_pos_q842`, `OAI_NumberTheory_ABC_Scale_a_le`, `OAI.NumberTheory.ABC.Scale.a_le_q842`, `OAI_NumberTheory_ABC_Scale_a_pos`, `OAI.NumberTheory.ABC.Scale.a_pos_q842`, `OAI_NumberTheory_ABC_Scale_log_N_le`, `OAI.NumberTheory.ABC.Scale.log_N_le_q842`, `OAI_NumberTheory_ABC_Scale_mstar_le`, `OAI.NumberTheory.ABC.Scale.mstar_le_q842`, `OAI_NumberTheory_ABC_Scale_mstar_pos`, `OAI.NumberTheory.ABC.Scale.mstar_pos_q842`, `OAI_NumberTheory_ABC_Transport_BoxAux_Scales_of_ge`, `OAI.NumberTheory.ABC.Transport.BoxAux.Scales.of_ge_q842`, `OAI_NumberTheory_ABC_Transport_BoxAux_bound_dil_sub`, `OAI.NumberTheory.ABC.Transport.BoxAux.bound_dil_sub_q842`, `OAI_NumberTheory_ABC_Transport_Box_card_bound`, `OAI.NumberTheory.ABC.Transport.Box.card_bound_q842`, `OAI_NumberTheory_ABC_Transport_EvenFibers_comp`, `OAI.NumberTheory.ABC.Transport.EvenFibers.comp_q842`, `OAI_NumberTheory_ABC_Transport_EvenFibers_exists_of_dvd`, `OAI.NumberTheory.ABC.Transport.EvenFibers.exists_of_dvd_q842`, `OAI_NumberTheory_ABC_Transport_EvenFibers_fst`, `OAI.NumberTheory.ABC.Transport.EvenFibers.fst_q842`, `OAI_NumberTheory_ABC_Transport_EvenFibers_snd`, `OAI.NumberTheory.ABC.Transport.EvenFibers.snd_q842`, `OAI_NumberTheory_ABC_Transport_Hermite_choose_parameters`, `OAI.NumberTheory.ABC.Transport.Hermite.choose_parameters_q842`, `OAI_NumberTheory_ABC_Transport_Routing_Shuttle_enlarge`, `OAI.NumberTheory.ABC.Transport.Routing.Shuttle.enlarge_q842`, `OAI_NumberTheory_ABC_Transport_Routing_Shuttle_leftTranslate`, `OAI.NumberTheory.ABC.Transport.Routing.Shuttle.leftTranslate_q842`, `OAI_NumberTheory_ABC_Transport_Routing_Shuttle_of_match`, `OAI.NumberTheory.ABC.Transport.Routing.Shuttle.of_match_q842`, `OAI_NumberTheory_ABC_Transport_Routing_Shuttle_symm`, `OAI.NumberTheory.ABC.Transport.Routing.Shuttle.symm_q842`, `OAI_NumberTheory_ABC_Transport_Routing_Shuttle_trans_same`, `OAI.NumberTheory.ABC.Transport.Routing.Shuttle.trans_same_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natNLe`, `OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_L_neg`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kinv`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_abs_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_neg_rule`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_liftLe`, `OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842`, `OAI_NumberTheory_Transcendence_Arith_Scl_liftLt`, `OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_optionElim`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.optionElim_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sumElim`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.sumElim_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_test_zero`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.test_zero_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_sum_mask` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.sum_mask_q842`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.ToMulBot
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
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
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop
import Definitions.hex_3d.hex_0e.Def_ABCEffective
import Definitions.hex_bf.hex_e6.Def_ABCRadical

section
-- module Solutions.OAIQ842AE.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
/-- Mathlib d13f23b's `MvPolynomial.monomial_mul_monomial`; ours is `MvPolynomial.monomial_mul`. -/
theorem _root_.MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ}
    {a b : R} : MvPolynomial.monomial s a * MvPolynomial.monomial s' b =
      MvPolynomial.monomial (s + s') (a * b) := MvPolynomial.monomial_mul
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_Moments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moment conditions for equivariant polarization

See `polar:moments` and `polar:signs` in §5.
-/

section
namespace OAI.NumberTheory.ABC.Polar

open Fintype

/-- Second and fourth moment conditions on the rows of an integral matrix. -/
structure Moments {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℤ) : Prop where
  second (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 2 = card I * ∑ j, v j ^ 2
  fourth (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j, v j ^ 2) ^ 2

/-- Existence of sign matrices satisfying the moment conditions. -/
def SignsStatement : Prop :=
  ∀ Q : ℕ, 2 ≤ Q → (∃ b : ℕ, Q = 2 ^ b) → ∀ (J : Type) [Fintype J] (n : ℕ),
    card J ≤ Q → Q ^ 2 ∣ n →
    ∃ A : Fin n → J → ℤ, (∀ i j, |A i j| = 1) ∧ Moments A

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ842AE.ABC_Scale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scale of the finite obstruction

We fix the parameters of Theorem 'Finite obstruction' explicitly using a
single scale `S`. The number of channels `n` can be chosen later and can be
arbitrarily large for fixed `S`. In the classical abc proof, `S` need be only
exponential in the inverse of the radical deficit.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC

/-- Master scale `S` and number of channels `n`. -/
structure Scale where
  /-- Upper bound on initial parameters such as Witt length. -/
  S : ℝ
  hS : 10 ^ 10 ≤ S
  /-- Number of channels. -/
  n : ℕ
  hn : 1 ≤ n

namespace Scale

variable (σ : Scale)

/-- Certificate degree factor. -/
def Cstar : ℝ := σ.S ^ 2

/-- Jet radius factor. -/
def rho : ℝ := 1 / σ.S ^ 3

/-- Local saving factor. -/
def zeta : ℝ := 1 / σ.S

/-- Input mask budget. -/
def B : ℝ := σ.S ^ 200

/-- Number of tests in activation up to this size. -/
def mstar : ℕ := ⌈Real.exp (100 * σ.n * σ.B)⌉₊

/-- Required separation of heights. -/
def separation : ℝ := 1 + 64 * σ.mstar / σ.zeta

/-- List length. -/
def N : ℕ := ⌈Real.exp (1000 * σ.n * σ.B)⌉₊

/-- Degree per-channel conversion (polarization). -/
def gamma : ℝ := 1 / σ.S ^ 3

/-- Packet aperture. -/
def a : ℝ := 1 / σ.S ^ 7

/-- Tolerated fraction of unrestricted channels. -/
def beta : ℝ := 1 / σ.S ^ 10

/-- Initial leakage exponent. -/
def lam : ℝ := 1 / σ.S ^ 5

/-- Follow-on leakage exponent. -/
def kappa : ℝ := σ.S ^ 11

/-- Output mask budget multiplier. -/
def cmask : ℝ := σ.S ^ 20

end Scale
end OAI.NumberTheory.ABC
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Seed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inputs for the finite obstruction
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC

/-- Small integer vectors at separated heights, as in Theorem
'Finite obstruction' (i), at scale `σ`. We choose a power of two `Q`
big enough for polarization, and `σ.n` divisible by `Q^2`. There is no
upper bound on `Q` or `n`; in particular `k` can be fixed before these. -/
structure Seed (σ : Scale) where
  /-- Witt length. -/
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  /-- Dimension of the integer-vector input. -/
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  /-- Power of two big enough for the sign design. -/
  Q : ℕ
  two_le_Q : 2 ≤ Q
  power_two : ∃ l : ℕ, Q = 2 ^ l
  card_le_Q : Fintype.card Axis ≤ Q
  n_mult : Q ^ 2 ∣ σ.n
  /-- Digit parameter. -/
  k : ℝ
  k_lo : Real.exp (σ.S ^ 225) ≤ k
  /-- Integer inputs. -/
  z : Fin σ.N → Axis → ℤ
  /-- Heights. -/
  H : Fin σ.N → ℝ
  H_ge_sq : ∀ i, k ^ 2 ≤ H i
  H_ge_log : ∀ i, k * Real.log (Fintype.card Axis) ≤ H i
  H_sep : ∀ i j, i < j → σ.separation * H i ≤ H j
  small : ∀ i x, |(z i x : ℝ)| ≤ Real.exp (2 * H i / k)

attribute [instance] Seed.axisFin Seed.axisDec Seed.axisNe

end OAI.NumberTheory.ABC
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Assembly_Plan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Route planning for assembly

All these choices can be made in terms of the seed alone, before choosing
the probes.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Assembly

variable {σ : Scale}

/-- Compatible multiplicity parameters, with subexponential growth
in `T`. (The square is just a convenient polynomial.) -/
structure Fits (σ : Scale) (T q : ℕ) : Prop where
  two_le_q : 2 ≤ q
  q_le : q ≤ T ^ 2
  lo : σ.gamma * σ.n * q ≤ T
  hi : (T : ℝ) ≤ 2 * σ.gamma * σ.n * q

end OAI.NumberTheory.ABC.Assembly
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Vec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A wrapper around truncated Witt vectors

Mathlib's truncated Witt vectors are definitionally ordinary functions,
so truncated Witt vector operations and pointwise operations (and the
operations for different primes) coexist on defeq types. Our wrapper is a
structure, and the ring operations are kept opaque. We provide explicit
maps on coefficients, a quotient map from the infinite Witt vectors
and a ring equivalence back to Mathlib's type.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

/-- Truncated Witt vectors of length `s`. -/
structure W (p s : ℕ) (R : Type*) where
  slot : Fin s → R

namespace W

variable {p s : ℕ} {R S : Type*}

@[ext] theorem ext {x y : W p s R} (h : ∀ j, x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)

/-- Forgetful equivalence with Mathlib. -/
def mathEquiv : W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot, fun x => mk fun j => x.coeff j, fun _ => rfl, fun _ => rfl⟩

variable [Fact p.Prime] [CommRing R] [CommRing S]

/-- Opaque implementation to avoid unfolding Witt operations. -/
opaque setup : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y } :=
  ⟨mathEquiv.commRing, fun _ _ => rfl, fun _ _ => rfl⟩

instance instCommRing : CommRing (W p s R) := setup.val

/-- Ring equivalence with Mathlib. -/
def mathRingEquiv : W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2

/-- Quotient map from full Witt vectors. -/
def ofFull : WittVector p R →+* W p s R :=
  mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)

@[simp] theorem slot_ofFull (x : WittVector p R) (j : Fin s) :
    (ofFull x).slot j = x.coeff j := rfl

theorem ofFull_surjective : Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)


/-- A constructor for homomorphisms out of `W`. -/
def ofDesc (f : W p s R → S) (g : WittVector p R →+* S)
    (h : ∀ x, f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull, h, map_one]
  map_zero' := by rw [← map_zero ofFull, h, map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add, h, map_add, h, h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul, h, map_mul, h, h]

/-- Apply a ring map slot-wise. -/
def map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    W p s R →+* W p s S :=
  ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f : R →+* S)))
    (by intro x; ext j; simp)

/-- Base slot as a ring homomorphism. -/
def base [NeZero s] : W p s R →+* R :=
  ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)


/-- Teichmüller lift. -/
def teich : R →*₀ W p s R := {
  ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
  map_zero' := by simp }

/-- Truncate to shorter length. -/
def trunc {t : ℕ} (h : t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)

/-- Lower bound for the index of the first nonzero slot. -/
def Starts (n : ℕ) (x : W p s R) : Prop :=
  ∀ j : Fin s, j.val < n → x.slot j = 0

@[simp] theorem slot_zero (j : Fin s) : (0 : W p s R).slot j = 0 := by
  rw [← map_zero ofFull, slot_ofFull, WittVector.zero_coeff]

@[simp] theorem slot_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (x : W p s R) (j : Fin s) :
    (map f x).slot j = f (x.slot j) := rfl

theorem base_apply [NeZero s] (x : W p s R) : base x = x.slot 0 := rfl

@[simp] theorem slot_teich (r : R) (j : Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by
  change (WittVector.teichmuller p r).coeff j.val = _
  cases j.val <;> simp

@[simp] theorem slot_trunc {t : ℕ} (h : t ≤ s) (x : W p s R) (j : Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl

end W
end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Weight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Support conditions and real-weighted polynomials

In particular `Deg` gives a weighted degree bound and `High` a condition
of vanishing through some weight. All predicates below are definitionally
membership in `MvPolynomial.restrictSupport` for the corresponding set.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R : Type*} [CommSemiring R]

/-- Predicate holds on every monomial in the support. -/
def OnSupp (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support, P m

/-- Weighted degree ≤ `d`. -/
def Deg (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m ≤ d) f

/-- `d` is a lower bound on weights. -/
def Low (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d ≤ Finsupp.weight w m) f

/-- Vanishing through weight `d`. -/
def High (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d < Finsupp.weight w m) f

/-- Homogeneous for the weight `w`. -/
def Homog (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m = d) f


/-- Coefficient extraction on the first block of variables. -/
def coeffL (m : σ →₀ ℕ) : MvPolynomial (σ ⊕ τ) R →ₗ[R] MvPolynomial τ R :=
  ((lcoeff (MvPolynomial τ R) m).restrictScalars R).comp (sumAlgEquiv R σ τ).toLinearMap

open Classical in
/-- Projection onto monomials satisfying `P`. -/
def keep (P : (σ →₀ ℕ) → Prop) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv R :
    MvPolynomial σ R ≃ₗ[R] (σ →₀ ℕ) →₀ R)
  let g : ((σ →₀ ℕ) →₀ R) →ₗ[R] (σ →₀ ℕ) →₀ R :=
    { Finsupp.filterAddHom P with map_smul' := by intros; exact Finsupp.filter_smul }
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)
end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witt variables, Witt jets

Scalar polynomials `WP σ s R` on `σ` many Witt variables of length `s`
are ordinary multivariate polynomials on the slots, indexed by
`σ × Fin s`. We evaluate with `waeval` at a tuple of Witt vectors,
and put the variables themselves together as `wx` to construct Witt
vectors of polynomials.

`Jet` encodes congruence of two such polynomials through a weight.
`invDeriv` is the corresponding invariant derivative. `wt`, `scaledWt`
and `energy` are weights on the slots. Sum with multiplicity on monomials
using `Finsupp.weight`, and express degree bounds with `Deg`, etc.

See §2, in particular "Witt polynomials and jets" and "Substitution
and translation".
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

/-- Scalar polynomial. -/
abbrev WP (σ : Type*) (s : ℕ) (R : Type*) [CommSemiring R] :=
  MvPolynomial (σ × Fin s) R

variable {p s : ℕ} {σ τ R A : Type*} [CommRing R] [CommRing A]

/-- Slot weight. -/
def wt (p : ℕ) (i : σ × Fin s) : ℝ := (p : ℝ) ^ i.2.val

/-- Slot weight scaled by a factor depending on the variable. -/
def scaledWt (p : ℕ) (v : σ → ℝ) (i : σ × Fin s) : ℝ :=
  v i.1 * wt p i

/-- Slot energy. -/
def energy (p : ℕ) (i : σ × Fin s) : ℝ :=
  (i.2.val : ℝ) * wt p i

/-- Evaluate at a tuple of Witt vectors. This also serves for substitutions. -/
def waeval [Algebra R A] (x : σ → W p s A) : WP σ s R →ₐ[R] A :=
  aeval fun i => (x i.1).slot i.2

/-- Witt variable. -/
def wx (i : σ) : W p s (WP σ s R) :=
  W.mk fun j => X (i, j)

/-- A degree bound on a Witt vector of polynomials. -/
def WDeg (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (d * (p:ℝ)^j.val) (x.slot j)

/-- Lower bound on weights in a Witt vector of polynomials. -/
def WLow (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Low w (d * (p:ℝ)^j.val) (x.slot j)

/-- Homogeneity of a Witt vector of polynomials. -/
def WHomog (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Homog w (d * (p:ℝ)^j.val) (x.slot j)

/-- Each slot `j` has weight ≤ `jp^j`. This is the energy bound
if the variables are slots with `w = energy p`. -/
def WEnergy (w : τ → ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (j.val * (p:ℝ)^j.val) (x.slot j)

variable [Fact p.Prime]

/-- Translate by a tuple of Witt vectors. -/
def shift (z : σ → W p s R) : WP σ s R →ₐ[R] WP σ s R :=
  waeval fun i => W.map C (z i) + wx i

/-- Congruence of Witt jets through weight `d`. -/
def Jet (z : σ → W p s R) (d : ℝ) (f g : WP σ s R) : Prop :=
  High (wt p) d (shift z (f - g))

variable (p) in
/-- Formal translation with increment variables on the left. -/
def coadd : WP σ s R →ₐ[R] MvPolynomial ((σ × Fin s) ⊕ (σ × Fin s)) R :=
  waeval fun i => W.map (rename Sum.inr) (wx (p := p) i) + W.map (rename Sum.inl) (wx i)

variable (p) in
/-- Invariant derivative. -/
def invDeriv (m : σ × Fin s →₀ ℕ) : WP σ s R →ₗ[R] WP σ s R :=
  (coeffL m).comp (coadd p).toLinearMap

/-- Evaluate a Witt ring polynomial at the Witt variables (`wx`). -/
def expandW : MvPolynomial σ (W p s R) →+* W p s (WP σ s R) :=
  eval₂Hom (W.map C) wx

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Certificate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial certificate for probe matrices

Section 2, Finite obstruction, hypothesis (iii). This definition
captures the certificate condition for a particular prime, reduction and
target. The jet congruence here expresses equality between products for
different alternatives (equivalently, vanishing for probe differences).
-/

section

namespace OAI.NumberTheory.ABC

open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- The probes admit a polynomial certificate for the given target.
Both degree and radius are in units of slot weight, and the
jet bound (radius) is inclusive. -/
def HasCert {σ I Alt Row Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Row] [DecidableEq Col]
    (z : I → σ → W p s K)
    (probe : I → Alt → Matrix Row Col K)
    (first : Alt) (target : I) (degree radius : ℝ) : Prop :=
  ∃ G : Matrix Col Row (WP σ s K),
    (∀ c r, Deg (wt p) degree (G c r)) ∧
    (∀ i ℓ c c', Jet (z i) radius
      ((G * (probe i first).map (C (σ := σ × Fin s))) c c')
      ((G * (probe i ℓ).map (C (σ := σ × Fin s))) c c')) ∧
    (∀ c c', Jet (z target) radius
      ((G * (probe target first).map (C (σ := σ × Fin s))) c c')
      ((1 : Matrix Col Col (WP σ s K)) c c'))

end OAI.NumberTheory.ABC
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Adelic_Defs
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

section
variable (p : Option Nat.Primes)

instance instNontriviallyNormedFieldClosureAt : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance

instance instCharZeroClosureAt : CharZero (closureAt p) := by cases p <;> infer_instance

instance instIsAlgClosedClosureAt : IsAlgClosed (closureAt p) := by cases p <;> infer_instance

end

/-- Embeddings into algebraic closures of completions of ℚ. -/
structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

def abv : AbsoluteValue K ℝ := NumberField.place v.hom

@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl

/-- For losses at archimedean places only. -/
def arch (c : ℝ) : ℝ := if v.base = none then c else 0

@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]

def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩

section
variable (f : K →+* L) (w : Emb L)

@[simp] lemma base_comap : (w.comap f).base = w.base := rfl

@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl

@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl

end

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

variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]

def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose

variable [CharZero A]

def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm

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

/-! ## Global mean -/

/-- Contribution at the rational place p. -/
@[expose] def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))

end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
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

@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)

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

/-- Change tensor index presentation. -/
def comap (L : Layout S X) (e : Y ≃ X) : Layout S Y where
  rel s a b := L.rel s (e a) (e b)
  equivalence s := ⟨fun a => L.refl s (e a), fun h => L.symm h, fun h k => L.trans h k⟩
  separate h := e.injective (L.separate h)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x, by simpa only [Equiv.apply_symm_apply]⟩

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

abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)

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
theorem rel_comap (e : Y ≃ X) (s : S) (a b : Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b) := Iff.rfl

@[simp]
theorem rel_map (f : S → S') (t : S') (x y : X) :
    (L.map f).rel t x y ↔ ∀ s, f s = t → L.rel s x y := Iff.rfl

def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}

theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩

/-- A function depending only on the site `s`. -/
def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y

/-- A reindexing function that acts independently at each site. -/
def Local (f : X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)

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

theorem res_iff [Fintype X] [CommSemiring K] (T : X → K) (U : Y → K) :
    L.Res T M U ↔ ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res, finsum_eq_sum_of_fintype]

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

/-- Diagonal across the indices `I`. For empty `I` we set this to 1
(even when the label set is empty). -/
def shared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Price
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

/-- Half the perimeter. -/
def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Flat_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordinary flat prices for arithmetic transfer in EP

These definitions are for Paper 3 ("EP", e and π) transfer results,
also Paper 4's specialized transfer. For ordinary flat prices we use
`SensorTwo.FlatTest` (also applicable in Paper 1). As we'll detail
separately, these are exactly ordinary flat prices: the direct sum convention
with common formats is harmless by zero-padding; the axioms force all normalizations.
`FTP` is an upper bound on price, i.e., the supremum of log prices.
We use it at nonempty finite layouts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

/-- Gaussian mean width in the normalization of EP. -/
def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

/-- Logarithm in `WithBot ℝ`, bot if input zero. Used for nonnegative
arguments. -/
def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x

/-- Inverse operation, 0 at bot. -/
def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x

/-- Strict scaling, sending bot to bot regardless of the factor. -/
def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)

/-- LogSumExp in `WithBot ℝ` at nonnegative width `w`. -/
def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))

/-- Disjoint support at **each** of the sites `s`. -/
def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout S X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j

/-- Price without a direct sum law. Local operations are monotone
non-increasing if operator norm (max entry) ≤ 1; using arbitrary
pure kernels as in `Layout.Res` to encompass changes of format
and simultaneous operations. -/
structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T

/-- Price on an arbitrary site type. -/
structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))

/-- Real value, default zero for the zero tensor. -/
def FlexPrice.real {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0

/-- Price on the plane. -/
abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v

/-- Trivial absolute value of a field. -/
def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial

/-- Cold plane price, homogeneous in position. -/
structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_Bonus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interface: partial direct sum bonus

Used for copying the position label (ABC §10, §12.2).
-/

section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

/-- For tensors supported on sites `s`, directness already at `cs` guarantees
a lower price bound using the width of `cs`. (Weak form: bonus over
a common lower bound on block prices.) -/
def Bonus (s cs : Finset Plane) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {I X : Type} [Fintype I] [Nonempty I] [Finite X]
    {L : Layout Plane X} {t : I → X → K} {b : ℝ},
    L.supp ⊆ s → IsBlock cs L t →
    (∀ i, (b : WithBot ℝ) ≤ p.val L (t i)) →
    ((b + Flat.width cs * Real.log (Fintype.card I) : ℝ) : WithBot ℝ) ≤ p.val L (∑ i, t i)

end OAI.NumberTheory.ABC.Cost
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

/-- Absolute rank bound as a real number. -/
def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r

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
-- module Solutions.OAIQ842AE.ABC_Cost_TailSplit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The common kernel requirement

Part of the transport-data interface (Section 8.1).
-/

section

noncomputable section
namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)

variable {I X Y F : Type} {n : ℕ}

/-- Stack the matrices vertically (shared input space). -/
def vcat (A : I → Matrix Y X F) : Matrix (I × Y) X F :=
  Matrix.of fun p x => A p.1 p.2 x

/--
The transport discrepancies admit the splitting used in Section 12.1 to estimate
a horizontal flattening rank.

For each channel `j`, all the discrepancies have a common input space. They split into
`E`, bounded in rank *after* stacking the labels (equivalently, the intersection of
the kernels has small codimension), and `E'`, with a stronger rank bound per label.
-/
def HasSplit [Field F] [Fintype X]
    (lam κ B : ℝ) (Δ : I → Fin n → Matrix Y X F) : Prop :=
  ∀ j, ∃ E E' : I → Matrix Y X F,
    (∀ i, Δ i j = E i + E' i) ∧
    LowRank (Real.exp (-lam * B) * Fintype.card X) (vcat E) ∧
    ∀ i, LowRank (Real.exp (-κ * B) * Fintype.card X) (E' i)

end OAI.NumberTheory.ABC.Cost
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Decode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder contract

Matrix formulation of the decoder identities in Definition "Transport data"
of §8. Inputs in good channels are tested on the images of the section,
inputs in bad channels are arbitrary.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {k : Type*} [CommRing k]
  {n : ℕ} {L A R D B V M : Type*}
  [Fintype R] [DecidableEq D] [Fintype V]

/-- Robust decoding (§6 and §8), tested on input matrices of fixed shape. -/
def HasDecode (β : ℝ) (S : L → A → Matrix R D k) (first : A)
    (proj : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ (target : L) (mask : Fin n → M),
    ∃ dec : Matrix ((Fin n → B) × D) ((Fin n → V) × R) k,
      ∀ (i : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
        (J.card : ℝ) ≤ β * n →
        (∀ j ∉ J, P j = F i j (mask j)) →
        (∀ a, dec * (piKronecker P ⊗ₖ (S i first - S i a)) = 0) ∧
        (i = target → dec * (piKronecker P ⊗ₖ S i first)
          = piKronecker (fun j => proj * P j) ⊗ₖ (1 : Matrix D D k))

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Gauge_Defs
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

/-! ## Gauges -/

/-! ## Constructions -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Gauge_NF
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

instance instSystemPlace : System (Place K) K where
  abv := Place.abv
  IsArch := Place.IsInf
  nonarch := Place.isNonarchimedean
  mean f := ∑ᶠ v, v.weight * f v
  light := Function.HasFiniteSupport

@[simp] theorem abv_place (w : Place K) : abv w = w.abv := rfl

@[simp] theorem isArch_place (w : Place K) : IsArch w ↔ w.IsInf := Iff.rfl

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Probes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe matrices for the finite obstruction

We use the finite-weighted-sum gauge API on places of number fields. The
function witnessing `saving` is a finite-support upper bound on the placewise
minimum of the log norms; as we also need the identity of a small alternative
at each place, we ask for it explicitly.

The effective argument uses `LooseProbeData` with an arbitrary set of labels.
On an ordered list, `Wins` imposes saving and height separation at one label.
`ProbeData` requires these conditions at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC
open NumberField
open OAI.NumberTheory.Transcendence.Arith

/-- Probe matrices as in the finite obstruction theorem, with dimensions and
labels stored as customizable types. The decoded
sections will imply the ranks required for the price argument. -/
structure LooseProbeData (K : Type) [Field K] [NumberField K] (σ : Scale)
    (Label : Type := Fin σ.N) where
  /-- Probe row index. -/
  Row : Type
  /-- Probe column index. -/
  Col : Type
  /-- Set of alternatives. -/
  Alt : Type
  [rowFin : Fintype Row]
  [colFin : Fintype Col]
  [altFin : Fintype Alt]
  [rowDec : DecidableEq Row]
  [colDec : DecidableEq Col]
  [altDec : DecidableEq Alt]
  [rowNe : Nonempty Row]
  [colNe : Nonempty Col]
  [altNe : Nonempty Alt]
  /-- Distinguished probe number 1. -/
  first : Alt
  another : ∃ l : Alt, l ≠ first
  halt : Fintype.card Alt ≤ σ.S
  /-- Scaled heights (`T * H i` in the construction). -/
  h : Label → ℝ
  h_pos : ∀ i, 0 < h i
  /-- Probe matrices. -/
  probe : Label → Alt → Matrix Row Col (𝓞 K)
  upper : ∀ i l (v : Place K) r c,
    v.abv (probe i l r c : K) ≤ Real.exp (Gauge.arch v (3 * h i))
  disjoint : ∀ i l, l ≠ first → ∀ r c, probe i first r c ≠ 0 →
    ∀ c', probe i l r c' = 0
  aspect : Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col)

attribute [instance] LooseProbeData.rowFin LooseProbeData.colFin LooseProbeData.altFin
  LooseProbeData.rowDec LooseProbeData.colDec LooseProbeData.altDec
  LooseProbeData.rowNe LooseProbeData.colNe LooseProbeData.altNe

variable {K : Type} [Field K] [NumberField K] {σ : Scale} {L L' : Type}

/-- Local-minimum saving (see above). -/
def LooseProbeData.Saves (d : LooseProbeData K σ L) (i : L) : Prop :=
  ∃ f : Place K → ℝ, Gauge.Light f ∧
    Gauge.mean f ≤ -σ.zeta * d.h i ∧
    ∀ v, ∃ l, ∀ r c, v.abv (d.probe i l r c : K) ≤ Real.exp (f v)

/-- Pull back the data along a function on labels (may e.g. produce repeated probes). -/
def LooseProbeData.restrict (d : LooseProbeData K σ L) (f : L' → L) : LooseProbeData K σ L' where
  h i := d.h (f i)
  h_pos i := d.h_pos (f i)
  probe i := d.probe (f i)
  upper i := d.upper (f i)
  disjoint i := d.disjoint (f i)
  __ := d

/-- Height separation from predecessors, and saving, at label `i`. -/
structure LooseProbeData.Wins (d : LooseProbeData K σ) (i : Fin σ.N) : Prop where
  sep : ∀ j, j < i → σ.separation * d.h j ≤ d.h i
  saving : d.Saves i

end OAI.NumberTheory.ABC
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_Core
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport primitives

Shared definitions for Section 7 of "Witt jets, the abc conjecture, and uniform heights
on marked curves".  Includes:

* `discrepancy x y R`: the defect of a transport matrix, as a matrix on packet coordinates;
* `red`: reduction of an integer matrix modulo a prime;
* `RowCost`: logarithmic row-sum bound at infinity;
* `Match`, `EvenFibers`: utilities for synchronizing the indexing of lists of masks.

We work directly with integer transport matrices of nonzero determinant. With this
convention only the archimedean term of the height can be nonzero. We do not insist
that a (separately built) transport in the opposite direction be given by the inverse
matrix.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

variable {ι κ τ G V B K : Type}

/-- Transport discrepancy as in §7.1 (entry-wise form). `x j` and `y i` are packet
sections on input mask `j` and output mask `i`, respectively. -/
def discrepancy [Ring K] (x y : ι → Matrix V B K) (R : Matrix ι ι K) :
    Matrix (ι × V) (ι × B) K :=
  Matrix.of fun (i, v) (j, b) => R i j * (x j v b - y i v b)

/-- Reduction of an integer matrix modulo `p`. -/
def red (p : ℕ) (R : Matrix ι κ ℤ) : Matrix ι κ (ZMod p) :=
  R.map (Int.castRingHom (ZMod p))

/-- Log-scale bound on archimedean absolute row sums. -/
def RowCost [Fintype κ] (R : Matrix ι κ ℤ) (h : ℝ) : Prop :=
  ∀ i, ∑ j, |(R i j : ℝ)| ≤ Real.exp h

/-- The lists agree up to permutation outside a small exceptional set. -/
def Match [Fintype ι] (x y : ι → G) (ℓ : ℝ) : Prop :=
  ∃ e : Equiv.Perm ι, (Nat.card {i // x i ≠ y (e i)} : ℝ) ≤ ℓ * Fintype.card ι

/-- Equal-sized fibers over all elements of the codomain. -/
def EvenFibers (f : κ → ι) : Prop :=
  ∀ a b, Nat.card {j // f j = a} = Nat.card {j // f j = b}

end OAI.NumberTheory.ABC.Transport
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_Data
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endpoint of transport, starting point of the price argument

Variant of the statement in `assembly:data`, `assembly:impossible`
of *Witt jets, the abc conjecture, and uniform heights on marked curves*.
Here:

* parameters are specialized to master-scale choices;
* arbitrary number fields are allowed (in universe 0 to match the price
  library; this suffices for abc);
* transport matrices are integral and we bound their archimedean
  entries in each channel;
* at arbitrarily large primes we require residue data, including a
  reduction homomorphism to the prime field (no unramified hypothesis);
* the robust decoder is expressed and used in a matrix identity form;
* split error ranks are expressed using vertical concatenation for the
  common-kernel requirement;
* needed probe rank is derived, not hypothesized;
* the initial-height condition (put here on every height, harmless since
  heights are increasing) uses a denominator also including log probe
  column dimension (bounded by log probe row dimension under full column rank).

The obstruction is stated separately as the proposition `NoTransport`.
It is this variant we use on the route to abc; we aren't claiming
to have derived `assembly:impossible` in full generality from it.

The effective argument uses arbitrary label types and pulls the data back
along maps of labels. `LooseProbeData.Wins` imposes separation and saving
at a given label. `NoTransport` requires these at every label of `Fin σ.N`.
-/

section

namespace OAI.NumberTheory.ABC.Cost

open NumberField Filter
open Fintype (card)
open Real (exp log)

/-- Fixed characteristic-zero data. -/
structure Data (K : Type) [Field K] [NumberField K]
    (σ : Scale) (Label : Type := Fin σ.N) extends LooseProbeData K σ Label where
  /-- Transport coordinates, row or column. -/
  D : Type
  /-- Input masks. -/
  Minus : Type
  /-- Output masks. -/
  Plus : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [inhD : Nonempty D]
  [finMinus : Fintype Minus]
  [decMinus : DecidableEq Minus]
  [inhMinus : Nonempty Minus]
  [finPlus : Fintype Plus]
  [decPlus : DecidableEq Plus]
  [inhPlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  even_minus : Transport.EvenFibers minus
  even_plus : Transport.EvenFibers plus
  size_minus : log (card Minus) ≤ σ.B
  size_plus : log (card Plus) ≤ σ.cmask * σ.B
  /-- Transport on one channel at one label. -/
  R : Label → Fin σ.n → Matrix D D ℤ
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) : |(R i j y x : ℝ)| ≤ exp (σ.zeta * h i / (4 * σ.n))

namespace Data

attribute [instance] finD decD inhD finMinus decMinus inhMinus finPlus decPlus inhPlus

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

/-- Pull back the data along a function on labels. -/
noncomputable def restrict {L L' : Type} (d : Data K σ L) (f : L' → L) : Data K σ L' where
  toLooseProbeData := d.toLooseProbeData.restrict f
  R i := d.R (f i)
  det_ne i := d.det_ne (f i)
  small i := d.small (f i)
  __ := d

/-- Residue evidence at a single prime. -/
structure Residue (d : Data K σ) (p : ℕ) [Fact p.Prime] where
  red : 𝓞 K →+* ZMod p
  /-- Ambient space coordinates. -/
  V : Type
  /-- Packet coordinates. -/
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  aspect : log (card V) ≤ σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin σ.N → Fin σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : HasSplit σ.lam σ.kappa σ.B (fun i j =>
    Transport.discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus)
      (Transport.red p (d.R i j)))
  decode : Decoder.HasDecode σ.beta (fun i a => (d.probe i a).map red) d.first π Fplus

attribute [instance] Residue.finV Residue.finB Residue.decV Residue.decB Residue.inhV Residue.inhB

variable (d : Data K σ)

/-- Residue evidence at arbitrarily large primes with polynomial growth. -/
def Decodable : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e

/-- Heights sufficiently large relative to dimensions. -/
def Tall (h₀ : ℝ) : Prop :=
  ∀ i, h₀ * (1 + log (card d.Row) + log (card d.Col) + log (card d.D)) ≤ d.h i

end Data

end OAI.NumberTheory.ABC.Cost
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_Scene
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Four price sites (ABC §11.1)

We use horizontal gap 1 and long gap g; auxiliary sites L0,M0
are the projections of L,M directly below (for positive t).
Negative, zero t also available to use convexity for §11.2.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor

/-- Shape parameters. -/
structure Scene where
  g : ℝ
  t : ℝ
  gone : 1 ≤ g
  th : t ∈ Set.Icc (-1) 1

namespace Scene

def pt (x y : ℝ) : Plane := !₂[x, y]

variable (s : Scene)

/-- Holder of input masks; one endpoint of the testing wire. -/
def A (_s : Scene) : Plane := pt (-1) 0

/-- Holder of transport columns. -/
def L : Plane := pt 0 s.t

/-- Holder of transport rows, tag and probe column. -/
def M : Plane := pt 1 s.t

/-- Holder of output masks and probe row; other endpoint of the testing wire. -/
def T : Plane := pt (1 + s.g) 0

def sites : Finset Plane := {s.A, s.L, s.M, s.T}

@[simp] lemma A_mem : s.A ∈ s.sites := by simp [sites]

@[simp] lemma L_mem : s.L ∈ s.sites := by simp [sites]

@[simp] lemma M_mem : s.M ∈ s.sites := by simp [sites]

@[simp] lemma T_mem : s.T ∈ s.sites := by simp [sites]

def L0 (_s : Scene) : Plane := pt 0 0

def M0 (_s : Scene) : Plane := pt 1 0

/-- Flatten the four sites. Then L,M become L0,M0. -/
def flat : Scene := ⟨s.g, 0, s.gone, by constructor <;> norm_num⟩

/-- Reflection through the abscissa axis. -/
def flip : Scene := ⟨s.g, -s.t, s.gone, by
  constructor <;> linarith only [s.th.1, s.th.2]⟩

/-- Shape at master scale S. -/
def ofScale (S : ℝ) (hS : 1 ≤ S) : Scene :=
  have hs : 1 ≤ S ^ 40 := one_le_pow₀ hS
  ⟨S ^ 20, 1 / S ^ 40, one_le_pow₀ hS,
    (show 0 ≤ 1 / S ^ 40 from by positivity).trans' (by norm_num),
    (div_le_one (zero_lt_one.trans_le hs)).mpr hs⟩

end Scene
end OAI.NumberTheory.ABC.Cost
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_GaussianAbsolute
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute first moment of the standard Gaussian

Port of `OAI/LinearAlgebra/SpectralBooks/GaussianAbsolute.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode and namespace.
-/

section

namespace OAI.NumberTheory.Transcendence

open MeasureTheory ProbabilityTheory Real Set

section

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Flat_Geometry
attribute [-simp] _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem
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

abbrev μ := stdGaussian Plane

lemma integ (x : Plane) : Integrable (fun g => ⟪x, g⟫) μ :=
  IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)

lemma marginal (x : Plane) :
    μ.map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane)
      (InnerProductSpace.toDual ℝ _ x))

lemma abs_projection (x : Plane) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂μ) = 2 * ‖x‖ := by
  have h : μ.map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

variable {s : Finset Plane}

def support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0

lemma width_eq (s : Finset Plane) :
    width s = √(2 * Real.pi) * ∫ g, support s g ∂μ := by
  by_cases h : s.Nonempty
  · simp only [width, support, dite_eq_left h]
    exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun g =>
      congrArg _ (funext (fun x => real_inner_comm ..))))
  · simp [width, support, h]

lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma integrable (s : Finset Plane) : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih

lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]

lemma width_triangle (a b c : Plane) :
    width {a, b, c} = perim3 a b c := by
  let s : Finset Plane := {a, b, c}
  have eq (g : Plane) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have heq := integral_congr_ae (μ := μ) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq

  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change width s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]

lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b

/-! ### Cap construction -/

def orth (z : Plane) : Plane := !₂[-(z 1), z 0]

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Layout_Basic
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

theorem supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim

theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩

theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩

theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)

@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩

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

@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  ext; exact Iff.rfl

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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Layout_Restrictions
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

theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩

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

theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id

/-! ## Multiplexing restrictions -/

/-- Eliminating a shared label. -/
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact ite_eq_right (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary price operations

Basic reasoning with prices that does not need the direct sum law.
In particular, variable reindexing and n-ary tensor products.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}

lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl

lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := ite_eq_right hx

lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp

namespace FlexPrice

variable (P : FlexPrice S v)

section

variable [Finite X] [Finite Y]

@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]

lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl

lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x,y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]

lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)

lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf fun _ => rfl

lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he h)
    (P.val_le_of_pull he.symm fun y => by rw [h, e.apply_symm_apply])

end

lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])

lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp

/-- A general contraction principle. Pull back along a local map `f`,
multiply pointwise by an integral pure tensor `g`, sum out `Z`. -/
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)

section
variable [Finite X]

lemma val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl

lemma val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]

lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  exact P.val_pull_le T (L.local_const L x)

/-- Equality in the entry bound for simple tensors, at any maximizing entry. -/
lemma val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← P.val_const L]
  refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm

lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (P.val_pure (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]

end


lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]

end FlexPrice

lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩

namespace FlexPrice

variable (P : FlexPrice S v)

lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h

end FlexPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Soft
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

@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl

@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl

@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero

lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]

lemma expBot_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    expBot (∑ i ∈ s, f i) = ∏ i ∈ s, expBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [expBot_add]

lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]

lemma expBot_injective : Injective expBot := expBot_strictMono.injective

variable {x y : WithBot ℝ}

@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le

@[simp] lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt

@[simp] lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff

@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)

@[simp] lemma expBot_pos : 0 < expBot x ↔ x ≠ ⊥ := by
  rw [← expBot_bot, expBot_lt_expBot, bot_lt_iff_ne_bot]

@[simp] lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]

/-! ## Logarithm -/

variable {a b : ℝ}

@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]

lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := ite_eq_right ha

@[simp] lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]

@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]

@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]

@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp

lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]

lemma logBot_le_logBot (ha : 0 ≤ a) (hb : 0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot, expBot_logBot ha, expBot_logBot hb]

lemma logBot_mono (ha : 0 ≤ a) (hab : a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab

lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [logBot, ha, hb, Real.log_mul ha hb]

/-! ## Scaling -/

@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl

/-- Not simp, to avoid introducing multiplication on `WithBot ℝ` via `WithBot.coe_mul`. -/
lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl

attribute [local simp] scaleBot_coe

@[simp] lemma scaleBot_eq_bot : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]

@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp

@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0

lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]

lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [-WithBot.coe_mul, mul_assoc]

lemma scaleBot_sum {ι : Type*} (s : Finset ι) (a) (f : ι → WithBot ℝ) :
    scaleBot a (∑ i ∈ s, f i) = ∑ i ∈ s, scaleBot a (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [scaleBot_add]

lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)

lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha

lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')

lemma scaleBot_le_scaleBot (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le

/-! ## Basic soft maximum identities -/

variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}

lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := ite_eq_left rfl

/-- Exponential transform of a soft maximum at nonzero width. -/
lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, ite_eq_right hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)

@[simp] lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, ite_eq_right h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp

@[simp] lemma soft_bot (w : ℝ) : soft w (fun _ : I => ⊥) = ⊥ := by simp

@[simp] lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp

lemma soft_equiv (w : ℝ) (e : I ≃ J) (c : J → WithBot ℝ) :
    soft w (fun i => c (e i)) = soft w c := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, expBot_soft h]
  exact e.sum_comp (fun i => expBot (scaleBot w⁻¹ (c i)))

lemma soft_add_const (w : ℝ) (c : I → WithBot ℝ) (x : WithBot ℝ) :
    soft w (fun i => c i + x) = soft w c + x := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    exact (Finset.apply_sup_eq_sup_comp (· + x)
      (show Monotone (· + x) from fun _ _ h => add_le_add_left h x).map_sup (by simp)).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, scaleBot_add, expBot_add, expBot_soft h]
  simp_rw [scaleBot_add, expBot_add, Finset.sum_mul]

/-- Cost of soft maximum on identical entries. -/
lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]

lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))

lemma le_soft (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)

lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h

/-! ## Iterated soft maximum -/

variable {K : I → Type*} [∀ i, Fintype (K i)]

lemma soft_sigma (w : ℝ) (c : (Σ i, K i) → WithBot ℝ) :
    soft w c = soft w (fun i => soft w (fun j => c ⟨i, j⟩)) := by
  by_cases h : w = 0
  · simp only [h, soft_zero]
    simpa using Finset.sup_sigma Finset.univ (fun _ => Finset.univ) c
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h]
  exact Fintype.sum_sigma _

/-- Grouping law. -/
lemma soft_fiberwise [DecidableEq J] (w : ℝ) (f : I → J) (c : I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // f i = j} => c i)) := by
  rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c, soft_sigma]
  rfl

/-- Like `Fintype.prod_sum`. -/
lemma sum_soft [DecidableEq I] (w : ℝ) (c : ∀ i : I, K i → WithBot ℝ) :
    ∑ i, soft w (c i) = soft w (fun f : ∀ i, K i => ∑ i, c i (f i)) := by
  by_cases h : w = 0
  · -- Independent maxima can be taken simultaneously.
    simp only [h, soft_zero]
    apply le_antisymm
    · by_cases hn : ∀ i, Nonempty (K i)
      · choose f _ hf using fun i => Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
        simp_rw [hf]
        exact Finset.le_sup (f := fun f : ∀ i, K i => ∑ i, c i (f i)) (Finset.mem_univ f)
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        have := not_nonempty_iff.mp hi
        exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i, Finset.mem_univ _, by simp⟩))
          bot_le
    · exact Finset.sup_le fun f _ =>
        Finset.sum_le_sum fun i _ => Finset.le_sup (Finset.mem_univ (f i))
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h, scaleBot_sum, expBot_sum, expBot_soft h]
  exact Fintype.prod_sum _

lemma nsmul_soft (n : ℕ) (w : ℝ) (c : I → WithBot ℝ) :
    n • soft w c = soft w (fun f : Fin n → I => ∑ i, c (f i)) := by
  simpa using sum_soft w (fun _ : Fin n => c)

/-! ## Continuity -/

noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot

@[fun_prop] lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous

@[fun_prop] lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Sum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sum rules and labels

`val_sum_le_soft` is the sum bound (r:fold). The more convenient form
`exists_term` extracts a summand losing at most width × log-count.
Also `val_shared` and `val_wire`, the prices of diagonal labels,
equalities that work for thermal as well as cold prices.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}

/-- Tag each summand with an explicit basis vector, distinguishable
at every site in s. -/
lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul, P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2

/-- Folding: the sum bound in soft-max form. -/
lemma val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val : s → S) I
  let f (i : I) : s → I := fun _ => i
  have hM : M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← P.direct_tags hs hL hM (f := f) (fun a ha i j h => h ⟨a,ha⟩ rfl) T]
  refine (P.val_contract_le L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply, tmul_apply]
  rw [Finset.sum_comm]
  simp

/-- Price of distinguishable basis vectors summed together. -/
lemma val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  rw [P.direct hs hL]
  · simp [P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]

lemma val_shared_soft [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W (Finset.univ.image f)) (fun _ : X => 0) := by
  let g (x : X) : I → X := fun _ => x
  have hd : shared I X K = ∑ x, fun y => if y = g x then 1 else 0 := by
    funext y
    rw [Finset.sum_apply]
    let i : I := Classical.arbitrary I
    rw [Finset.sum_eq_single (y i)]
    · unfold shared
      have : (∀ i j, y i = y j) ↔ y = g (y i) :=
        ⟨fun h => funext (fun _ => h ..),
         fun h i j => (congrFun h i).trans (congrFun h j).symm⟩
      simp only [this]
    · exact fun x _ hx => ite_eq_right (fun h => hx (congrFun h i).symm)
    · simp
  rw [hd]
  apply P.val_label_soft (Finset.univ_nonempty.image f)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact fun _ _ h => h i rfl

lemma val_wire_soft [DecidableEq S] (a b : S) (X : Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _ : X => 0) := by
  have hd : wire X K = ∑ x, fun y => if y = (x,x) then 1 else 0 := by
    funext ⟨y,z⟩
    simp [wire, ite_and, eq_comm]
  rw [hd]
  apply P.val_label_soft (by simp)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc x y h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2

/-- Price of a shared label. -/
lemma val_shared [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_shared_soft, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_wire_soft, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (P.val_sum_le_soft hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_MarkedTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor with one distinguished position

The marked tensor construction (`stack:Xm`, §§11.3,12 of the target paper).
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor

variable {S X R R' : Type}

/-- Layout of a marked tensor: the distinguished position is an extra index at site M. -/
def wave (L : Layout S X) (M : S) (m : ℕ) : Layout S (Fin m × (Fin m → X)) :=
  (Layout.atom M _).prod (L.pow m)

/-- Stack of tensor words with one distinguished position. -/
def markedTensor [CommMonoid R] (m : ℕ) (U C : X → R)
    (z : Fin m × (Fin m → X)) : R :=
  ∏ j, (if j = z.1 then C else U) (z.2 j)

end OAI.NumberTheory.ABC.Cost
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_Stack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack tensors

Definitions for §§11–12. We use one fixed tag space for all stacks
(the product of labels with alternatives) and zero padding, including
for the distinguished block C.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC

/-- Sites chosen from the master scale. -/
def Scale.scene (σ : Scale) : Cost.Scene :=
  .ofScale σ.S (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 10) σ.hS)

namespace Cost.Data
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

abbrev MinusN := Fin σ.n → d.Minus
abbrev PlusN := Fin σ.n → d.Plus
abbrev DN := Fin σ.n → d.D

/-- M holds tag (label and alternative), transport row and probe column. -/
abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col

/-- Masks at A, transport column at L, M leg as above, masks at T. -/
abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN

/-- Indices of a stack. Keep probe row at T as well. -/
abbrev X := d.Base × d.Row

def baseLayout : Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))

def layout : Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)

/-- A probe contribution inserted into each tag. -/
abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)

/-- Stack at M. Coefficients vanish unless the masks match; on matching
masks they are transport coefficient times probe contribution. -/
def stack (z : d.Blocks) : d.X → 𝓞 K :=
  fun ((a, x, (i, l, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
    else 0

/-- Differences from the first probe, stacked over the first j labels. -/
def old (j : ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0

/-- Singleton tag at a given target and the first alternative. -/
def spike (target : Fin σ.N) (z : Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  fun i l => if i = target ∧ l = d.first then z else 0

/-- Tensor accumulating probe differences. -/
def U (j : ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)

/-- Tensor holding the first probe at the target. -/
def C (target : Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))

/-- Reference price: mask wires AL and MT, transport wire LM,
and probe-row wire MT (here use row rather than column dimension). -/
def P : ℝ :=
  dist σ.scene.A σ.scene.L * log (card d.MinusN) +
  dist σ.scene.L σ.scene.M * log (card d.DN) +
  dist σ.scene.M σ.scene.T * log (card d.PlusN) +
  dist σ.scene.M σ.scene.T * log (card d.Row)

/-! ## Basic lemmas -/

end Cost.Data
end OAI.NumberTheory.ABC
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_ProductFormula
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

namespace Price

/-- Euclidean magnitude at an infinite place. -/
def archEu {X : Type} (v : InfinitePlace K) (T : X → K) : ℝ :=
  Real.sqrt (∑ᶠ x, v (T x) ^ 2)

/-- The archimedean contribution to the product formula inequality (before
multiplication by the thermal parameter). -/
def arch {X : Type} (T : X → K) : ℝ :=
  ∑ v, (Place.inf v).weight * Real.log (archEu v T)

end Price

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

/-- Product formula for one number field. -/
def ProductFormulaAt (H : ColdPrice A) (i : K →+* A) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
    ∃ P : ∀ v : s, Sample H i t v,
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T

end ColdPrice

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_HeightPrice_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price input to §§11–12 (paper §9)

Two properties of *one* price.
-/

section

namespace OAI.NumberTheory.ABC.HeightPrice

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Real

variable {K : Type} [Field K] [NumberField K]

/-- Variant of `prices:menu`, with the size assumptions in terms of given
entry bounds. Simplified (weaker) dependence of price toll on the saving
fraction; no need to assume the family of decompositions is finite. -/
def Menu (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {s : Finset Plane} {L : Layout Plane X} {T : X → K}
    {ζ h p : ℝ} {a : Place K → ℝ},
    s.Nonempty → L.supp ⊆ s →
    0 < ζ → ζ ≤ 1 → 16 ≤ ζ * h → log (Nat.card X) ≤ ζ * h / 8 →
    Gauge.Light a →
    Gauge.mean a ≤ -ζ * h / 2 →
    (∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v (10 * h))) →
    (∀ (v : Place K), ∃ Y, H.val L Y ≤ ↑p ∧ ∀ x, v.abv ((T - Y) x) ≤ exp (a v)) →
    H.val L T ≤ ↑(p + (Flat.width s + 1) * 300 / ζ)

/-- Price input. Every number field is allowed. -/
def HasPrice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ H : ColdPrice K, Menu H ∧ H.ProductFormulaAt (RingHom.id K)

end OAI.NumberTheory.ABC.HeightPrice
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_MarkedSpec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paying for a distinguished position

This file specifies the price upper bound of Section 11.3 of the ABC
paper (Proposition `stack:coupon`). For effective abc it is
localized to a specified target. Given the characteristic-zero transport
data, the price-with-placewise-choice rule, and a bound on the target's
price increment, its first probe can be inserted as the distinguished
position among many copies of the preceding stack, at fixed price overhead.

As in the paper we use only the characteristic-zero data in this
argument. We do not need the stack prices to be monotone (they are).
We use different constants for the price penalty.

Proof: `ABC.Cost.MarkedResult`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log)

/-- Overhead in marked tensor prices (unit from bounded price increment, remainder
from the price-with-placewise-choice rule). -/
def markingCost (σ : Scale) : ℝ :=
  1 + (Flat.width σ.scene.sites + 1) * 300 / σ.zeta

/-- Bound for the dimension-independent contribution to log(stack size). -/
def intercept (σ : Scale) : ℝ :=
  σ.n * σ.B + log σ.N + log σ.S + σ.n * (σ.cmask * σ.B)

/-- Tallness threshold for applying price-with-placewise-choice to marked tensors. -/
def threshold (σ : Scale) : ℝ :=
  (16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n))) / σ.zeta

/-- A single distinguished probe. If adjoining the target would not increase
price by much, we can insert its first probe at controlled cost. -/
def MarkedBound : Prop :=
  ∀ {σ : Scale} {K : Type} [Field K] [NumberField K]
    (d : Data K σ) (H : ColdPrice K) (i : Fin σ.N),
    d.Tall (threshold σ) → HeightPrice.Menu H → d.Wins i →
    H.real d.layout (algebraMap _ K ∘ d.U (i.val + 1)) ≤
      H.real d.layout (algebraMap _ K ∘ d.U i.val) + 1 / σ.mstar →
    ∀ m : ℕ, 1 ≤ m → m ≤ σ.mstar →
      H.val (wave d.layout σ.scene.M m)
          (markedTensor m (algebraMap _ K ∘ d.U i.val) (algebraMap _ K ∘ d.C i)) ≤
        ↑((m : ℝ) * H.real d.layout (algebraMap _ K ∘ d.U i.val) + markingCost σ)

end OAI.NumberTheory.ABC.Cost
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

section
variable [CommMonoidWithZero R]

@[simp] theorem piKronecker_one [∀ i, DecidableEq (μ i)] :
    piKronecker (fun i => (1 : Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]

end

/-! ## Tensor coordinates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_Tail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The stacked error array in one test

Definitions for Section 12.1 of “Witt jets, the abc conjecture, and uniform heights
on marked curves”. We use one array for both tests: we stack *all* labels, and can
select any substack by a local map at M.
-/

section

noncomputable section
namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.MatrixApprox (piKronecker)

variable {I D b V A C F : Type} [Field F] {n : ℕ}

/-- The high-discrepancy tail of `piKronecker f`, expanded around `g`. -/
def tail (β : ℝ) (f g : Fin n → Matrix V b F) :
    Matrix (Fin n → V) (Fin n → b) F :=
  ∑ J : Finset (Fin n) with β * n < J.card,
    piKronecker (J.piecewise (f - g) g)

/-- Indices of the four sites in order: A (packet input), L (transport column),
M (label and transport row), T (packet output). -/
abbrev TailIdx (n : ℕ) (I D b V : Type) :=
  (Fin n → b) × (Fin n → D) × (I × (Fin n → D)) × (Fin n → V)

/-- The error array, before copying masks, inserting probes or decoding.
For each label and each transport coefficient, put that coefficient times
the high-discrepancy tail of the input packet sections expanded around
the output packet sections. -/
def tailTensor (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F) :
    TailIdx n I D b V → F :=
  fun (a, x, (i, y), v) =>
    (∏ j, R i j (y j) (x j)) *
      tail β (fun j => f (m (x j))) (fun j => g i j (l (y j))) v a

end OAI.NumberTheory.ABC.Cost
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_UpperDefs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-sided pricing and residue recovery

Interface for the residue-price comparison (§9). Because only *upper*
bounds are required during the decoder calculation, we carry
"Cheap" certificates upstairs over the number field instead of a
numerical price downstairs. This means exact operation
rules independent of all sizes! Comparing lifts costs only at two
steps: the rectangle midpoint between two rank estimates, and
recovering the final cold price.

`UpperPrice` is our one-sided price abstraction. It contains rules for
cheapness (products, local operations, sums and wires) with
arbitrary real costs; in particular zero is Cheap to any cost.
`HasMid w n` asserts the approximate joint midpoint convexity rule
for formats of size ≤ n when the second endpoint width is at most w.
`Recovers` ties such an upper price over a residue field to a cold price on
the number field, with one focus tensor fixed in advance.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

structure UpperPrice (F : Type) [Field F] where
  Cheap {X : Type} [Finite X] (L : Layout Plane X) (T : X → F) (b : ℝ) : Prop
  mono' {X : Type} [Finite X] {L : Layout Plane X} {T : X → F} {b b' : ℝ} :
    Cheap L T b → b ≤ b' → Cheap L T b'
  zero {X : Type} [Finite X] (L : Layout Plane X) (b : ℝ) :
    Cheap L 0 b
  tmul' {X Y : Type} [Finite X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
      {T : X → F} {U : Y → F} {b c : ℝ} :
    Cheap L T b → Cheap M U c → Cheap (L.prod M) (tmul T U) (b+c)
  res' {X Y : Type} [Finite X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
      {T : X → F} {U : Y → F} {b : ℝ} :
    Cheap L T b → L.Res T M U → Cheap M U b
  sum {X I : Type} [Finite X] [Fintype I] {L : Layout Plane X} {T : I → X → F}
      {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) {b : ℝ} :
    (∀ i, Cheap L (T i) b) →
      Cheap L (∑ i, T i) (b + Flat.width s * Real.log (Fintype.card I))
  tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
      {L : ∀ i, Layout Plane (X i)} {T : ∀ i, X i → F} {b : I → ℝ} :
    (∀ i, Cheap (L i) (T i) (b i)) → Cheap (Layout.pi L) (tpi T) (∑ i, b i)
  wire (a b : Plane) (X : Type) [Finite X] :
    Cheap (Layout.wire a b X) (wire X F) (dist a b * Real.log (Nat.card X))

namespace UpperPrice

variable {F : Type} [Field F] (R : UpperPrice F)

def HasMid (w : ℝ) (n : ℕ) : Prop :=
  ∀ {X I : Type} [Finite X] {L : Layout I X} {a b : I → Plane} {T : X → F} {u v : ℝ},
    R.Cheap (L.map a) T u → R.Cheap (L.map b) T v →
    ∀ {s : Finset Plane}, s.Nonempty → (L.map b).supp ⊆ s →
    Flat.width s ≤ w → Nat.card X ≤ n →
    R.Cheap (L.map ((2:ℝ)⁻¹ • a + (2:ℝ)⁻¹ • b)) T
      ((u + v + Flat.width s * Real.log 2)/2)

open NumberField

/-- Upper price compatible with a cold price on all integral tensors (one
direction), recovering in the other direction on the single focus
tensor (with a wire), up to a bounded error. -/
structure Recovers (w : ℝ) (n : ℕ) {K : Type} [Field K] [NumberField K]
    (H : ColdPrice K) (red : 𝓞 K →+* F)
    {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K) : Prop where
  mid : R.HasMid w n
  reduce {Y : Type} [Finite Y] {M : Layout Plane Y} {U : Y → 𝓞 K} {c : ℝ}
    (h : H.val M (algebraMap _ K ∘ U) ≤ ↑c) : R.Cheap M (red ∘ U) c
  recover {Y : Type} [Finite Y] [Nonempty Y] {a b : Plane} {c : ℝ}
    (h : R.Cheap (L.prod (Layout.wire a b Y))
      (tmul (red ∘ T) (OAI.NumberTheory.Transcendence.Tensor.wire Y F)) c)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (ha : a ∈ s) (hb : b ∈ s)
    (hw : Flat.width s ≤ w) (hn : Nat.card X * (Nat.card Y)^2 ≤ n) :
    H.val L (algebraMap _ K ∘ T) + (↑(dist a b * Real.log (Nat.card Y)) : WithBot ℝ)
      ≤ ↑(c + Flat.width s * Real.log 2 + 1)

end UpperPrice

open NumberField Filter

/-- Input needed from the residue-price comparison (§9). -/
def Recovery {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K) (w : ℝ) (D : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* ZMod p),
      ∃ R : UpperPrice (ZMod p), R.Recovers w (p^D) H red L T

end OAI.NumberTheory.ABC.Cost
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_FocusAct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Activating one factor (ABC, Section 12)

The wire product and decoder operation on the tested factor in
the activation argument, as an abstract linear transformation.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

variable {X H B V K : Type} [Fintype H] [Fintype V] [CommSemiring K]

/-- Two-site test on one factor.

The input has layout on `X` and an extra row `H` at site T. The
output adds packet indices `B` at A and T. Tensor with a wire
`V` between A and T and apply local kernels. The kernel `f` is
to be local in the A-index; `g` in the T-index (it consumes
the probe row and returns a row). All other indices untouched.

In application `g` incorporates the decoder, postcomposed with
the distinguished probe to keep the row-index format unchanged.
-/
def act (f : X × H → B → V → K) (g : X × H → B → V → H → K)
    (Z : X × H → K) : (X × H) × B × B → K :=
  fun y => ∑ w, ∑ h, g y.1 y.2.2 w h * (f y.1 y.2.1 w * Z (y.1.1, h))

end OAI.NumberTheory.ABC.Cost
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_FocusDefs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching tensor

The marked tensor with its position label copied to sites A and T. It
corresponds to the ideal output Y* in Section 12.2 of the ABC paper.
Here the one-factor decoder is postcomposed with the distinguished probe,
so a match ideally reproduces the marked tensor. Also we keep the packet
wire tensor factor separate, so this matching tensor does not depend
on the residue characteristic.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor

variable {S X R : Type}

/-- Marked tensor indices and two more position indices (at A and T). -/
abbrev FocusIdx (m : ℕ) (X : Type) :=
  (Fin m × (Fin m → X)) × Fin m × Fin m

def focal (L : Layout S X) (M A T : S) (m : ℕ) : Layout S (FocusIdx m X) :=
  (wave L M m).prod (Layout.wire A T _)

def focus [CommMonoidWithZero R] (m : ℕ) (U C : X → R)
    (y : FocusIdx m X) : R :=
  if y.2.1 = y.1.1 ∧ y.2.2 = y.1.1 then markedTensor m U C y.1 else 0

end OAI.NumberTheory.ABC.Cost
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_FocusSpec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Testing the distinguished position: statement

This is the input/output specification for Section 12.2 of the ABC
paper. No choices of numerical parameters are needed here. Use
`Activation` on a layout with the final leg (the probe row) at T,
an old tensor U and a distinguished tensor C of the same shape.
Both tensors are over the ring of integers, so have a cold price
over the number field and support reduction.

Inputs:
* cold-price lower bound on C, cold price of U, and cold marked tensor
  upper bounds;
* one-sided residue-price rules with recovery on `focus m U C`
  (marked tensor with distinguished label copied to A,T), and size and
  width budgets as in `UpperPrice.Recovers`;
* a test (`HasTest`) on the residue tensors with bounded error cost;
* partial direct sum bonus on sites A,M,T.

Conclusion:
An inequality comparing a lower bound for the ideal cost
(position matched) to upper bounds for the actual test and for
the errors, after cancelling the copies of U in m−1 positions.

Proof in `ABC.Cost.FocusResult`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis NumberField

/-- There are local kernels for an activation whose errors, compared
to ideal outputs (zero on U; on C, a copy of C with a packet wire),
are cheap. B is the packet index set, V the index set of the wire
used by `act`. Here H is the set of probe row indices. -/
def HasTest {k : Type} [Field k] {X H : Type} [Finite X] [Fintype H]
    (R : UpperPrice k) (A T : Plane) (B V : Type) [Finite B] [Fintype V]
    (L : Layout Plane (X × H)) (U C : X × H → k) (err : ℝ) : Prop :=
  ∃ (f : X × H → B → V → k) (g : X × H → B → V → H → k),
    L.At A f ∧ L.At T g ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g U) err ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g C - tmul C (wire B k)) err

/-- Activation inequality. In `_hMarked`, `fee` is a fixed overhead.
In `_hTest`, `err` is the price upper bound on each of two errors.
For lower bounds the old tensor has price `u` and the distinguished
tensor has price at least `c`. -/
def Activation : Prop :=
  ∀ {K k : Type} [Field K] [NumberField K] [Field k]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Nonempty B] [Fintype V]
    {A M T : Plane} {s : Finset Plane}
    {m : ℕ} {L : Layout Plane (X × H)}
    {U C : X × H → 𝓞 K}
    {P : ColdPrice K} {R : UpperPrice k} {red : 𝓞 K →+* k}
    {u c fee err widthBudget : ℝ} {sizeBudget : ℕ}
    (_hm : 2 ≤ m)
    (_hA : A ∈ s) (_hM : M ∈ s) (_hT : T ∈ s)
    (_hBonus : Bonus s {A, M, T})
    (_hShape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (_hL : L.supp ⊆ s)
    (_hU : P.val L (algebraMap _ K ∘ U) = ↑u)
    (_hC : (↑c : WithBot ℝ) ≤ P.val L (algebraMap _ K ∘ C))
    (_hFee : 0 ≤ fee)
    (_hMarked : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      P.val (wave L M i) (markedTensor i (algebraMap _ K ∘ U) (algebraMap _ K ∘ C)) ≤
        ↑((i : ℝ) * u + fee))
    (_hRec : R.Recovers widthBudget sizeBudget P red (focal L M A T m) (focus m U C))
    (_hw : Flat.width s ≤ widthBudget)
    (_hn : Nat.card (FocusIdx m (X × H)) * Nat.card B ^ 2 ≤ sizeBudget)
    (_hTest : HasTest R A T B V L (red ∘ U) (red ∘ C) err),
    c + Flat.width {A, M, T} * Real.log m + dist A T * Real.log (Nat.card B) ≤
      fee + max
        (u + dist A T * Real.log m + dist A T * Real.log (Nat.card V))
        (err + Flat.width s * (Real.log m + Real.log 2)) +
      2 * Flat.width s * Real.log 2 + 1

end OAI.NumberTheory.ABC.Cost
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_TailSpec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price of the stacked tail

Interface for the key saving in Section 12.1, after moving packet legs but
before restoring the other indices (copying masks, sending probe rows and
decoding at T). See also `ABC.Cost.Tail` defining the array.
-/

section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor NumberField
open Fintype (card)
open Real (log)

/-- For the plan-view sites A,L,M,T, price of the stack of high-discrepancy
terms before restoring the other indices. `HasMid` is needed for the analysis
with two cuts and thus only the size here appears in the budget hypothesis. -/
def TailSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 180)

end OAI.NumberTheory.ABC.Cost
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_RestoreSpec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price of one test's errors: statement

This is the analogue of Lemma "Price of the decoding errors" in §12.1 of
“Witt jets, the abc conjecture, and uniform heights on marked curves”.
See `ABC.Cost.RestoreResult` for `testSpec (h : TailSpec) : TestSpec`.

Compared to the manuscript:

* We postcompose the decoder's column output by the distinguished probe so that
  in the ideal match, the tested stack itself is restored verbatim (tensored
  with a packet wire). See `HasTest`.
* The benchmark uses log probe **row** dimension.
* We state exact inequalities for a one-sided price and master-scale parameters.
-/

section

namespace OAI.NumberTheory.ABC.Cost

open NumberField

/-- One test with cheap errors. -/
def TestSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    ∀ i : Fin σ.N,
    HasTest R σ.scene.A σ.scene.T (Fin σ.n → r.B) (Fin σ.n → r.V) d.layout
      (r.red ∘ d.U i.val) (r.red ∘ d.C i)
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180)

end OAI.NumberTheory.ABC.Cost
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_StackBoundInterface
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform price bounds for stacks: interface

Corollary of StackBound.Spec, specialized to the parameters actually used.
-/

section

namespace OAI.NumberTheory.ABC.Cost

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Data
variable {K : Type} [Field K] [NumberField K] {σ : Scale}

/-- Benchmark interval condition for a stack over the ring of integers. -/
structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P

end Data

/-- Uniform price bound for stacks.
Probe ranks are needed here; we use `Decodable` to obtain them. -/
def BoundSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale}
    (d : Data K σ) (H : ColdPrice K), d.Decodable →
    (∀ j, 0 < j → d.InRange H (d.U j)) ∧
    ∀ i, d.InRange H (d.C i)

end OAI.NumberTheory.ABC.Cost
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_FinalAssembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assembly of the price argument

Combine the pieces by their interfaces. `ABC.Cost.Main` supplies
the inputs.

A target label satisfying `LooseProbeData.Wins` forces a price jump.
Indeed, for a smaller increment we can apply `MarkedBound`, choose a
residue that permits both decoding and recovery for the matching tensor,
and derive a numerical contradiction from the activation inequality.

Effective abc uses the jump at one target. For classical abc all labels
satisfy the winning conditions, and a pigeonhole estimate gives a label
with a small increment.
-/

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log)

/-- Price jump at one target, after a nonempty list of cheap labels
(the cheapness needed here is just the separation condition in `Wins`,
relative to the target's height). We ask for decoding at all labels, as
will hold in the d=2 application. -/
@[expose] def PriceJump : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale}
    (d : Data K σ) (H : ColdPrice K) (_menu : HeightPrice.Menu H) (_recover : Recovery H)
    (i : Fin σ.N) (_ipos : 1 ≤ i.val) (_wins : d.Wins i)
    (_tall : d.Tall (threshold σ)) (_dec : d.Decodable),
    H.real d.layout (algebraMap _ K ∘ d.U i.val) + 1 / σ.mstar <
      H.real d.layout (algebraMap _ K ∘ d.U (i.val + 1))

end OAI.NumberTheory.ABC.Cost
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_FocusLower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lower bound for the ideal output

Separating the packet wire from the matching tensor lets us
handle the entire position bonus in characteristic zero. The
partial direct sum bonus applies to the terms of this tensor.
-/

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

noncomputable section
namespace Focus

variable {K X : Type} [Field K] {n : ℕ} {A M T : Plane}
  {L : Layout Plane X}

def block (U C : X → K) (j : Fin n) (y : FocusIdx n X) : K :=
  if y.1.1 = j then focus n U C y else 0

def atTag (j : Fin (n + 1)) (z : (Fin n → X) × X) : FocusIdx (n + 1) X :=
  ((j, j.insertNth z.2 z.1), j, j)

end Focus

open Focus

end
end OAI.NumberTheory.ABC.Cost
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_FocusPlay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Playing a test

Tensor-algebra part of activation (§12.2). We work with n + 1
positions, with n positive. The marked tensor has the distinguished
position as an index at site M. At A and T we have test tags,
obtained as endpoints of a wire, so only tensor entries with
equal test tags can be nonzero.

* We test a factor at the position given by these tags, so
  only the agreement of A and T is needed for carrying out
  this test (not that M knows the test position).
* To compare to the ideal, we then group the errors by test
  position and hit/miss (test of the distinguished factor or
  otherwise). For each group it is *free* to attach those tags
  in the output index type.
-/

namespace OAI.NumberTheory.ABC.Cost.Focus

open OAI.NumberTheory.Transcendence.Tensor

variable {S X B K : Type} {n : ℕ}

/-- Marked tensor indices, A- and T-test tags, and packet indices. -/
abbrev Output (n : ℕ) (X B : Type) :=
  FocusIdx (n + 1) X × B × B

/-- Output layout; the final two indices belong at A and T. -/
abbrev scene (L : Layout S X) (M A T : S) (n : ℕ) (B : Type) :=
  (focal L M A T (n + 1)).prod (Layout.wire A T B)

noncomputable section

variable [CommRing K]

/-! ## Separating a position -/

def word (U C : X → K) (k i : Fin (n + 1)) :=
  if i = k then C else U

def rest (U C : X → K) (k j : Fin (n + 1)) (x : Fin (n + 1) → X) : K :=
  ∏ i, word U C k (j.succAbove i) (x (j.succAbove i))

/-- Relabel after deleting j. Arbitrary at j. -/
def relabel [NeZero n] (j : Fin (n + 1)) : Fin (n + 1) → Fin n :=
  j.insertNth 0 id

/-! ## Splitting off errors -/

section
variable (U C : X → K) (test : (X → K) → X × B × B → K)

/-- Actual output. k at M is the distinguished tag. a, t are test
tags at A, T. bb are the packet indices. -/
def actual : Output n X B → K
  | (((k, x), a, t), bb) =>
    if a = t then test (word U C k a) (x a, bb) * rest U C k a x else 0

def term (j : Fin (n + 1)) (hit : Bool) (bad : X × B × B → K) :
    Output n X B → K
  | (((k, x), a, t), bb) =>
    if a = j ∧ t = j ∧ decide (k = j) = hit then
      bad (x j, bb) * rest U C k j x
    else 0

/-- The error grouped for one test position j and one hit/miss bit. -/
def flaw (p : Fin (n + 1) × Bool) : Output n X B → K :=
  term U C p.1 p.2
    (if p.2 then test C - tmul C (wire B K) else test U)

end

/-! ## Restrictions of tensors for error groups -/

section
variable (L : Layout S X) (M A T : S)

def mask (j : Fin (n + 1)) (hit : Bool) : Output n X B → K
  | (((k, _), a, t), _) =>
    (if a = j then 1 else 0) *
    (if t = j then 1 else 0) *
    (if decide (k = j) = hit then 1 else 0)

end

/-! ## Local execution of the actual test -/

section
variable {H V : Type}

/-- Replace the tested position's probe row to read the input entry. -/
def replace (x : Fin (n + 1) → X × H) (t : Fin (n + 1)) (h : H)
    (i : Fin (n + 1)) : X × H :=
  ((x i).1, if i = t then h else (x i).2)

variable (f : X × H → B → V → K) (g : X × H → B → V → H → K)

/--
Hidden contraction indices: the two ends of the V-wire and the input row.
For pulling from the input, only the *T-side* test tag controls row replacement.
-/
def feed :
    Output n (X × H) B × ((V × V) × H) →
      FocusIdx (n + 1) (X × H) × V × V
  | ((((k, x), a, t), _), (vv, h)) => (((k, replace x t h), a, t), vv)

def factorA : Output n (X × H) B × ((V × V) × H) → K
  | ((((_, x), a, _), bb), (vv, _)) => f (x a) bb.1 vv.1

def factorT : Output n (X × H) B × ((V × V) × H) → K
  | ((((_, x), _, t), bb), (vv, h)) => g (x t) bb.2 vv.2 h

variable {L : Layout S (X × H)} {A M T : S}

def jointly (L : Layout S (X × H)) (M A T : S) (n : ℕ) (B V : Type) :=
  (scene L M A T n B).prod ((Layout.wire A T V).prod (Layout.atom T H))

end
end
end OAI.NumberTheory.ABC.Cost.Focus
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place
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

/-! ## Local seminorms -/

/-! ## Local gauges -/

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place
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

lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩

end PPlace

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
-- module Solutions.OAIQ842AE.Transcendence_Arith_Place_Padic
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

abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Place_Product
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place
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

open Function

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

end Emb

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_MarkedResult
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paying for the distinguished position

Proof of the marked tensor bound of §11.3 of the ABC paper. See Spec for
the interface. In the estimates of absolute values we describe bounds
on log sizes as "costs" (distinct from tensor price). We bound absolute
values at each place directly since the transport entries are integral;
this simplifies the average-smallness bookkeeping relative to
`stack:old` in the paper. The steps:

* Marked tensor with a distinguished **difference**: one layout-local
  restriction gives the requisite upper bound on price.
* Marked tensor with a distinguished **probe**: bound its absolute values.
* The number of entries in marked tensor layouts: choosing the threshold.
* For the distinguished **first probe**, apply the placewise choice
  rule, with decomposition as difference + small probe at each place.
* Use the price increment assumption at the target label.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost
namespace MarkedBound

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)
open Fintype (card)
open Data

variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)

local notation "extendK" => algebraMap (𝓞 K) K

/-- A distinguished probe centered in the first-alternative block.
Specializes to (the image of) C with a = first. -/
def distinguished (i : Fin σ.N) (a : d.Alt) : d.X → K :=
  extendK ∘ d.stack (d.spike i (d.probe i a))

/-! ## Cost of differences -/

/-! ## Absolute values -/

/-! ## Layout sizes -/

/-! ## Applying the rule -/

end MarkedBound

open MarkedBound

open OAI.NumberTheory.Transcendence.Arith NumberField Real

end OAI.NumberTheory.ABC.Cost
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_RestoreDecoder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decode a packet input up to the stacked tail error

Section 12.1 expands a tensor product of packet inputs as output plus discrepancy in
each channel. Here we **factor out** the transport scalar for each fixed block, so
expand directly with the two packet *sections*. We also modify the decoder, by
postcomposing its probe output with the target probe, so in the ideal match that probe
is restored verbatim.

`Robust` is a specification for this modified decoder. The main identity
`decode_minus` says all but the high-discrepancy terms decode to the ideal output,
because discrepancies project to zero.
-/

section

noncomputable section

open OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker

namespace OAI.NumberTheory.ABC.Cost.Restore

variable {F : Type} [Field F]
variable {n : ℕ} {B V H d : Type}

variable [Fintype V] [Fintype H]

/-- A decoder D reads packet outputs plus probe columns; with up to βn arbitrary
packet inputs it projects the packets and turns probe P into Q. -/
def Robust (β : ℝ)
    (D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F) (π : Matrix B V F)
    (plus : Fin n → Matrix V B F) (P Q : Matrix H d F) : Prop :=
  ∀ (g : Fin n → Matrix V B F) (J : Finset (Fin n)), (J.card : ℝ) ≤ β * n →
    (∀ j ∉ J, g j = plus j) →
    D * (piKronecker g ⊗ₖ P) = piKronecker (fun j => π * g j) ⊗ₖ Q

end OAI.NumberTheory.ABC.Cost.Restore
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_RestoreRoute
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restoring masks and probes on a four-site array

Routing restriction for §12.1. Given an array at A, L, M, T, send masks from L to A
and M to T; at M insert a probe and send its row to T; at T apply an arbitrary
decoder depending on that mask.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Restore

open OAI.NumberTheory.Transcendence.Tensor
open Matrix
open scoped Kronecker Classical

/-- Four single-site legs. -/
abbrev quad {S : Type} (A L M T : S) (α X Y δ : Type) : Layout S (α × X × Y × δ) :=
  (Layout.atom A α).prod ((Layout.atom L X).prod ((Layout.atom M Y).prod (.atom T δ)))

/-!
* `X, Y`: transport column, row
* `B, V`: packet input, output indices
* `α, δ`: minus, plus masks
* `I, J`: label, probe tag
* `d, H`: probe column, row
* `m, l`: mask maps
* `U`: source array, e.g., the stacked tails before restoring anything
* `P`: probe (or difference or zero) selected at M
* `D`: decoder including final postcomposition
-/

variable {F : Type} [CommSemiring F]
  {I J X Y α δ B V H d : Type} [Fintype V] [Fintype H]
  (m : X → α) (l : Y → δ)
  (U : B × X × (I × Y) × V → F)
  (P : I → J → Matrix H d F)
  (D : δ → Matrix (B × H) (V × H) F)

/-- Routed array. -/
def route : ((α × X × (I × J × Y × d) × δ) × H) × B × B → F :=
  fun (((a, x, (i, j, y, k), e), r), p, q) =>
    if a = m x ∧ e = l y then
      (D e * ((of fun v p => U (p, x, (i, y), v)) ⊗ₖ P i j)) (q, r) (p, k)
    else 0

end OAI.NumberTheory.ABC.Cost.Restore
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_RestoreTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Error of one test as a routed tensor

In §12.1 the test at A feeds the packet input into a wire; at T it applies the
decoder using that wire and the probe row. No label or other information from
M is used.

This file identifies exactly the test error for any stack on which the decoder
is robust: it is the routing (`route`) of the same stacked tail tensor for all
such stacks (`test_error`).
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Restore

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker Classical

variable {F : Type} [Field F] {n : ℕ}
variable {I J X α δ B V H d : Type}

local notation "N " t:max => (Fin n → t)
local notation "Tag" => I × J × N X × d
local notation "Base" => (N α × N X × (Tag) × N δ)
local notation "Dec" => (N δ → Matrix (N B × H) (N V × H) F)

/-- Stack entries: product of transport entries, with their associated masks
copied and a probe selected by the tag. -/
def IsStack (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F)
    (P : I → J → Matrix H d F) (U : Base × H → F) : Prop :=
  ∀ a x i j y k e r, U ((a, x, (i, j, y, k), e), r) =
    if a = m ∘ x ∧ e = l ∘ y then
      (∏ t, R i t (y t) (x t)) * P i j r k
    else 0

/-- Test kernel at A. -/
def feed (f : α → Matrix V B F) (z : Base × H) (p : N B) (v : N V) : F :=
  piKronecker (f ∘ z.1.1) v p

/-- Test kernel at T. -/
def readKernel (D : Dec) (z : Base × H) (q : N B) (v : N V) (r : H) : F :=
  D z.1.2.2.2 (q, z.2) (v, r)

end OAI.NumberTheory.ABC.Cost.Restore
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_StackBoundSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack bounds, abstract spec

Section 11 uniform bounds for stacks. Only uses that
* the leg at A is a copy of a mask read off from L;
* one can select a nondegenerate block by restriction at M.

This spec doesn't fix constants or block tag conventions.
The benchmark uses probe **row** dimension (not column as in
manuscript). We only use midpoint convexity rather than the
limiting tangent argument, doubling a lower-bound loss.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost.StackBound

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K α D V δ R : Type}

/-- Index shape of a stack in the argument.
α and δ are mask alphabets. D is transport-input.
V (the leg at M) can encode many indices including transport-output,
block tag and probe column. R is probe-row. -/
abbrev Shape (α D V δ R : Type) := (α × D × V × δ) × R

/-- Layout of a stack in the argument, A/L/M/T in manuscript order. -/
abbrev layout (A L M T : Plane) (α D V δ R : Type) :
    Layout Plane (Shape α D V δ R) :=
  ((Layout.atom A α).prod
    ((.atom L D : Layout Plane D).prod
      ((Layout.atom M V).prod (.atom T δ)))).prod (.atom T R)

/-- Wire budget for masked transport: mask to A, transport wire LM, mask to T. -/
def fee (A L M T : Plane) (α D δ : Type) : ℝ :=
  dist A L * Real.log (Nat.card α) +
  dist L M * Real.log (Nat.card D) +
  dist M T * Real.log (Nat.card δ)

/-- Stack price benchmark: fee for masks/transport, plus the cost
of sending the probe row from M to T. -/
def benchmark (A L M T : Plane) (α D δ R : Type) : ℝ :=
  fee A L M T α D δ + dist M T * Real.log (Nat.card R)

/-- Upper bound hypothesis. -/
def Copied [Zero K] (z : Shape α D V δ R → K) (mask : D → α) : Prop :=
  ∀ a x v b i, z ((a, x, v, b), i) ≠ 0 → a = mask x

/-- Constant fibres / uniform mask lengths. -/
def Balanced (mask : D → α) : Prop :=
  ∃ (I : Type) (_ : Finite I) (_ : Nonempty I) (e : D ≃ α × I), ∀ x, (e x).1 = mask x

variable [Field K]

/-- Full column rank, in the form of existence of a left inverse. -/
def HasLeftInv [Fintype R] (p : Matrix R D K) : Prop :=
  ∃ q : Matrix D R K, q * p = 1

variable {E C : Type}

/-- Lower bound hypothesis: selection of one block.
E is transport-output, C is probe column.
e and p are transport and probe matrices respectively. -/
structure Block [Fintype E] [Fintype R]
    (z : Shape α D V δ R → K) (mask : D → α) (out : E → δ)
    (e : Matrix E D K) (p : Matrix R C K) (idx : E → C → V) : Prop where
  entry : ∀ a x y c b i, z ((a, x, idx y c, b), i) =
    if a = mask x ∧ b = out y then e y x * p i c else 0
  bal_in : Balanced mask
  bal_out : Balanced out
  card_eq : Nat.card D = Nat.card E
  full_transport : HasLeftInv e
  full_probe : HasLeftInv p

/-- Mirror about the AT axis, with LM parallel to AT in our application.
Zero placements L₀, M₀ lie on path AT. -/
structure Mirror (A L M T L' M' L₀ M₀ : Plane) : Prop where
  al : dist A L' = dist A L
  lm : dist L' M' = dist L M
  mt : dist M' T = dist M T
  l_mid : L₀ = (1 / 2 : ℝ) • L + (1 / 2 : ℝ) • L'
  m_mid : M₀ = (1 / 2 : ℝ) • M + (1 / 2 : ℝ) • M'
  path : dist A T = dist A L₀ + dist L₀ M₀ + dist M₀ T

/-- For a stack with one copied mask there is a price upper bound
at the benchmark. If moreover the stack contains a full block,
the price is close to the benchmark, with a lower bound depending on
the fee change from zero placement and log probe aspect ratio. -/
def Spec : Prop :=
  ∀ {K α D V δ R : Type} [Field K]
    [Finite α] [Nonempty α] [Finite D] [Nonempty D] [Finite V]
    [Finite δ] [Nonempty δ] [Fintype R] [Nonempty R]
    (P : PlanePrice (trivAV K)) (A L M T : Plane)
    (z : Shape α D V δ R → K) (mask : D → α),
    Copied z mask →
    P.val (layout A L M T α D V δ R) z ≤ ↑(benchmark A L M T α D δ R) ∧
    ∀ {E C : Type} [Fintype E] [Finite C] [Nonempty C]
      {out : E → δ} {e : Matrix E D K} {p : Matrix R C K} {idx : E → C → V}
      {L' M' L₀ M₀ : Plane},
      Mirror A L M T L' M' L₀ M₀ → Block z mask out e p idx →
      (↑(benchmark A L M T α D δ R -
        2 * (fee A L M T α D δ - fee A L₀ M₀ T α D δ +
          dist M T * (Real.log (Nat.card R) - Real.log (Nat.card C)))) : WithBot ℝ) ≤
      P.val (layout A L M T α D V δ R) z

end OAI.NumberTheory.ABC.Cost.StackBound
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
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

namespace LowRank

theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs

theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width

theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')

theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h

theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h

theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B

theorem submatrix [Fintype q] (h : LowRank r A) (f : p → m) (g : q → n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h

/-- Rank bound by number of possibly nonzero columns. -/
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices A.submatrix id Subtype.val * V = A from this ▸ mul _ V
  ext i k
  rw [Matrix.mul_apply]
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [ite_eq_right (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [ite_eq_right (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]

end LowRank
end rank

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_Rank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared matrix rank lemmas

* Detection of rank by minors
* Invariance by field extension
* Sylvester's rank inequality

`det_submatrix_ne_zero_iff` adapts and generalizes code from
OAI/Computability/VPVNP/RankMinors.lean (OpenAI; Apache-2.0; see LICENSE).
`finrank_map_add_finrank_inf_ker` adapts code from
OAI/Computability/RationalHitting/LaurentReduction.lean (same license).
-/

section

namespace Matrix

variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]

open Set in
/-- At the rank of the matrix, the nonzero minors are precisely the pairs of
independent row and column selections. -/
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M : Matrix m n K)
    (hq : M.rank = Fintype.card q) (rows : q → m) (cols : q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    -- The selected rows span the whole row space before restriction to the columns.
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    -- Restricting both equal spaces to the selected columns preserves equality.
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

lemma exists_independent_rows (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ m, LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι, s, hs, hs', hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h : Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s, hs⟩, hi.comp _ e.injective⟩

lemma exists_independent_cols (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ n, LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)

lemma exists_submatrix_det_ne_zero [DecidableEq q] (M : Matrix m n K)
    (h : Fintype.card q ≤ M.rank) :
    ∃ (f : q ↪ m) (g : q ↪ n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN : N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g, hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f, g, (N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf, hg⟩⟩

omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M : Matrix m n K}
    {f : q → m} {g : q → n} (h : (M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _

/-- Detection of rank by (all) minors. -/
theorem le_rank_iff_minor (M : Matrix m n K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, g, h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h

end Matrix
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_MatrixApprox_Factor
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

section

variable [DecidableEq p]

/-- The skeleton decomposition by a full-rank minor. -/
theorem skeleton (hr : A.rank ≤ Fintype.card p) {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A := by
  obtain ⟨Y, hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e : A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, hY]

variable [Fintype m]

theorem le_rank_iff_op (A : Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L : Matrix p m K, ∃ R : Matrix n p K, L * A * R = 1 := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ, basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A, Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L, R, e⟩
    simpa only [e, rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)

end

variable [Fintype m]

theorem op_to_rank (A : Matrix m n K) :
    ∃ L : Matrix (Fin A.rank) m K, ∃ R : Matrix n (Fin A.rank) K, L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le

theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩

theorem rank_le_iff_factor (A : Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A := by
  constructor
  · intro h
    obtain ⟨X, Y, e⟩ := factor_rank A
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_, _, (extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X, Y, rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width

end rank

section block

variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}

variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]

theorem rank_blockDiagonal' [Field K] (M : ∀ i, Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  calc
    _ = Fintype.card (Σ i, Fin (M i).rank) := ?_
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L, blockDiagonal' R, ?_⟩
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext e)

theorem rank_blockDiagonal [Field K] (P : ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i, (P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)

theorem LowRank.blockDiagonal [Field K] (h : ∀ i, LowRank (r i) (P i)) :
    LowRank (∑ i, r i) (blockDiagonal P) := by
  rw [LowRank, rank_blockDiagonal, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)

end block

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_TailCuts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two matrix ranks of the same tail tensor

Section 12.1, "Horizontal rank" and "Vertical rank".

Rather than a spanning set for the vertical flattening, we use the explicit
factorization of each slice as a transport coefficient times a slice depending
only on label and masks; thus the vertical rank is bounded by
`N * (mMinus * mPlus)^n`. This potentially weaker bound suffices.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

/-! ## Rectangle flattenings -/

section
variable {A L M T F : Type}

/-- Horizontal transmission: left column to right column. -/
@[expose] def hcut (Z : A × L × M × T → F) : Matrix (M × T) (A × L) F :=
  Matrix.of fun mt al => Z (al.1, al.2, mt.1, mt.2)

/-- Vertical transmission: bottom row to top row. -/
@[expose] def vcut (Z : A × L × M × T → F) : Matrix (L × M) (A × T) F :=
  Matrix.of fun lm at' => Z (at'.1, lm.1, lm.2, at'.2)

end

open OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open Real (exp)

end OAI.NumberTheory.ABC.Cost
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_UpperCold
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cold prices as upper prices -/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {F : Type} [Field F]

/-- Cost of a wire at any price equals distance times log size. -/
theorem price_val_wire {v : AbsoluteValue F ℝ} (P : PlanePrice v)
    (a b : Plane) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X F) =
      ↑(dist a b * Real.log (Nat.card X)) := by
  classical
  rw [P.val_wire, Flat.Cap.width_pair]

theorem price_val_wire_le {v : AbsoluteValue F ℝ} (P : PlanePrice v)
    (a b : Plane) (X : Type) [Finite X] :
    P.val (Layout.wire a b X) (wire X F) ≤
      ↑(dist a b * Real.log (Nat.card X)) := by
  rcases isEmpty_or_nonempty X with h | h
  · rw [show wire X F = 0 from Subsingleton.elim .., P.val_zero]
    exact bot_le
  · exact (price_val_wire ..).le

end OAI.NumberTheory.ABC.Cost
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_UpperLift
attribute [-simp] _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The one-sided residue upper price

We construct a residue upper price from a sufficiently hot sample. Compare
`prices:residue` in §9 of ABC. Here we work before completion,
use globally integral lifts, and replace the o(1) comparison error by
width times log 2. For upper bounds we don't choose canonical lifts:
an upper price certifies that *some* cheap lift exists, and all operations
are done on the lifts, avoiding any comparison cost!

In two places we need to compare lifts of a nonzero tensor. Under width
and format bounds, all these costs are nonnegative (the lifts have a unit
entry), and the difference tensor of any two lifts costs ≤ 0 (we take
the temperature high enough to offset width times log of total size).
Thus they agree up to width times log 2 by pricing one lift as the other
plus the difference tensor.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Lift

open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ### Lifting through a surjective coefficient map -/

variable {X Y : Type}

section

variable {R F : Type} [CommRing R] [CommRing F] (f : R →+* F)

lemma comp_tmul (T : X → R) (U : Y → R) :
    f ∘ tmul T U = tmul (f ∘ T) (f ∘ U) :=
  funext fun _ => map_mul ..

lemma comp_tpi {I : Type} [Fintype I] {X : I → Type} (T : ∀ i, X i → R) :
    f ∘ tpi T = tpi (fun i => f ∘ T i) :=
  funext fun _ => map_prod ..

lemma comp_wire :
    f ∘ wire X R = wire X F := by
  funext x
  simp [wire]

lemma comp_sum {I : Type} [Fintype I] (T : I → X → R) :
    f ∘ (∑ i, T i) = ∑ i, f ∘ T i := by
  funext x
  simp

variable {f}

lemma lift_pure (surj : Function.Surjective f)
    {S : Type} {L : Layout S X} {T : X → F} (h : L.Pure T) :
    ∃ U : X → R, L.Pure U ∧ f ∘ U = T := by
  choose g hg using surj
  obtain ⟨s, c, a, ha, e⟩ := h
  refine ⟨fun x => g c * ∏ i ∈ s, g (a i x),
    ⟨s, g c, fun i => g ∘ a i, fun i => (ha i).then_apply g, fun _ => rfl⟩, ?_⟩
  ext
  simp [e, hg]

end

/-! ### The one-sided upper price -/

variable {K F : Type} [Field K] [NumberField K] [Field F]
variable {H : ColdPrice K} {t : ℝ} {v : FinPlace K} {red : 𝓞 K →+* F}
variable (P : H.Sample (RingHom.id K) t v) (surj : Function.Surjective red)

local notation:max "ιₐ" K:max => algebraMap (𝓞 K) K

lemma av_le_one (x : 𝓞 K) : P.av (ιₐ K x) ≤ 1 :=
  abv_le_one_of_isIntegral P.price.ultra x.property

include surj in
def upperPrice : UpperPrice F where
  Cheap {X} _ L T c := ∃ U, red ∘ U = T ∧ P.price.val L (ιₐ K ∘ U) ≤ ↑c
  mono' h hb := by
    obtain ⟨T, rfl, hT⟩ := h
    exact ⟨T, rfl, hT.trans (WithBot.coe_le_coe.mpr hb)⟩
  zero L b := ⟨0, by simp, by simp⟩
  tmul' h h' := by
    obtain ⟨T, rfl, hT⟩ := h
    obtain ⟨U, rfl, hU⟩ := h'
    refine ⟨tmul T U, comp_tmul .., ?_⟩
    rw [comp_tmul, P.price.val_tmul, WithBot.coe_add]
    exact add_le_add hT hU
  tpi h := by
    choose T he hT using h
    cases funext he
    refine ⟨tpi T, comp_tpi .., ?_⟩
    rw [comp_tpi, P.price.val_tpi, WithBot.coe_sum]
    exact Finset.sum_le_sum (fun i _ => hT i)
  sum hs hL _ h := by
    choose T he hT using h
    cases funext he
    refine ⟨_, comp_sum red T, ?_⟩
    rw [comp_sum, WithBot.coe_add]
    exact P.price.val_sum_le hs hL hT
  wire a b X := by
    refine ⟨wire _ _, comp_wire .., ?_⟩
    rw [comp_wire]
    exact price_val_wire_le ..
  res' := by
    intro X Y _ _ L M _ _ _ h hr
    obtain ⟨T, rfl, hT⟩ := h
    let := Fintype.ofFinite X
    obtain ⟨_, hp, e⟩ := (Layout.res_iff ..).mp hr
    obtain ⟨g, hg, rfl⟩ := lift_pure surj hp
    refine ⟨fun y => ∑ x, T x * g (x, y), ?_, le_trans ?_ hT⟩
    · ext; simp [e]
    · exact P.price.mono_kernel (hg.hom (ιₐ K)) (fun _ => av_le_one P _) (by simp)

/-! ### Comparing lifts -/

/-! ### The two comparisons -/

end OAI.NumberTheory.ABC.Cost.Lift
end
end

section
-- module Solutions.OAIQ842AE.ABC_Count_Statement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous vanishing: auxiliary polynomial

We seek a single nonzero polynomial in two Witt vectors, of degree ≤ D, that vanishes in
many prescribed directions at once. For each given linear coordinate change its pullback
must have

* high order in the first vector `X`,
* high divisibility by powers of the base slot of `G` after putting `X = G^e`, for each
  positive exponent.

`AuxBound` states the existence of such an auxiliary polynomial (`f₀` of the proof of
`wit:target`). Its construction is the counting argument of §3.1, `wit:count`, with a
simplification to use only second moments (fixing an exact homogeneous weight).
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {R : Type*} [CommRing R]

/-- Weight counting the first variable only. -/
def xWt (p : ℕ) (i : Fin 2 × Fin s) : ℝ :=
  if i.1 = 0 then wt p i else 0

/-- Weight counting the base slot of the first variable only. -/
def xBase [NeZero s] (i : Fin 2 × Fin s) : ℝ :=
  if i = (0, 0) then 1 else 0

variable [Fact p.Prime]

/-- Pull back by a linear change of coordinates. -/
def pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) :
    WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval <| (c.map (W.map C)).mulVec wx

variable (p)

/-- Substitute an `e`th power for the first variable. -/
def powX (e : ℕ) : WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval (p := p) ![wx 0 ^ e, wx 1]

/-- Conditions (a) and (b) of `wit:count`. -/
def Strong [NeZero s] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4) * D) f ∧ ∀ e : ℕ, 0 < e →
    Low xBase ((((e : ℝ) - 1)/2 - ε * e) * D) (powX p e f)

/-- Existence of auxiliary polynomial before differentiation for nonvanishing. -/
def AuxBound : Prop :=
  ∀ {p s T : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K] [CharP K p]
    {ι : Type} [Fintype ι] {ε D : ℝ}, D = T * (p:ℝ)^(s-1) →
    12 + 8 * (Fintype.card ι : ℝ) ≤ ε * Real.log s → 2 ≤ s → s^6 ≤ T →
    0 < ε → ε ≤ 1/100 →
    ∀ c : ι → Matrix (Fin 2) (Fin 2) (W p s K),
      ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Homog (wt p) D f ∧ ∀ i, Strong p ε D (pull (c i) f)

end OAI.NumberTheory.ABC.Count
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Count_Tilt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponentially tilted lattice points in a box

Put mass proportional to `exp(-energy / R)` on exponent vectors in a box; energy is additive
in these exponents, with a positive energy for each variable occurring in the box. This is a
product of independent truncated geometric distributions. We give two estimates for a
nonnegative linear statistic: its mean is bounded by the natural center given by complete
geometric series (`mean`), and its second moment about that center is bounded by the complete
geometric variance as soon as the box is large enough (`variance`). A direct finite summation
by parts proves both.

For counting problems with an adjustable cap on energy, the tilt is convenient: any real
function of positive tilted sum has positive unweighted sum on some energy sublevel set
(`sublevel`). These lemmas will replace the continuous simplex argument of `wit:count`.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Count.Tilt
open Finset
open Finsupp (weight single)
variable {σ : Type*}

section

def mass (energy : σ → ℝ) (R : ℝ) (x : σ →₀ ℕ) := Real.exp (-(weight energy x / R))

/-- Natural mean occupancy for one variable. -/
def μ (R e : ℝ) := (Real.exp (e / R) - 1)⁻¹

/-- Natural center for the statistic `weight w`. -/
def center (t : Finset σ) (energy w : σ → ℝ) (R : ℝ) :=
  ∑ i ∈ t, μ R (energy i) * w i

/-- Variance in the complete geometric model. -/
def varianceProxy (t : Finset σ) (energy w : σ → ℝ) (R : ℝ) :=
  ∑ i ∈ t, μ R (energy i) * (μ R (energy i) + 1) * w i ^ 2

end

end OAI.NumberTheory.ABC.Count.Tilt
end
end

section
-- module Solutions.OAIQ842AE.ABC_Count_Concentration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concentration of positive-slot degrees

The positive slots in one Witt vector have weights `p^j` and energies `j*p^j`.
On positive-slot monomials in a pair of independent vectors X and Y, tilt exponentially
as in `Tilt`. For a temperature R, the mean X-weight is at most

  M = ∑ⱼ pʲ / (exp(j pʲ / R) - 1) ≈ R ∑ⱼ 1/j,

with the second moment around M bounded by 3R² ∑ⱼ 1/j², even on a sufficiently large
finite box. Thanks to the two different scales, we can set the mean parameter in each
vector just below half the prescribed total degree D, while keeping the fluctuations
small compared with the gap.

Our output is a single linear inequality between the moments on a suitable *unweighted*
energy sublevel grid. In the count of linear conditions, the two terms will bound,
respectively, unknowns and conditions over each grid point.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Tilt Finset
open Finsupp (weight)

section

abbrev Slot (s : ℕ) := Fin 2 × Fin s
abbrev Exps (s : ℕ) := Slot s →₀ ℕ

/-- Coordinate bounds for positive-slot monomials. -/
def box (s D : ℕ) : Exps s :=
  Finsupp.equivFunOnFinite.symm fun i => if i.2.val = 0 then 0 else s * D

/-- Positive-slot monomials of bounded energy, in the box. -/
def grid (p s D : ℕ) (L : ℝ) : Finset (Exps s) :=
  (Iic (box s D)).filter fun m => weight (energy p) m ≤ L

/-- Moment estimate to give enough freedom in base exponents, on average. -/
structure Budget (p s D : ℕ) (ε K L M : ℝ) : Prop where
  big : 100 ≤ ε * D
  cutoff : L ≤ s * (D:ℝ)
  slack : (1/2 - ε/8) * D ≤ M
  half : M ≤ D / 2
  gain : 0 < ∑ x ∈ grid p s D L,
    (ε * D * (D - weight (wt p) x) - K * (16 * (weight (xWt p) x - M)^2))

end

/-- Indices of positive slots in one vector. -/
def slots (s : ℕ) := univ.filter fun i : Fin s => 0 < i.val

def both (s : ℕ) : Finset (Slot s) := univ ×ˢ slots s

variable {s p D : ℕ} {ε R K : ℝ}

def H (s : ℕ) := ∑ j ∈ slots s, (j.val : ℝ)⁻¹

end OAI.NumberTheory.ABC.Count
end
end

section
-- module Solutions.OAIQ842AE.ABC_Count_Encoding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Monomial count and packing violations

Having found an energy cutoff `L` with a favorable moment inequality, we allocate unknowns
and bound the number of coefficient extractions that will be needed per coordinate system.

We work with **exactly** homogeneous weight D (as opposed to all weights ≤ D). Each grid
point, that is, each positive-slot monomial of energy ≤ L, yields at least D − its weight
many potential monomials of this weight by distributing base powers. They give the
unknown coefficients.

On the other hand, even summing over all positive powers e we will have at most
16 x²/(ε D) violations over this grid point, where x is the deviation of its X-weight
from the mean parameter M. For each such violation we will need one coefficient extraction
(after change of coordinates and substitution of an e-th power). Indeed e ≤ 16 x/(ε D)
and a distance associated to the X base exponent fits in an interval of size x. From
homogeneity, e and the X base exponent determine the Y base exponent.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Finset
open Finsupp (weight single)

variable {s p : ℕ}

section

/-- After substituting an `e`-th power for the first variable, exact weight D
becomes exact weight eD in this grading. -/
def powWt (p e : ℕ) (i : Slot s) : ℝ := if i.1 = 0 then wt p i else e * wt p i

/-- Lower bound on X-weight. -/
def target (ε D : ℝ) := (1/2 - ε/4) * D

/-- Lower bound on X base exponent after substitution. -/
def charge (ε D : ℝ) (e : ℕ) := (((e:ℝ) - 1)/2 - ε * e) * D

/-- An allowed monomial of the auxiliary polynomial. -/
def Input (p : ℕ) (D L : ℝ) (m : Exps s) : Prop :=
  weight (wt p) m = D ∧ weight (energy p) m ≤ L

/-- A position where an output coefficient could violate a vanishing condition.

We count violations of (a) directly (so e = 1). Once (a) is imposed, we need
only count violations of (b) whose X-weight is at least e times the target in (a);
for e = 1 there is nothing to check in (b).
-/
structure Violation [NeZero s] (p : ℕ) (ε D L : ℝ) (e : ℕ) (m : Exps s) : Prop where
  pos : 0 < e
  exactWeight : weight (powWt p e) m = e * D
  energy_le : weight (energy p) m ≤ L
  issue :
    if e = 1 then weight (xWt p) m < target ε D
    else e * target ε D ≤ weight (xWt p) m ∧ (m (0, 0) : ℝ) < charge ε D e

end

variable [NeZero s]

/-! ### Positive slots and base slots -/

def tailPart (m : Exps s) := m.filter fun i => i.2 ≠ 0

def extendTerm (x : Exps s) (i j : ℕ) : Exps s :=
  x + single (0, 0) i + single (1, 0) j

variable {D : ℕ} {L ε M K : ℝ}

/-! ### Lower bound on available inputs -/

/-! ### Cost of all violations -/

def deviation (p : ℕ) (M : ℝ) (x : Exps s) := |weight (xWt p) x - M|

/- For each fixed e and positive part, violations require the X base exponent i to
lie in a short interval:
* if e=1, then i is nonnegative and i < target - (positive part X-weight),
* if e>1, then i < charge and i ≥ e * target - (positive part X-weight).

In both cases there is no room unless the deviation x of the positive part is large.
We measure in from one end to assign a positive mark at most x (actually with slack
e ε D / 16). Thus (e, mark) lies in a rectangle of size controlled by x².
-/
def mark (ε : ℝ) (D e : ℕ) (m : Exps s) : ℕ :=
  (if e = 1 then m (0, 0) else ⌊charge ε D e⌋₊ - m (0, 0)) + 1

variable {e : ℕ} {m m' : Exps s}

/-- Code space over a positive-slot monomial. -/
def rectangle (ε : ℝ) (D : ℕ) (z : ℝ) :=
  (Ioc 0 ⌊16 * z / (ε * D)⌋₊) ×ˢ (Ioc 0 ⌊z⌋₊)

end OAI.NumberTheory.ABC.Count
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Evaluation and composition on Witt variables

The basic method of proving polynomial identities is mapping to
another coefficient ring, in particular a polynomial ring. For example,
to simplify `g (waeval (...) f)`:
* apply `algHom_waeval` (or `ringHom_waeval`),
* push the resulting `W.map g` through Witt operations with `map_mul`
  etc.,
* simplify on `wx` and on `W.map C`.

We use `[simp]` for elementary formulas such as `map_waeval_wx`,
but not for composition formulas like `algHom_waeval`.
-/

section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R A B : Type*}
variable [CommRing R] [CommRing A] [CommRing B]

/-! ## Basic evaluation -/

@[simp] theorem slot_wx (i : σ) (j : Fin s) :
    (wx (p := p) (R := R) i).slot j = X (i, j) := rfl

@[simp] theorem waeval_wx (f : WP σ s R) :
    waeval (p := p) wx f = f := aeval_X_left_apply f

section
variable [Algebra R A]

@[simp] theorem waeval_X (x : σ → W p s A) (i : σ × Fin s) :
    waeval (R := R) x (X i) = (x i.1).slot i.2 :=
  aeval_X ..

@[simp] theorem waeval_C (x : σ → W p s A) (a : R) :
    waeval x (C a) = algebraMap R A a :=
  aeval_C ..

theorem waeval_monomial (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (a : R) :
    waeval x (monomial m a) =
      algebraMap R A a * m.prod fun i k => (x i.1).slot i.2 ^ k :=
  aeval_monomial ..

theorem waeval_congr {x y : σ → W p s A} (h : ∀ i, x i = y i) (f : WP σ s R) :
    waeval x f = waeval y f := by rw [funext h]

end

variable [Fact p.Prime]

@[simp] theorem waeval_zero [Algebra R A] (f : WP σ s R) :
    waeval (0 : σ → W p s A) f = algebraMap R A (constantCoeff f) := by
  simp [waeval]

@[simp] theorem waeval_zero' [Algebra R A] (f : WP σ s R) :
    waeval (fun _ => (0 : W p s A)) f = algebraMap R A (constantCoeff f) :=
  waeval_zero f

/-! ## Mapping Witt vectors -/

namespace W

@[simp] theorem map_id (x : W p s R) : map (RingHom.id R) x = x := rfl

@[simp] theorem base_map [NeZero s] {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : W p s R) :
    base (map f x) = f (base x) := rfl

@[simp] theorem map_teich {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : R) :
    map (p := p) (s := s) f (teich x) = teich (f x) := by
  ext j; simp only [slot_map, slot_teich]; split
  · rfl
  · exact map_zero _

@[simp] theorem algHom_map_C [Algebra R A] (g : MvPolynomial τ R →ₐ[R] A)
    (x : W p s R) :
    map g (map C x) = map (algebraMap R A) x := by
  ext j
  simp only [slot_map]
  exact g.commutes _

end W

@[simp] theorem map_waeval_wx [Algebra R A] (x : σ → W p s A) (i : σ) :
    W.map (waeval (R := R) x) (wx i) = x i := by ext; simp

@[simp] theorem map_map_wx (g : R →+* A) (i : σ) :
    W.map (p := p) (s := s) (map g) (wx i) = wx i := by ext; simp

@[simp] theorem map_map_map_C (g : R →+* A) (x : W p s R) :
    W.map (map (σ := σ) g) (W.map C x) = W.map C (W.map g x) := by ext; simp

/-! ## Composing with evaluation -/

theorem algHom_waeval [Algebra R A] [Algebra R B] (g : A →ₐ[R] B)
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) f :=
  comp_aeval_apply ..

theorem ringHom_waeval [Algebra R A] {S : Type*} [CommRing S] [Algebra S B]
    (g : A →+* B) (g₀ : R →+* S)
    (hg : ∀ r, g (algebraMap R A r) = algebraMap S B (g₀ r))
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g₀ f) := by
  simp only [waeval, aeval_eq_eval₂Hom, map_eval₂Hom, W.slot_map, eval₂Hom_map_hom]
  rw [show g.comp (algebraMap R A) = (algebraMap S B).comp g₀ from RingHom.ext hg]

theorem map_waeval (g : R →+* A) (x : σ → W p s (MvPolynomial τ R)) (f : WP σ s R) :
    map g (waeval x f) = waeval (fun i => W.map (map g) (x i)) (map g f) :=
  ringHom_waeval (map g) g (by simp) x f

variable (p) in
theorem algHom_eq_waeval [Algebra R A] (g : WP σ s R →ₐ[R] A) (f : WP σ s R) :
    g f = waeval (fun i => W.map g (wx (p := p) i)) f := by
  rw [← algHom_waeval, waeval_wx]

/-! ## Translations -/

@[simp] theorem shift_C (z : σ → W p s R) (a : R) :
    shift z (C a) = C a := waeval_C ..

@[simp] theorem map_shift_wx (z : σ → W p s R) (i : σ) :
    W.map (shift z) (wx i) = W.map C (z i) + wx i := map_waeval_wx ..

@[simp] theorem shift_zero (f : WP σ s R) : shift (p := p) 0 f = f := by
  simp [shift]

theorem algHom_shift [Algebra R A] (g : WP σ s R →ₐ[R] A)
    (z : σ → W p s R) (f : WP σ s R) :
    g (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i) + W.map g (wx i)) f := by
  simp [shift, algHom_waeval]

theorem waeval_shift [Algebra R A] (x : σ → W p s A)
    (z : σ → W p s R) (f : WP σ s R) :
    waeval x (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i) + x i) f := by
  simp [algHom_shift]

/-! ## Evaluating a Witt ring polynomial -/

@[simp] theorem expandW_C (a : W p s R) :
    expandW (σ := σ) (C a) = W.map C a := eval₂Hom_C ..

@[simp] theorem expandW_X (i : σ) :
    expandW (p := p) (s := s) (R := R) (X i) = wx i := eval₂Hom_X' ..

@[simp] theorem base_wx [NeZero s] (i : σ) :
    W.base (wx (p := p) (s := s) (R := R) i) = X (i, 0) := rfl

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ842AE.ABC_Count_Pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Evaluation and composition for two natural substitutions: pullback by a matrix and
substitution of a power for the first variable. -/

section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]

@[simp] theorem pull_one (f : WP (Fin 2) s R) : pull (p := p) 1 f = f := by
  rw [pull, Matrix.map_one, Matrix.one_mulVec, waeval_wx]
  · exact map_zero _
  · exact map_one _

@[simp] theorem powX_one (f : WP (Fin 2) s R) : powX p 1 f = f := by
  rw [powX, pow_one]
  have hx (x : Fin 2 → W p s (WP (Fin 2) s R)) : ![x 0, x 1] = x :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [hx, waeval_wx]

end OAI.NumberTheory.ABC.Count
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Block
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

section

open Finsupp

variable {ι σ M N : Type*}

section
variable [Finite ι] [AddCommMonoid M]

/-- Joins one exponent vector from each of finitely many blocks. -/
def joinAddEquiv : (ι → σ →₀ M) ≃+ ((ι × σ) →₀ M) :=
  addEquivFunOnFinite.symm.trans curryAddEquiv.symm

@[simp] theorem joinAddEquiv_apply (f : ι → σ →₀ M) (x : ι × σ) :
    joinAddEquiv f x = f x.1 x.2 := rfl

@[simp] theorem curry_joinAddEquiv (f : ι → σ →₀ M) (i : ι) :
    (joinAddEquiv f).curry i = f i := by
  ext; rfl

@[simp] theorem joinAddEquiv_curry (f : (ι × σ) →₀ M) :
    joinAddEquiv f.curry = f := by
  ext; rfl
end

end

open MvPolynomial

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.Unitriangular_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Unitriangular matrices

An upper unitriangular matrix is determined by its entries strictly above the diagonal.
We construct the group law by decomposing a matrix into a leading principal block and
the last column. We also describe change of scalars, dilation and block sums.
-/

section

noncomputable section

namespace OAI.LinearAlgebra

/-- Upper unitriangular matrices. -/
structure Unitriangular (n : ℕ) (R : Type*) [CommRing R] where
  toMatrix : Matrix (Fin n) (Fin n) R
  diag_one : ∀ i, toMatrix i i = 1
  below_diag_zero : ∀ {i j}, j < i → toMatrix i j = 0

namespace Unitriangular

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {m n k : ℕ}

instance instCoeFunForallFinForall : CoeFun (Unitriangular n R) (fun _ => Fin n → Fin n → R) := ⟨toMatrix⟩

attribute [simp] diag_one

theorem toMatrix_injective : Function.Injective (toMatrix : Unitriangular n R → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
  rfl

@[ext] theorem ext {x y : Unitriangular n R} (h : ∀ i j, x i j = y i j) : x = y :=
  toMatrix_injective (Matrix.ext h)

theorem ext_lt {x y : Unitriangular n R} (h : ∀ i j, i < j → x i j = y i j) : x = y := by
  ext i j
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h i j h'
  · rw [h', diag_one, diag_one]
  · rw [x.below_diag_zero h', y.below_diag_zero h']

/-- Strictly upper triangular indices. -/
abbrev UpperIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- Build from upper entries. -/
def ofUpper (f : UpperIndex n → R) : Unitriangular n R where
  toMatrix := Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
  diag_one i := by simp
  below_diag_zero h := by simp [h.not_gt, h.ne']

theorem ofUpper_apply (f : UpperIndex n → R) {i j} (h : i < j) : ofUpper f i j = f ⟨(i, j), h⟩ :=
  dite_eq_left h

/-- Identify by upper entries. -/
def upperEquiv : Unitriangular n R ≃ (UpperIndex n → R) where
  toFun x ij := x ij.val.1 ij.val.2
  invFun := ofUpper
  left_inv _ := ext_lt (fun _ _ h => ofUpper_apply _ h)
  right_inv _ := funext (fun ij => ofUpper_apply _ ij.property)

@[simp] theorem upperEquiv_apply (x : Unitriangular n R) (ij) :
    upperEquiv x ij = x ij.val.1 ij.val.2 := rfl

instance instOne : One (Unitriangular n R) where
  one := ⟨1, fun _ => Matrix.one_apply_eq _, fun h => Matrix.one_apply_ne h.ne'⟩

theorem one_apply_ne {i j} (h : i ≠ j) : (1 : Unitriangular n R) i j = 0 :=
  Matrix.one_apply_ne h

theorem toMatrix_one : (1 : Unitriangular n R).toMatrix = 1 := rfl

instance instMul : Mul (Unitriangular n R) where
  mul x y := {
    toMatrix := x.toMatrix * y.toMatrix
    diag_one i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [diag_one, diag_one, one_mul]
      · intro j _ h
        rcases h.lt_or_gt with h|h
        · rw [x.below_diag_zero h, zero_mul]
        · rw [y.below_diag_zero h, mul_zero]
    below_diag_zero {i j} h := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rcases lt_or_ge k i with h'|h'
      · rw [x.below_diag_zero h', zero_mul]
      · rw [y.below_diag_zero (h.trans_le h'), mul_zero] }

theorem toMatrix_mul (x y : Unitriangular n R) : (x * y).toMatrix = x.toMatrix * y.toMatrix := rfl

theorem mul_apply (x y : Unitriangular n R) (i j) :
    (x * y) i j = ∑ k, x i k * y k j := rfl

instance instMonoid : Monoid (Unitriangular n R) where
  mul_assoc x y z := toMatrix_injective (mul_assoc x.toMatrix y.toMatrix z.toMatrix)
  one_mul x := toMatrix_injective (one_mul x.toMatrix)
  mul_one x := toMatrix_injective (mul_one x.toMatrix)

instance instSubsingletonOfNatNat : Subsingleton (Unitriangular 0 R) :=
  ⟨fun _ _ => ext fun i => i.elim0⟩

instance instSubsingletonOfNatNat_1 : Subsingleton (Unitriangular 1 R) :=
  ⟨fun _ _ => ext_lt fun _ _ h => (h.ne (Subsingleton.elim ..)).elim⟩

/-- Action on column vectors. -/
def actVec (x : Unitriangular n R) := x.toMatrix.mulVecLin

@[simp] theorem actVec_one (v) : (1 : Unitriangular n R).actVec v = v := by
  simp [actVec, toMatrix_one]

@[simp] theorem actVec_mul (x y : Unitriangular n R) (v) :
    (x * y).actVec v = x.actVec (y.actVec v) := by
  simp only [actVec, toMatrix_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]

/-- Restrict to a leading principal submatrix. -/
def leadingBlock (h : m ≤ n) : Unitriangular n R →* Unitriangular m R where
  toFun x := {
    toMatrix := x.toMatrix.submatrix (Fin.castLE h) (Fin.castLE h)
    diag_one _ := x.diag_one _
    below_diag_zero h := x.below_diag_zero h }
  map_one' := ext_lt fun i j hij => by
    change (1 : Unitriangular n R) (i.castLE h) (j.castLE h) = _
    rw [one_apply_ne hij.ne, one_apply_ne ((Fin.castLE_injective h).ne hij.ne)]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    change (x * y) (i.castLE h) (j.castLE h) = _
    rw [mul_apply]
    refine (Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ (fun _ => rfl)).symm
    intro k hk
    rw [Fin.range_castLE] at hk
    have : j.castLE h < k := show j.val < k.val from j.isLt.trans_le (le_of_not_gt hk)
    rw [y.below_diag_zero this, mul_zero]

@[simp] theorem leadingBlock_self (x : Unitriangular n R) : leadingBlock (Nat.le_refl n) x = x := rfl

@[simp] theorem leadingBlock_leadingBlock (h : k ≤ m) (h' : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (leadingBlock h' x) = leadingBlock (h.trans h') x := rfl

section Column

/-- Last column, without its final 1. -/
def lastCol (x : Unitriangular (n + 1) R) : Fin n → R :=
  fun i => x i.castSucc (Fin.last n)

theorem lastCol_apply (x : Unitriangular (n + 1) R) (i) :
    x.lastCol i = x i.castSucc (Fin.last n) := rfl

@[simp] theorem lastCol_one : (1 : Unitriangular (n + 1) R).lastCol = 0 :=
  funext fun _ => one_apply_ne (Fin.castSucc_lt_last _).ne

theorem lastCol_mul (x y : Unitriangular (n + 1) R) :
    (x * y).lastCol = (leadingBlock (Nat.le_succ n) x).actVec y.lastCol + x.lastCol := by
  funext i
  rw [lastCol_apply, mul_apply, Fin.sum_univ_castSucc, diag_one, mul_one]
  rfl

theorem ext_lastCol {x y : Unitriangular (n + 1) R}
    (h : leadingBlock (Nat.le_succ n) x = leadingBlock (Nat.le_succ n) y) (hc : x.lastCol = y.lastCol) :
    x = y := by
  apply ext_lt
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact ((Fin.le_last _).not_gt hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact congrFun hc i
    | cast j => exact congrArg (fun z : Unitriangular n R => z i j) h

/-- Append the given last column. -/
def snoc (x : Unitriangular n R) (v : Fin n → R) : Unitriangular (n + 1) R where
  toMatrix := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i =>
      Fin.lastCases (v i) (x i) j) i
  diag_one i := by induction i using Fin.lastCases <;> simp
  below_diag_zero {i j} hij := by
    induction j using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [x.below_diag_zero (show j < i from hij)]

@[simp] theorem snoc_cast (x : Unitriangular n R) (v) (i j : Fin n) :
    x.snoc v i.castSucc j.castSucc = x i j := by simp [snoc]

@[simp] theorem snoc_last (x : Unitriangular n R) (v) (i : Fin n) :
    x.snoc v i.castSucc (Fin.last n) = v i := by simp [snoc]

@[simp] theorem leadingBlock_snoc (x : Unitriangular n R) (v) :
    leadingBlock (Nat.le_succ n) (x.snoc v) = x :=
  ext fun _ _ => snoc_cast ..

@[simp] theorem lastCol_snoc (x : Unitriangular n R) (v) : (x.snoc v).lastCol = v :=
  funext fun _ => snoc_last ..

@[simp] theorem snoc_lastCol (x : Unitriangular (n + 1) R) :
    (leadingBlock (Nat.le_succ n) x).snoc x.lastCol = x :=
  ext_lastCol (leadingBlock_snoc ..) (lastCol_snoc ..)

@[simp] theorem snoc_zero : (1 : Unitriangular n R).snoc 0 = 1 := by
  apply ext_lastCol <;> simp

end Column

theorem exists_inv (x : Unitriangular n R) : ∃ y, y * x = 1 := by
  induction n with
  | zero => exact ⟨1, Subsingleton.elim ..⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih (leadingBlock (Nat.le_succ n) x)
    exact ⟨y.snoc (-y.actVec x.lastCol), by apply ext_lastCol <;> simp [lastCol_mul, hy]⟩

instance instGroup : Group (Unitriangular n R) where
  inv x := (exists_inv x).choose
  inv_mul_cancel x := (exists_inv x).choose_spec

section Map

/-- Entrywise application of a ring map. -/
def map (f : R →+* S) : Unitriangular n R →* Unitriangular n S where
  toFun x := {
    toMatrix := x.toMatrix.map f
    diag_one i := by rw [Matrix.map_apply, diag_one, map_one]
    below_diag_zero h := by rw [Matrix.map_apply, x.below_diag_zero h, map_zero] }
  map_one' := ext_lt fun _ _ hij => by
    dsimp only
    rw [Matrix.map_apply, one_apply_ne hij.ne, one_apply_ne hij.ne, map_zero]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    simp only [Matrix.map_apply, mul_apply, map_sum, map_mul]

@[simp] theorem map_apply (f : R →+* S) (x : Unitriangular n R) (i j) :
    map f x i j = f (x i j) := rfl

@[simp] theorem map_id (x : Unitriangular n R) : map (RingHom.id R) x = x := rfl

@[simp] theorem leadingBlock_map (f : R →+* S) (h : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (map f x) = map f (leadingBlock h x) := rfl

@[simp] theorem lastCol_map (f : R →+* S) (x : Unitriangular (n + 1) R) :
    (map f x).lastCol = f ∘ x.lastCol := rfl

@[simp] theorem map_snoc (f : R →+* S) (x : Unitriangular n R) (v) :
    map f (x.snoc v) = (map f x).snoc (f ∘ v) := by
  apply ext_lastCol <;> simp

end Map

section Scale

/-- Positive-weight dilation. No assumption that the parameter is a unit. -/
def scale (a : R) : Unitriangular n R →* Unitriangular n R where
  toFun x := {
    toMatrix := Matrix.of fun i j => a ^ (j.val - i.val) * x i j
    diag_one i := by simp
    below_diag_zero h := by rw [Matrix.of_apply, x.below_diag_zero h, mul_zero] }
  map_one' := ext_lt fun i j h => by
    change _ * (1 : Unitriangular n R) i j = _
    rw [one_apply_ne h.ne, mul_zero]
  map_mul' x y := ext_lt fun i j hij => by
    rw [mul_apply]
    simp only [Matrix.of_apply, mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_or_ge k i with h|h
    · simp only [x.below_diag_zero h, zero_mul, mul_zero]
    rcases lt_or_ge j k with h'|h'
    · simp only [y.below_diag_zero h', mul_zero]
    rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, pow_add,
      mul_mul_mul_comm]

end Scale

end Unitriangular

end OAI.LinearAlgebra
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_GroupDefs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates on the unitriangular group

The unitriangular group `G` and special elements `simple`, `central`
of Section 6, in terms of `OAI.LinearAlgebra.Unitriangular`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.LinearAlgebra

variable {s : ℕ} {R : Type*} [CommRing R]

/-- Upper unitriangular group. -/
abbrev G (s : ℕ) (R : Type*) [CommRing R] := Unitriangular (s+1) R

/-- Upper triangular position, or positive root. -/
@[ext] structure Root (s : ℕ) where
  i : Fin (s+1)
  j : Fin (s+1)
  lt : i < j
  deriving DecidableEq

instance instFintypeRoot : Fintype (Root s) := Fintype.ofInjective
  (fun r => (r.i, r.j)) (fun _ _ h => Root.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- First superdiagonal (simple root). -/
def Root.simple (i : Fin s) : Root s :=
  ⟨i.castSucc, i.succ, Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)⟩

/-- Top right corner (highest root). -/
def Root.top (s : ℕ) [NeZero s] : Root s :=
  ⟨0, Fin.last _, Fin.mk_lt_mk.mpr (NeZero.pos _)⟩

/-- Superdiagonal number (height of the root). -/
def Root.step (r : Root s) : ℕ := r.j.val - r.i.val

/-- Coordinate of a unitriangular matrix off diagonal. -/
def entry (g : G s R) (r : Root s) : R :=
  g r.i r.j

/-- Make a matrix by specifying upper triangular coordinates. -/
def G.ofEntry (f : Root s → R) : G s R :=
  Unitriangular.ofUpper fun ij => f ⟨ij.val.1, ij.val.2, ij.property⟩

/-- Upper unitriangular transvection. -/
def Root.elem (r : Root s) (x : R) : G s R where
  toMatrix := Matrix.transvection r.i r.j x
  diag_one i := by
    have h : ¬ (r.i = i ∧ r.j = i) := fun h => r.lt.ne (h.1.trans h.2.symm)
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.single_apply, ite_eq_right h, add_zero]
  below_diag_zero {i j} l := by
    have h : ¬ (r.i = i ∧ r.j = j) := by
      rintro ⟨rfl, rfl⟩
      exact r.lt.not_gt l
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne l.ne',
      Matrix.single_apply, ite_eq_right h, add_zero]

/-- Elementary move. -/
def simple (i : Fin s) (x : R) : G s R := (Root.simple i).elem x

/-- Central translation. -/
def central (s : ℕ) [NeZero s] (x : R) : G s R := (Root.top s).elem x

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Steps and root decompositions
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

namespace Root

variable {s : ℕ}

@[simp] theorem simple_i (i : Fin s) : (simple i).i = i.castSucc := rfl

@[simp] theorem simple_j (i : Fin s) : (simple i).j = i.succ := rfl

@[simp] theorem step_simple (i : Fin s) : (simple i).step = 1 := by
  simp [step]

@[simp] theorem top_i [NeZero s] : (top s).i = 0 := rfl

@[simp] theorem top_j [NeZero s] : (top s).j = Fin.last s := rfl

@[simp] theorem step_top [NeZero s] : (top s).step = s := by
  simp [step]

theorem step_pos (r : Root s) : 0 < r.step := Nat.sub_pos_of_lt r.lt

theorem step_le (r : Root s) : r.step ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ r.j.isLt)

/-- Indexing a decomposition into two positive roots. -/
abbrev Mid (r : Root s) := {k // r.i < k ∧ k < r.j}

def left (r : Root s) (k : r.Mid) : Root s := ⟨r.i, k, k.property.1⟩

def right (r : Root s) (k : r.Mid) : Root s := ⟨k, r.j, k.property.2⟩

@[simp] theorem left_i (r : Root s) (k : r.Mid) : (r.left k).i = r.i := rfl

@[simp] theorem left_j (r : Root s) (k : r.Mid) : (r.left k).j = k.val := rfl

@[simp] theorem right_i (r : Root s) (k : r.Mid) : (r.right k).i = k.val := rfl

@[simp] theorem right_j (r : Root s) (k : r.Mid) : (r.right k).j = r.j := rfl

theorem step_add (r : Root s) (k : r.Mid) :
    (r.left k).step + (r.right k).step = r.step := by
  simp only [step, left_i, left_j, right_i, right_j]
  have := k.property
  omega

theorem step_left_lt (r : Root s) (k : r.Mid) : (r.left k).step < r.step := by
  have := r.step_add k
  have := (r.right k).step_pos
  omega

theorem step_right_lt (r : Root s) (k : r.Mid) : (r.right k).step < r.step := by
  have := r.step_add k
  have := (r.left k).step_pos
  omega

end Root

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Group
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Root-entry calculations

Multiplication law, elementary transvections and central translations.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.LinearAlgebra

variable {s : ℕ} {R S : Type*} [CommRing R] [CommRing S]

@[simp] theorem entry_ofEntry (f : Root s → R) (r : Root s) :
    entry (G.ofEntry f) r = f r :=
  Unitriangular.ofUpper_apply _ r.lt

@[simp] theorem entry_map (f : R →+* S) (g : G s R) (r : Root s) :
    entry (Unitriangular.map f g) r = f (entry g r) := rfl

@[simp] theorem entry_one (r : Root s) : entry (1 : G s R) r = 0 :=
  Unitriangular.one_apply_ne r.lt.ne

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Inflate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading blockwise coefficients of a polynomial matrix

Map a polynomial matrix `F` to a larger scalar matrix:
record the coefficients of `M * F` for each chosen test monomial
`M`. This commutes with right multiplication by scalar matrices.
Feeding blockwise product inputs (represented here as Kronecker
products) associated to blockwise substitutions allows us to invoke
local coefficient identities after substitution. This file packages
the formal linear algebra for that step of robust decoding (§6).
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Matrix Kronecker

variable {ι V σ k : Type*} [CommRing k]

/-- Blockwise substitution. -/
def inBlocks (f : ι → σ → MvPolynomial σ k) :
    MvPolynomial (ι × σ) k →ₐ[k] MvPolynomial (ι × σ) k :=
  aeval fun x => rename (Prod.mk x.1) (f x.1 x.2)

/-- Substitution action on a finite set of coefficients (row-vector convention). -/
def substMatrix (addr : V → σ →₀ ℕ) (f : σ → MvPolynomial σ k) : Matrix V V k :=
  Matrix.of fun v w => (aeval f (monomial (addr v) (1 : k))).coeff (addr w)

variable [Fintype ι]

/-- The joint monomial indexed by choosing one address in each block. -/
def joint (addr : V → σ →₀ ℕ) (v : ι → V) : (ι × σ) →₀ ℕ :=
  joinAddEquiv (addr ∘ v)

/-- Row vector of joint coefficients. -/
def coeffRow (addr : V → σ →₀ ℕ) (g : MvPolynomial (ι × σ) k) (v : ι → V) : k :=
  g.coeff (joint addr v)

variable [DecidableEq ι] [Fintype V]

variable {B R D : Type*}

/-- A joint test monomial. -/
def testMonomial (addr : V → σ →₀ ℕ) (incl : B → V) (b : ι → B) :
    MvPolynomial (ι × σ) k :=
  monomial (joint addr (incl ∘ b)) 1

/-- Record joint coefficients of `M * F` for every test monomial `M`. -/
def inflate (addr : V → σ →₀ ℕ) (incl : B → V)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) :
    Matrix ((ι → B) × D) ((ι → V) × R) k :=
  Matrix.of fun x y => coeffRow addr (testMonomial addr incl x.1 * F x.2 y.2) y.1

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_SlotDefs
attribute [-simp] _root_.OAI.NumberTheory.ABC.Decoder.Root.step_simple _root_.OAI.NumberTheory.ABC.Decoder.Root.step_top _root_.OAI.NumberTheory.ABC.Decoder.Root.top_i _root_.OAI.NumberTheory.ABC.Decoder.Root.top_j
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and weights on the normal-form space

See Section 6. A slot specifies a Witt-vector coordinate on an upper
triangular entry, limited by that entry's step.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

variable {s : ℕ}

/-- Coordinate of normal-form space. -/
@[ext] structure Slot (s : ℕ) where
  root : Root s
  idx : Fin s
  lt : idx.val < root.step
  deriving DecidableEq

instance instFintypeSlot : Fintype (Slot s) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Slot on the central entry. -/
def Slot.central [NeZero s] (j : Fin s) : Slot s :=
  ⟨Root.top s, j, by simp [Root.step, Root.top]⟩

/-- Weight used to measure orders of jets. -/
def smallWt (p : ℕ) (v : Slot s) : ℝ :=
  (p : ℝ)^v.idx.val

/-- Weight used to measure degrees. -/
def carnot (p : ℕ) (v : Slot s) : ℝ :=
  v.root.step * smallWt p v

/-- Monomial basis of the space dual to the decoder's ambient space. -/
abbrev Ambient (p s q : ℕ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (s:ℝ)^2 * q * (p:ℝ)^(s-1)}

/-- Indices for low jets and monomial test functionals. -/
abbrev Aperture (p s q : ℕ) (a : ℝ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_MvPolynomial_Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]

@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]


@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a

theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m

theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m

theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m

end MvPolynomial
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Orbit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normal-form space interface for packets

The coordinates before translation are the variables indexed by `Slot`,
including `centerVar`. For each unitriangular group element require a
translated generic point, subject to triangularity and degree bounds.
Additionally require

* access to the central coordinates after undoing a mask;
* paths for elementary moves, with change of increment preserving
  through-weight jet equalities.

See “Central translations and elementary moves”, the degree calculation in
“Decoding with unrestricted factors”, and “Lowering the degree on an
elementary line”. We anchor each path at a prescribed integer rather than
appealing separately to independence from a choice of lift.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open MvPolynomial OAI.NumberTheory.ABC.Witt

/-- Central vector of the generic point. -/
def centerVar (p s : ℕ) [NeZero s] :
    W p s (MvPolynomial (Slot s) (ZMod p)) :=
  W.mk fun j => X (Slot.central j)

/-- Family of polynomial shifts to be realized by unitriangular action. -/
structure Orbit (p s : ℕ) [Fact p.Prime] [NeZero s] where
  /-- Point obtained by translating generic normal coordinates. -/
  point : G s ℤ → Slot s → MvPolynomial (Slot s) (ZMod p)
  deg g v : Deg (carnot p) (carnot p v) (point g v)
  /-- Translation unitriangular wrt Carnot weight. -/
  tri g (n m : Slot s →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      coeff m (aeval (point g) (monomial n (1 : ZMod p))) = if n = m then 1 else 0
  /-- Reading the center after undoing a mask. -/
  center (g : G s ℤ) : ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
    WDeg (carnot p) s θ ∧ ∀ y : ℤ,
      W.map (aeval (point (g * central s y))) θ = y + centerVar p s
  /-- Path anchored at parameter `t`, controlled locally about each parameter `x`. -/
  line (g : G s ℤ) (i : Fin s) (t : ℤ) :
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point (g * simple i t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (g * simple i x) v)

/-- Interface existence. -/
def OrbitStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s], Nonempty (Orbit p s)

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Packet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Families of packets

The abstract projection/section data used by the decoding and transport
arguments (manuscript §§6–8). Concrete packets arise as low-order jets
at points of a unipotent homogeneous space.
-/

section

namespace OAI.NumberTheory.ABC.Decoder

/-- A family of packets in a common ambient space with common projection.
We use matrices throughout: spaces `V`, `B` here are coordinate index sets. -/
structure Packet (G : Type) (p : ℕ) [Fact p.Prime] where
  V : Type
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  π : Matrix B V (ZMod p)
  F : G → Matrix V B (ZMod p)
  left_inv (g : G) : π * F g = 1

attribute [instance]
  Packet.finV Packet.finB Packet.inhV Packet.inhB Packet.decV Packet.decB

/-- One family of packets per prime. -/
abbrev PacketSys (G : Type) := ∀ (p : ℕ) [Fact p.Prime], Packet G p

end OAI.NumberTheory.ABC.Decoder
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_PacketStrong
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative and interpolation predicates for packet families

Indexing by integral masks suffices. Along a simple-root line, any single
packet basis element at an integer node is the value of a low-degree
polynomial whose first few Taylor coefficients at all integer nodes lie
in prescribed (slightly larger) packets.
-/

section

namespace OAI.NumberTheory.ABC.Decoder

open Polynomial

structure Packet.Strong {s p : ℕ} [Fact p.Prime] (P : Packet (G s ℤ) p)
    (a : ℝ) (q : ℕ) : Prop where
  dim : (Fintype.card P.V : ℝ) ≤ (8 * (s : ℝ)^2 / a)^(s^3 : ℕ) * Fintype.card P.B
  pop : Fintype.card P.V ≤ (4 * s^2 * q * p^s + 1)^(s^3)
  line : ∀ (σ : ℝ), 0 < σ → σ ≤ a / (2 * (s : ℝ)^3) → (s : ℝ)^3 ≤ σ * q →
    ∃ B : G s ℤ → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g, LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1 + 4 * (s : ℝ)^3 * σ / a) * Fintype.card P.B) ∧
      ∀ (g : G s ℤ) (i : Fin s) (t : ℤ) (b : P.B),
        ∃ w : P.V → Polynomial (ZMod p),
          (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
          (∀ v, (w v).eval (t : ZMod p) = P.F (g * simple i t) v b) ∧
          ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
            (fun v => (taylor (x : ZMod p) (w v)).coeff h) ∈ B (g * simple i x)

def PacketSys.Strong {s : ℕ} (P : PacketSys (G s ℤ))
    (a : ℝ) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (P p).Strong a q

end OAI.NumberTheory.ABC.Decoder
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_WeightsSupport
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tools for weights and support

* Linearity, bounds and finite boxes for `Finsupp.weight` (we always
  use source `σ →₀ ℕ`).
* Rules for support predicates on multivariate polynomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

section

open Finsupp

variable {σ τ M : Type*}

section
variable [AddCommMonoid M]

theorem weight_zero (m : σ →₀ ℕ) : weight (0 : σ → M) m = 0 := by
  simp [weight_apply]

variable [Preorder M] [IsOrderedAddMonoid M] {w v : σ → M}

theorem weight_nonneg (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) : 0 ≤ weight w m :=
  sum_nonneg fun i _ => nsmul_nonneg (hw i) _

theorem weight_mono (h : ∀ i, w i ≤ v i) (m : σ →₀ ℕ) : weight w m ≤ weight v m :=
  Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (h i) _

theorem weight_monotone (hw : ∀ i, 0 ≤ w i) :
    Monotone (fun m : σ →₀ ℕ => weight w m) := by
  intro m n h
  obtain ⟨k, rfl⟩ := le_iff_exists_add.mp h
  simp only [map_add]
  exact le_add_of_nonneg_right (weight_nonneg hw k)

theorem nsmul_le_weight (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) (i : σ) :
    m i • w i ≤ weight w m := by
  rw [← weight_single]
  exact weight_monotone hw (single_le_iff.mpr le_rfl)

end

theorem weight_neg [AddCommGroup M] (w : σ → M) (m : σ →₀ ℕ) :
    weight (-w) m = - weight w m := by
  simp only [weight_apply, Pi.neg_apply, smul_neg, sum_neg]

theorem weight_natCast [Semiring M] (w : σ → ℕ) (m : σ →₀ ℕ) :
    weight (fun i => (w i : M)) m = (weight w m : M) := by
  simp [weight_apply, sum, nsmul_eq_mul]

theorem weight_smul [Semiring M] (c : M) (w : σ → M) (m : σ →₀ ℕ) :
    weight (c • w) m = c * weight w m := by
  simp only [weight_apply, sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_smul_comm]

theorem weight_one [Semiring M] (m : σ →₀ ℕ) :
    weight (1 : σ → M) m = (↑(degree m) : M) := by
  simp [weight_apply, sum, degree_apply]

end

open MvPolynomial
variable {σ R S K ι : Type*}

/-- Finite monomial basis under any strictly positive weight bound. -/
theorem finite_weight_le [Finite σ] {w : σ → ℝ} (hw : ∀ i, 0 < w i) (d : ℝ) :
    Finite {m : σ →₀ ℕ // Finsupp.weight w m ≤ d} := by
  let φ (m : {m : σ →₀ ℕ // Finsupp.weight w m ≤ d}) (i : σ) : Fin (⌊d / w i⌋₊ + 1) :=
    ⟨m.val i, Nat.lt_succ_of_le (Nat.le_floor <| (le_div_iff₀ (hw i)).mpr <| by
      rw [← nsmul_eq_mul]
      exact (nsmul_le_weight (fun j => (hw j).le) _ i).trans m.property)⟩
  refine Finite.of_injective φ fun m n h => Subtype.ext ?_
  ext i
  exact congrArg Fin.val (congrFun h i)

variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q : (σ →₀ ℕ) → Prop} {f g : MvPolynomial σ R}

@[simp] theorem OnSupp.zero : OnSupp P (0 : MvPolynomial σ R) :=
  (restrictSupport R {m | P m}).zero_mem

theorem OnSupp.add (hf : OnSupp P f) (hg : OnSupp P g) : OnSupp P (f + g) :=
  (restrictSupport R {m | P m}).add_mem hf hg

theorem OnSupp.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, OnSupp P (p i)) :
    OnSupp P (∑ i ∈ s, p i) :=
  (restrictSupport R {m | P m}).sum_mem h

theorem OnSupp.neg {f : MvPolynomial σ K} (hf : OnSupp P f) : OnSupp P (-f) :=
  (restrictSupport K {m | P m}).neg_mem hf

theorem OnSupp.smul {M : Type*} [SMulZeroClass M R] (hf : OnSupp P f) (r : M) :
    OnSupp P (r • f) :=
  fun _ h => hf _ (support_smul h)

theorem OnSupp.map (hf : OnSupp P f) (φ : R →+* S) : OnSupp P (map φ f) :=
  fun _ h => hf _ (support_map_subset _ _ h)

theorem OnSupp.monomial {m : σ →₀ ℕ} {r : R} (h : P m) : OnSupp P (monomial m r) :=
  fun _ hn => (Finset.mem_singleton.mp (support_monomial_subset hn)).symm ▸ h

theorem OnSupp.mul {U : (σ →₀ ℕ) → Prop} (hf : OnSupp P f) (hg : OnSupp Q g)
    (h : ∀ m n, P m → Q n → U (m + n)) :
    OnSupp U (f * g) := by
  classical
  intro i hi
  obtain ⟨m, hm, n, hn, rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
  exact h _ _ (hf _ hm) (hg _ hn)

theorem OnSupp.coeff_eq_zero {m : σ →₀ ℕ} (hf : OnSupp P f) (h : ¬P m) :
    f.coeff m = 0 :=
  notMem_support_iff.mp (fun hm => h (hf _ hm))

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Slot
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.entry_map _root_.OAI.NumberTheory.ABC.Decoder.entry_ofEntry _root_.OAI.NumberTheory.ABC.Decoder.entry_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing the weights

Small weight ≤ Carnot weight ≤ `s` × small weight.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open Finsupp

variable {s : ℕ} (p : ℕ)

@[simp] theorem Slot.central_root [NeZero s] (i : Fin s) :
    (Slot.central i).root = Root.top s := rfl

@[simp] theorem Slot.central_idx [NeZero s] (i : Fin s) :
    (Slot.central i).idx = i := rfl

theorem smallWt_nonneg (v : Slot s) : 0 ≤ smallWt p v := by unfold smallWt; positivity

theorem smallWt_le_carnot (v : Slot s) : smallWt p v ≤ carnot p v :=
  le_mul_of_one_le_left (smallWt_nonneg ..) (by exact_mod_cast show 1 ≤ _ from v.root.step_pos)

theorem carnot_le (v : Slot s) : carnot p v ≤ s * smallWt p v :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast v.root.step_le) (smallWt_nonneg ..)

theorem weight_carnot_le (m : Slot s →₀ ℕ) :
    weight (carnot p) m ≤ s * weight (smallWt p) m := by
  rw [← Witt.weight_smul]
  exact Witt.weight_mono (fun v => carnot_le p v) m

variable {p} {q : ℕ} {a : ℝ}

theorem Aperture.carnot_le (ha : a ≤ 1) (m : Aperture p s q a) :
    weight (carnot p) m.val ≤ (s:ℝ)^2 * q * (p:ℝ)^(s-1) := by
  refine (weight_carnot_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left m.property (Nat.cast_nonneg s)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  have hs : (s:ℝ) ≤ s^2 := by exact_mod_cast show s ≤ s^2 by nlinarith
  gcongr
  exact (mul_le_of_le_one_right (by positivity) ha).trans hs

/-- Aperture indices lie in the ambient set. -/
def Aperture.embed (ha : a ≤ 1) : Aperture p s q a ↪ Ambient p s q where
  toFun m := ⟨m.val, by
    refine (m.carnot_le ha).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : Ambient p s q => v.val) h)

@[simp] theorem Aperture.val_embed (ha : a ≤ 1) (m : Aperture p s q a) :
    (Aperture.embed ha m).val = m.val := rfl

instance instNonemptyAmbient : Nonempty (Ambient p s q) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩

variable (p) [Fact p.Prime]

theorem one_le_smallWt (v : Slot s) : 1 ≤ smallWt p v :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)

theorem one_le_carnot (v : Slot s) : 1 ≤ carnot p v :=
  (one_le_smallWt ..).trans (smallWt_le_carnot ..)

/-- Bounding box for degrees, hence for the dimension.
We explicitly mark noncomputable to avoid a compiler panic (LCNF boxing). -/
noncomputable def degreeBox {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (d : ℝ) :
    {m : ι →₀ ℕ // weight w m ≤ d} ↪ (ι → Fin (⌊d⌋₊ + 1)) where
  toFun m i := ⟨m.val i, by
    apply Nat.lt_succ_of_le
    refine (le_degree _ _).trans ?_
    apply Nat.le_floor
    rw [← Witt.weight_one]
    exact (Witt.weight_mono (v := w) hw m.val).trans m.property⟩
  inj' _ _ h := Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))

instance instFintypeAmbient : Fintype (Ambient p s q) :=
  Fintype.ofInjective _ (degreeBox (one_le_carnot p) _).injective

instance instFintypeAperture : Fintype (Aperture p s q a) :=
  Fintype.ofInjective _ (degreeBox (one_le_smallWt p) _).injective

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_PacketFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interface between an orbit and the decoder

A frame picks a section of the common projection for each mask. Its defining
property `liftAmbient` tracks how to write functionals as combinations of
translated coefficient functionals. This is used at both ordinary channels
(where the input comes from the section) and unrestricted channels.
-/

section

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder

open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s]

/-- Rows indexed by ambient test monomials, columns by translated coefficient
functionals. -/
def Orbit.pointMat (o : Orbit p s) (q : ℕ) (g : G s ℤ) :
    Matrix (Ambient p s q) (Ambient p s q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val

/-- Projection selecting the common test coordinates. -/
def testProj (p s q : ℕ) (a : ℝ) :
    Matrix (Aperture p s q a) (Ambient p s q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0

structure FrameData (o : Orbit p s) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p s q a)
  frame : G s ℤ → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)
  left_inv (g : G s ℤ) : testProj p s q a * frame g = 1
  /-- Any input can be written in translated coefficients. For the section,
  this uses only coefficients in the prescribed aperture. -/
  liftAmbient (g : G s ℤ)
      (P : Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)) :
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p s q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)

def FrameData.packet {o : Orbit p s} {q : ℕ} {a : ℝ}
    (d : FrameData o q a) : Packet (G s ℤ) p where
  V := Ambient p s q
  B := Aperture p s q a
  inhB := d.nonempty
  π := testProj p s q a
  F := d.frame
  left_inv := d.left_inv

/-- Packet realization (Sections 6.2 and 7.2). -/
def FrameStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s] (o : Orbit p s)
    (q : ℕ) (a : ℝ), 2 ≤ s → s^3 ≤ q → 0 < a → a ≤ 1/4 →
    ∃ d : FrameData o q a, d.packet.Strong a q

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_WeightsBasic
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w v : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}

/-! ## Deg -/

@[simp] theorem Deg.zero : Deg w d (0 : MvPolynomial σ R) := OnSupp.zero

theorem Deg.add (hf : Deg w d f) (hg : Deg w d g) : Deg w d (f + g) :=
  OnSupp.add hf hg

theorem Deg.neg {f : MvPolynomial σ K} (hf : Deg w d f) : Deg w d (-f) :=
  OnSupp.neg hf

theorem Deg.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Deg w d (p i)) :
    Deg w d (∑ i ∈ s, p i) := OnSupp.sum h

theorem Deg.map (hf : Deg w d f) (φ : R →+* S) : Deg w d (map φ f) := OnSupp.map hf φ

theorem Deg.monomial {r : R} (h : Finsupp.weight w m ≤ d) :
    Deg w d (monomial m r) := OnSupp.monomial h

theorem Deg.C {r : R} (h : 0 ≤ d) : Deg w d (C r) :=
  Deg.monomial (by rw [map_zero]; exact h)

theorem Deg.one (h : 0 ≤ d) : Deg w d (1 : MvPolynomial σ R) := Deg.C h

theorem Deg.X {i : σ} (h : w i ≤ d) : Deg w d (X i : MvPolynomial σ R) :=
  Deg.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)

theorem Deg.coeff_eq_zero (hf : Deg w d f) (h : d < Finsupp.weight w m) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)

theorem Deg.mul (hf : Deg w d f) (hg : Deg w e g) : Deg w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn

theorem Deg.pow (hf : Deg w d f) (n : ℕ) : Deg w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Deg.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf

theorem Deg.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Deg w (d i) (p i)) : Deg w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Deg.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Deg.mono (hf : Deg w d f) (h : d ≤ e) : Deg w e f :=
  fun m hm => (hf m hm).trans h

/-! ## Low -/

@[simp] theorem Low.zero : Low w d (0 : MvPolynomial σ R) := OnSupp.zero

theorem Low.add (hf : Low w d f) (hg : Low w d g) : Low w d (f + g) :=
  OnSupp.add hf hg

theorem Low.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Low w d (p i)) :
    Low w d (∑ i ∈ s, p i) := OnSupp.sum h

theorem Low.monomial {r : R} (h : d ≤ Finsupp.weight w m) :
    Low w d (monomial m r) := OnSupp.monomial h

theorem Low.C {r : R} (h : d ≤ 0) : Low w d (C r) :=
  Low.monomial (by rw [map_zero]; exact h)

theorem Low.one (h : d ≤ 0) : Low w d (1 : MvPolynomial σ R) := Low.C h

theorem Low.X {i : σ} (h : d ≤ w i) : Low w d (X i : MvPolynomial σ R) :=
  Low.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)

theorem Low.mul (hf : Low w d f) (hg : Low w e g) : Low w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn

theorem Low.pow (hf : Low w d f) (n : ℕ) : Low w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Low.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf

theorem Low.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Low w (d i) (p i)) : Low w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Low.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-! ## High -/

@[simp] theorem High.zero : High w d (0 : MvPolynomial σ R) := OnSupp.zero

/-! ## Homog -/

@[simp] theorem Homog.zero : Homog w d (0 : MvPolynomial σ R) := OnSupp.zero

theorem Homog.add (hf : Homog w d f) (hg : Homog w d g) : Homog w d (f + g) :=
  OnSupp.add hf hg

theorem Homog.smul {M : Type*} [SMulZeroClass M R] (hf : Homog w d f) (c : M) :
    Homog w d (c • f) := OnSupp.smul hf c

theorem Homog.monomial {r : R} (h : Finsupp.weight w m = d) :
    Homog w d (monomial m r) := OnSupp.monomial h

theorem Homog.C {r : R} (h : 0 = d) : Homog w d (C r) :=
  Homog.monomial (by rw [map_zero]; exact h)

theorem Homog.X {i : σ} (h : w i = d) : Homog w d (X i : MvPolynomial σ R) :=
  Homog.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)

/-! ## Comparisons -/

theorem Homog.deg (hf : Homog w d f) : Deg w d f :=
  fun m hm => (hf m hm).le

theorem Homog.low (hf : Homog w d f) : Low w d f :=
  fun m hm => (hf m hm).ge

theorem Homog.of (hg : Deg w d f) (hl : Low w d f) : Homog w d f :=
  fun m hm => le_antisymm (hg m hm) (hl m hm)

theorem Low.high (hf : Low w d f) (h : e < d) : High w e f :=
  fun m hm => h.trans_le (hf m hm)

theorem High.eq_zero (hf : High w d f) (hd : Deg w d f) : f = 0 := by
  by_contra h
  obtain ⟨m, hm⟩ := support_nonempty.mpr h
  exact (hf m hm).not_ge (hd m hm)

theorem Low.any (hw : ∀ i, 0 ≤ w i) : Low w 0 f :=
  fun m _ => weight_nonneg hw m

/-! ## Ordinary total degrees -/

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_JetDecode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading probe identities from jets on a product of orbits

The input packets factor through coefficient rows by `liftAmbient`.
A used joint coefficient only spends the aperture in a good channel,
and at most the ambient Carnot cutoff in a bad channel. This is
the weight bound `joint_budget`. The test monomials from the
projection are cheap in Carnot degree since they lie in the aperture.
Hence the inflation correctness criterion applies to probe residuals
of small per-channel degree and high order at packet centers.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {s p q n : ℕ} {a : ℝ}

/-- Per-channel Carnot weight. -/
def channelWt (p : ℕ) (i : Fin n) (x : Fin n × Slot s) : ℝ :=
  if x.1 = i then carnot p x.2 else 0

variable [Fact p.Prime] [NeZero s] {o : Orbit p s}
variable {Row Col : Type*} [Fintype Row] {β radius : ℝ}

/-- A per-channel degree bound and a jet vanishing condition. -/
def Residual (q : ℕ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (f : MvPolynomial (Fin n × Slot s) (ZMod p)) : Prop :=
  (∀ i, Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1)) f) ∧
  High (fun x => smallWt p x.2) radius
    (inBlocks (fun j => o.point (g j)) f)

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Basic
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic identities of Witt vectors

This file covers the pure-slot formulas and basic ring consequences
in §2 of the paper, for the truncated wrapper `W`. We record:
* Disjoint addition and decomposition as sum of single slots.
* Teichmüller multiplication (arbitrary ring).
* Pure-slot multiplication in characteristic `p`.
* API for the filtration by vanishing initial slots.
* Unit criterion and description of multiplication by `p`.

We use Mathlib's full Witt vectors and in particular the projection
and Verschiebung formulas from
`Mathlib.RingTheory.WittVector.Identities`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt.W

variable {p s : ℕ} {R : Type*} [CommRing R]

/-- Vector with one possibly nonzero slot. The index need not
be in range, to allow a simpler multiplication formula. -/
@[expose] def single (i : ℕ) (r : R) : W p s R :=
  mk fun j => if j.val = i then r else 0

@[simp] theorem slot_single (i : ℕ) (r : R) (j : Fin s) :
    (single (p := p) i r).slot j = if j.val = i then r else 0 := rfl

variable [Fact p.Prime]

/-! ## Full Witt vector auxiliary formulas -/

section
open WittVector MvPolynomial

theorem teich_pow_isPoly (k : ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp

theorem frob_teich (r : R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := teich_pow_isPoly 1)
  have := hi.ext (teich_pow_isPoly p) (by
    intro A _ x n
    simp only [Function.comp_apply, ghostComponent_frobenius, ghostComponent_teichmuller,
      pow_one, pow_succ' p n, pow_mul]) R (teichmuller p r)
  simpa using this

theorem iterate_frob_teich (r : R) (n : ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, frob_teich, pow_succ, pow_mul]

theorem single_eq_full (i : ℕ) (r : R) :
    single (p := p) (s := s) i r =
    ofFull (verschiebung^[i] (teichmuller p r)) := by
  ext j
  rw [slot_single, slot_ofFull]
  generalize j.val = n
  by_cases h : n < i
  · rw [ite_eq_right (ne_of_lt h), iterate_verschiebung_coeff_eq_zero _ h]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h)
  rw [iterate_verschiebung_coeff]
  cases k with
  | zero => simp
  | succ k => rw [ite_eq_right (by omega), teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ k)]

end

/-! ## Disjoint addition -/

theorem ofFull_full (x : W p s R) :
    ofFull (s := s) (mathEquiv x).out = x := by
  ext; rw [slot_ofFull, TruncatedWittVector.coeff_out]; rfl

theorem slot_add_of_disjoint (x y : W p s R)
    (h : ∀ j, x.slot j = 0 ∨ y.slot j = 0) (i : Fin s) :
    (x + y).slot i = x.slot i + y.slot i := by
  rw [← ofFull_full x, ← ofFull_full y, ← map_add]
  simp only [slot_ofFull]
  apply WittVector.coeff_add_of_disjoint
  intro n
  unfold TruncatedWittVector.out
  dsimp only
  split
  · exact h _
  · exact Or.inl rfl

theorem slot_sum_single (t : Finset (Fin s)) (f : Fin s → R) (i : Fin s) :
    (∑ j ∈ t, single (p := p) j.val (f j)).slot i = if i ∈ t then f i else 0 := by
  induction t using Finset.induction_on generalizing i with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, slot_add_of_disjoint]
    · by_cases h : i = j
      · subst i; simp [ih, hj]
      · simp [ih, h, (mt Fin.ext h)]
    intro k
    rw [slot_single, ih]
    split
    next h =>
      obtain rfl := Fin.ext h
      exact Or.inr (ite_eq_right hj)
    · exact Or.inl rfl

theorem sum_single (x : W p s R) :
    (∑ j : Fin s, single j.val (x.slot j)) = x := by
  ext; simp [slot_sum_single]

/-! ## Pure-slot formulas -/

@[simp] theorem single_zero (i : ℕ) :
    single (p := p) (s := s) i (0 : R) = 0 := by ext; simp

theorem teich_mul_single (r : R) (i : ℕ) (t : R) :
    teich (p := p) (s := s) r * single i t = single i (r^(p^i) * t) := by
  change ofFull (WittVector.teichmuller p r) * _ = _
  rw [mul_comm, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul_left, iterate_frob_teich, ← map_mul,
    mul_comm t]

/-- Multiplication by a Teichmüller representative acts diagonally. -/
theorem slot_teich_mul (r : R) (x : W p s R) (j : Fin s) :
    (teich r * x).slot j = r^(p^j.val) * x.slot j := by
  conv_lhs => rw [← sum_single x, Finset.mul_sum]
  simp only [teich_mul_single]
  rw [slot_sum_single, ite_eq_left (Finset.mem_univ _)]

/-! ## Vanishing initial slots -/

variable {m n : ℕ} {x y : W p s R}

/-- Kernel of truncation to length `n` (zero ideal when `n ≥ s`). -/
@[expose] def ideal (n : ℕ) : Ideal (W p s R) :=
  RingHom.ker (trunc (min_le_right n s))

section
variable [CharP R p]

omit [CharP R p] in
@[simp] theorem base_teich [NeZero s] (r : R) : base (p := p) (s := s) (teich r) = r := by
  simp [base_apply]

/-- Multiplication by `p` shifts and raises slots to the `p`-th power. -/
theorem slot_p_mul (x : W p s R) (i : Fin s) :
    ((p : W p s R) * x).slot i =
      if 0 < i.val then (x.slot ⟨i.val - 1, by omega⟩)^p else 0 := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  rw [mul_comm, ← map_natCast ofFull, ← map_mul]
  simp only [slot_ofFull]
  cases i with
  | mk i hi =>
    cases i with
    | zero =>
      rw [WittVector.mul_charP_coeff_zero]
      simp
    | succ i =>
      rw [ite_eq_left (Nat.zero_lt_succ _)]
      exact WittVector.mul_charP_coeff_succ x i

theorem p_dvd_iff [NeZero s] [PerfectRing R p] (x : W p s R) :
    (p : W p s R) ∣ x ↔ base x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [base_apply, slot_p_mul]
  intro hx
  refine ⟨mk (fun i =>
    if h : i.val + 1 < s then (frobeniusEquiv R p).symm (x.slot ⟨_,h⟩) else 0), ?_⟩
  ext ⟨i,hi⟩
  rw [slot_p_mul]
  cases i with
  | zero => rw [ite_eq_right (lt_irrefl _)]; exact hx
  | succ i =>
    rw [ite_eq_left (Nat.zero_lt_succ _)]
    simp [hi]

end

end OAI.NumberTheory.ABC.Witt.W
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_OrbitNormal
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cosets and normal forms

Suppose the unitriangular entries are length-`s` Witt vectors over a ring `R`. Distinguish:

* `IsL` — exposed part; step-`n` entries have slots `< n`.
* `IsH` — hidden part; step-`n` entries have slots `≥ n`.

The lemma "Normal form" of §6 has two key aspects:

* `g = l*h` factors uniquely in that order; the first factor `N g`
  is exposed; the second factor is hidden.
* Over `R` of characteristic `p`, multiplying on the right by any hidden
  matrix preserves `N` (`N_mul_right`).

This file proves both, plus functoriality. We also give coordinates
(`Slot`, `cell`) on the exposed locus. Weight estimates follow in another file.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder.NormalForm

open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} [Fact p.Prime]
  {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]

variable {l h : G s (W p s R)}

section

/-- Exposed: upper entries supported in slots below their step. -/
def IsL (l : G s (W p s R)) : Prop :=
  ∀ (r : Root s) (j : Fin s), r.step ≤ j.val → (entry l r).slot j = 0

/-- Hidden: upper entries supported in slots starting at their step. -/
def IsH (h : G s (W p s R)) : Prop :=
  ∀ r : Root s, W.Starts r.step (entry h r)

/-! ## Slot splitting -/

/-- Keep slots below `n`. -/
def lo (n : ℕ) (x : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then x.slot j else 0

/-- Keep slots starting at `n`. -/
def hi (n : ℕ) (x : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then 0 else x.slot j

omit [Fact p.Prime] in
@[simp] theorem slot_lo (n : ℕ) (x : W p s R) (j : Fin s) :
    (lo n x).slot j = if j.val < n then x.slot j else 0 := rfl

omit [Fact p.Prime] in
@[simp] theorem slot_hi (n : ℕ) (x : W p s R) (j : Fin s) :
    (hi n x).slot j = if j.val < n then 0 else x.slot j := rfl

end

/-! ## Factorization -/

/-- The vector to be split at root `r`, computed recursively in the step.
The sum corrects for multiplication contributions along paths `i<k<j`. -/
def splice (g : G s (W p s R)) (r : Root s) : W p s R :=
  entry g r - ∑ k, lo (r.left k).step (splice g (r.left k)) *
    hi (r.right k).step (splice g (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k

/-- Normal form: the first factor. -/
def N (g : G s (W p s R)) : G s (W p s R) :=
  G.ofEntry fun r => lo r.step (splice g r)

/-- Second factor. -/
def tail (g : G s (W p s R)) : G s (W p s R) :=
  G.ofEntry fun r => hi r.step (splice g r)

/-! ## Coordinates -/

/-- Read all exposed slots (directly on a matrix, without normalizing). -/
@[expose] def coords (g : G s (W p s R)) (v : Slot s) : R :=
  (entry g v.root).slot v.idx

/-- Form an exposed matrix. -/
def cell (p : ℕ) [Fact p.Prime] (x : Slot s → R) : G s (W p s R) :=
  G.ofEntry fun r =>
    W.mk fun j => if h : j.val < r.step then x ⟨r, j, h⟩ else 0

end OAI.NumberTheory.ABC.Decoder.NormalForm
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_WeightsSubst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Real-weighted bounds under substitution

If each indeterminate of weight `w i` is sent to a polynomial of weighted
degree at most `w i`, then substitution preserves degree bounds. Likewise for
homogeneity and lower bounds. The increment formulations for Witt variables
will use this for substitutions of the individual slots.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
variable {v : τ → ℝ}
variable {c : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S} {j : σ → τ}

section
variable {F : Type*} [FunLike F (MvPolynomial σ R) (MvPolynomial τ S)]
  [RingHomClass F (MvPolynomial σ R) (MvPolynomial τ S)] {φ : F}

-- First a flexible version allowing the images of coefficients to have
-- nonzero weight, with bounds depending on the corresponding monomial.

theorem Deg.finsuppPow (m : σ →₀ ℕ)
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i ^ n)) := by
  rw [Finsupp.prod, map_prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, map_pow]
  exact Deg.prod fun i _ => (hx i).pow _

theorem Deg.subst_of_coeff
    (hc : ∀ m ∈ f.support, Deg v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  rw [as_sum f, map_sum]
  refine Deg.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Deg.finsuppPow m hx)

theorem Deg.subst (hf : Deg w d f)
    (hc : ∀ r, Deg v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  refine Deg.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonneg.mpr (hf m hm))

theorem Low.finsuppPow (m : σ →₀ ℕ)
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i ^ n)) := by
  rw [Finsupp.prod, map_prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, map_pow]
  exact Low.prod fun i _ => (hx i).pow _

theorem Low.subst_of_coeff
    (hc : ∀ m ∈ f.support, Low v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  rw [as_sum f, map_sum]
  refine Low.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Low.finsuppPow m hx)

theorem Homog.subst_of_coeff
    (hc : ∀ m ∈ f.support, Homog v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) :=
  Homog.of (Deg.subst_of_coeff (fun m hm => (hc m hm).deg) (fun i => (hx i).deg))
    (Low.subst_of_coeff (fun m hm => (hc m hm).low) (fun i => (hx i).low))

theorem Homog.subst (hf : Homog w d f)
    (hc : ∀ r, Homog v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) := by
  refine Homog.subst_of_coeff (fun m hm => ?_) hx
  rw [hf m hm, sub_self]
  exact hc _

end

-- Convenient forms.

theorem Deg.aeval [Algebra R S] (hf : Deg w d f) (hx : ∀ i, Deg v (w i) (x i)) :
    Deg v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Deg.C le_rfl
  · simpa only [aeval_X]

theorem Deg.rename (hf : Deg w d f) (hj : ∀ i, v (j i) ≤ w i) :
    Deg v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Deg.C le_rfl
  · intro i; rw [rename_X]; exact Deg.X (hj i)

theorem Homog.aeval [Algebra R S] (hf : Homog w d f) (hx : ∀ i, Homog v (w i) (x i)) :
    Homog v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Homog.C rfl
  · simpa only [aeval_X]

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Ops
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witt degree and the ring operations

`WDeg w d x` gives an upper degree bound `d` on a Witt vector `x` of
polynomials with respect to a weight `w`: slot `j` has degree at
most `d p^j`. This bound is preserved under addition; bounds add
under multiplication. Likewise we treat lower bounds `WLow` and
homogeneity `WHomog`, allowing signed weights and bounds.

In particular the ring law homogeneities used in §2 follow here.
Instead of the ghost recursion, we use a Rees algebra argument. Form
Laurent polynomials (even with real exponents) in `t` with coefficients
in our polynomial ring `A`. Take the Rees subring of sums where
the coefficient of `t^e` has degree at most `e`. Now `WDeg w d x` iff
`[t^d] * x` belongs to the Witt ring of this subring: indeed the slots of this
product are `t^(d p^j) x_j` by Teichmüller multiplication. The degree
bounds for addition and multiplication are immediate on this side.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}

/-! ## Rees argument -/

section
open AddMonoidAlgebra

theorem single_rees (f : MvPolynomial τ R) :
    (∀ a, Deg w a ((single d f).coeff a)) ↔ Deg w d f := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact Deg.zero

def rees (w : τ → ℝ) :
    Subring (AddMonoidAlgebra (MvPolynomial τ R) ℝ) where
  carrier := {F | ∀ a, Deg w a (F.coeff a)}
  zero_mem' := fun _ => Deg.zero
  one_mem' := (single_rees (d := 0) 1).mpr (Deg.one le_rfl)
  add_mem' hx hy a := (hx a).add (hy a)
  neg_mem' hx a := (hx a).neg
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine Deg.sum fun b _ => ?_
    simpa using (hx b).mul (hy (-b+a))

variable [Fact p.Prime]

theorem mem_witt_subring {A : Type*} [CommRing A] (S : Subring A) (z : W p s A) :
    z ∈ (W.map S.subtype).range ↔ ∀ j, z.slot j ∈ S := by
  constructor
  · rintro ⟨x,rfl⟩ j; exact (x.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨z.slot j, h j⟩, rfl⟩

theorem wdeg_iff_rees : WDeg w d x ↔
    W.teich (single d (1 : MvPolynomial τ R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map (p := p) (s := s) (rees (R := R) w).subtype).range := by
  rw [mem_witt_subring]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (single_rees _).symm

/-- Addition respects the upper degree bound. -/
theorem WDeg.add (hx : WDeg w d x) (hy : WDeg w d y) :
    WDeg w d (x + y) := by
  simp only [wdeg_iff_rees] at *
  rw [map_add, mul_add]
  exact add_mem hx hy

end

/-! ## Degree, lower bound and homogeneity -/

theorem wlow_iff_wdeg_neg : WLow w d x ↔ WDeg (-w) (-d) x := by
  simp only [WLow, Low, WDeg, Deg, OnSupp, weight_neg, neg_mul, neg_le_neg_iff]

theorem WHomog.deg (hx : WHomog w d x) : WDeg w d x := fun j => (hx j).deg

theorem WHomog.low (hx : WHomog w d x) : WLow w d x := fun j => (hx j).low

theorem WHomog.of (hx : WDeg w d x) (hl : WLow w d x) : WHomog w d x :=
  fun j => .of (hx j) (hl j)

theorem WDeg.mono (hx : WDeg w d x) (h : d ≤ e) : WDeg w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))

variable [Fact p.Prime]

theorem WLow.add (hx : WLow w d x) (hy : WLow w d y) : WLow w d (x + y) := by
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.add hy

theorem WHomog.add (hx : WHomog w d x) (hy : WHomog w d y) : WHomog w d (x + y) :=
  .of (hx.deg.add hy.deg) (hx.low.add hy.low)

/-! ## More operation bounds -/

variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}

@[simp] theorem WDeg.zero : WDeg w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Deg.zero

theorem WDeg.map_C {x : W p s R} : WDeg w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Deg.C le_rfl

@[simp] theorem WLow.zero : WLow w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Low.zero

@[simp] theorem WHomog.zero : WHomog w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Homog.zero

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_OrbitWeights
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weight estimates for the normal form

Entries lie in the Witt ring of a polynomial ring in auxiliary variables
of assigned weights. We need estimates of two kinds (cf. "Normal form" of §6):

* upper bounds (Carnot degree), depending on the step;
* lower bounds (small weight), independent of step; preserved even by
  conjugation with arbitrary matrices, assuming nonnegative weights.

Both estimates for the normal form follow from a single recursion in
the step, allowing signed weights.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder.NormalForm

open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R : Type*} [CommRing R]
variable {p s : ℕ} [Fact p.Prime]

/-- In step `n`, slot `j`: degree ≤ `n p^j`. -/
def HasDegree (w : σ → ℝ) (g : G s (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root s, WDeg w r.step (entry g r)

/-- In each step, slot `j`: every monomial has weight ≥ `p^j`.
The matrix acts as an infinitesimal increment. -/
def IsSmall (w : σ → ℝ) (g : G s (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root s, WLow w 1 (entry g r)

/-! ## Carnot degree -/

/-! ## Small weight -/

end OAI.NumberTheory.ABC.Decoder.NormalForm
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_PacketCartier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lowering degree by Frobenius

For a positive integer `P`, `Cartier.top P` takes the segment of a polynomial
on exponents `h*P + (P-1)`. When `P` is a power of the field characteristic,
this operation commutes with translation (up to Frobenius on the translation
parameter). Over the prime field the twist disappears.

`Cartier.lower` uses `top` to lower the degree while preserving the value at
a chosen point and with control on Taylor coefficients, as needed to interpolate
on a simple-root line.
-/

section

namespace OAI.NumberTheory.ABC.Decoder.Cartier

noncomputable section

open Polynomial

section

variable {R : Type*} [CommSemiring R] {P : ℕ}

/-- Extract the segment on exponents ending in the digit `P-1`. -/
def top (P : ℕ) (f : R[X]) : R[X] := (contract P (X * f)).divX

end

section

variable {R : Type*} [CommRing R] {P : ℕ}

/-- Degree reduction around the anchor `t`. -/
def lower (P : ℕ) (t : R) (f : R[X]) : R[X] := top P ((X - C t)^(P - 1) * f)

end

end

end OAI.NumberTheory.ABC.Decoder.Cartier
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_Matrix_BlockUnitriangular
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upper block-unitriangular matrices

Shared API parallel to `Matrix.BlockTriangular`. Here a block function
`b : m → α` takes values in a preorder (e.g. a grading or a total order).
The **strict** region consists of `(i,j)` with `b i < b j`.

* `Matrix.BlockStrictTriangular`: supported in the strict region.
* `Matrix.BlockUnitriangular`: agrees with 1 off the strict region.
* `Matrix.blockDepth`: replace the block function with one landing
  in the naturals, bounded by the matrix size.
-/

section

namespace Matrix

variable {m n α β R S : Type*}

/-- Strictly upper triangular with respect to blocks. -/
def BlockStrictTriangular [Zero R] [Preorder α] (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = 0

/-- Upper unitriangular with respect to blocks. -/
def BlockUnitriangular [DecidableEq m] [Zero R] [One R] [Preorder α]
    (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = (1 : Matrix m m R) i j

section Depth
variable [Preorder α]

open scoped Classical in
/-- Number of indices in blocks strictly below the given one. -/
noncomputable def blockDepth [Fintype m] (b : m → α) (i : m) : ℕ :=
  Finset.card {j | b j < b i}

theorem blockDepth_lt_card [Fintype m] (b : m → α) (i : m) : blockDepth b i < Fintype.card m := by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ i))).2

theorem blockDepth_lt [Fintype m] {b : m → α} {i j : m} (h : b i < b j) :
    blockDepth b i < blockDepth b j := by
  classical
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hc => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2

end Depth

section Strict
variable {b : m → α} {M N : Matrix m m R} {i j : m}

namespace BlockStrictTriangular

section
variable [Preorder α] [Zero R]

theorem lt (h : M.BlockStrictTriangular b) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h hb)

end

protected theorem neg [Preorder α] [NegZeroClass R] (h : M.BlockStrictTriangular b) :
    (-M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [neg_apply, h hij, neg_zero]

protected theorem sum {ι : Type*} [Preorder α] [AddCommMonoid R] {s : Finset ι}
    {f : ι → Matrix m m R} (h : ∀ i ∈ s, (f i).BlockStrictTriangular b) :
    (∑ i ∈ s, f i).BlockStrictTriangular b := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hij

section
variable [Fintype m] [NonUnitalNonAssocSemiring R]

theorem mul_of_le [Preorder α] (h : M.BlockStrictTriangular b)
    (k : ∀ ⦃i j⦄, N i j ≠ 0 → b i ≤ b j) :
    (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  exact hij ((h.lt (left_ne_zero_of_mul hne)).trans_le (k (right_ne_zero_of_mul hne)))

protected theorem mul [Preorder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => (k.lt hn).le

end

variable [DecidableEq m] [Preorder α] [Fintype m] [Semiring R]

protected theorem pow (h : M.BlockStrictTriangular b) (k : ℕ) :
    (M ^ (k+1)).BlockStrictTriangular b := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact ih.mul h

/-- Degree drop for an ordered product. -/
theorem depth_add_length_le {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hne : l.prod i j ≠ 0) :
    blockDepth b i + l.length ≤ blockDepth b j := by
  induction l generalizing i with
  | nil =>
    simp [one_apply] at hne
    obtain ⟨rfl, _⟩ := hne
    simp
  | cons M l ih =>
    rw [List.prod_cons, mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hi := blockDepth_lt ((h M List.mem_cons_self).lt (left_ne_zero_of_mul hk))
    have hj := ih (fun N hn => h _ (List.mem_cons_of_mem _ hn)) (right_ne_zero_of_mul hk)
    rw [List.length_cons]
    omega

theorem prod_eq_zero {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hlen : Fintype.card m ≤ l.length) : l.prod = 0 := by
  ext i j
  rw [zero_apply]
  by_contra hne
  exact (blockDepth_lt_card b j).not_ge
    (hlen.trans (le_add_self.trans (depth_add_length_le h hne)))

theorem pow_card_eq_zero (h : M.BlockStrictTriangular b) :
    M ^ Fintype.card m = 0 := by
  rw [← List.prod_replicate]
  exact prod_eq_zero (b := b) (by simpa using fun _ => h) (by simp)

end BlockStrictTriangular
end Strict

section Unit
variable [DecidableEq m] [Preorder α] {b : m → α} {M N : Matrix m m R} {i j : m}

theorem blockUnitriangular_one [Zero R] [One R] :
    BlockUnitriangular (1 : Matrix m m R) b := fun _ _ _ => rfl

theorem blockUnitriangular_iff [AddGroup R] [One R] :
    M.BlockUnitriangular b ↔ (M - 1).BlockStrictTriangular b := by
  simp only [BlockUnitriangular, BlockStrictTriangular, sub_apply, sub_eq_zero]

namespace BlockUnitriangular

theorem sub_one [AddGroup R] [One R] (h : M.BlockUnitriangular b) :
    (M - 1).BlockStrictTriangular b := blockUnitriangular_iff.mp h

section
variable [Zero R] [One R]

protected theorem diag (h : M.BlockUnitriangular b) (i : m) : M i i = 1 := by
  rw [h (lt_irrefl _), one_apply_eq]

theorem eq_zero (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : ¬ b i < b j) : M i j = 0 := by
  rw [h hij, one_apply_ne hne]

theorem lt (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h.eq_zero hne hb)

theorem le (h : M.BlockUnitriangular b) (hij : M i j ≠ 0) : b i ≤ b j := by
  rcases eq_or_ne i j with rfl|hne
  · exact le_rfl
  exact (h.lt hne hij).le

protected theorem map [Zero S] [One S] {F : Type*} [FunLike F R S]
    [ZeroHomClass F R S] [OneHomClass F R S]
    (h : M.BlockUnitriangular b) (f : F) : (M.map f).BlockUnitriangular b := by
  intro i j hij
  rw [map_apply, h hij, one_apply, one_apply]
  split <;> simp

end

theorem add [AddZeroClass R] [One R] (h : M.BlockUnitriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockUnitriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]

variable [Fintype m]

protected theorem mul [NonAssocSemiring R] (h : M.BlockUnitriangular b)
    (k : N.BlockUnitriangular b) : (M * N).BlockUnitriangular b := by
  intro i j hij
  rw [mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [h.diag, k hij, one_mul]
  intro l _ hne
  by_contra hn
  exact hij ((h.lt hne.symm (left_ne_zero_of_mul hn)).trans_le (k.le (right_ne_zero_of_mul hn)))

section
variable [Ring R]

theorem left_inverse_eq (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N = ∑ i ∈ Finset.range (Fintype.card m + 1), (1 - M) ^ i := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  have he := mul_neg_geom_sum (1 - M) (Fintype.card m + 1)
  rw [sub_sub_cancel, pow_succ, hw.pow_card_eq_zero, zero_mul, sub_zero] at he
  exact left_inv_eq_right_inv k he

theorem left_inverse (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N.BlockUnitriangular b := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  rw [h.left_inverse_eq k, Finset.sum_range_succ', pow_zero, add_comm]
  exact blockUnitriangular_one.add (.sum fun i _ => hw.pow i)

end

end BlockUnitriangular
end Unit

end Matrix
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_PacketConstruct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing frames

At a mask `g`, a coefficient functional takes a test polynomial, translates
it by `g`, and reads off a particular coefficient. The packet spans these
functionals over the aperture. The coefficient functionals on the (larger)
ambient index set form a basis by unitriangularity in the Carnot weight.
On restricting both functionals and tests to the aperture, unitriangularity
still holds; hence a frame exists, with each column belonging to the packet.
See Section 6.2.
-/

section

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Orbit

open Matrix (BlockUnitriangular)

open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s] (o : Orbit p s)
  (q : ℕ) (a : ℝ) (g : G s ℤ)

/-- A coefficient functional after translating by a mask. -/
def gen (m : Slot s →₀ ℕ) (v : Ambient p s q) : ZMod p :=
  (aeval (o.point g) (monomial v.val (1 : ZMod p))).coeff m

/-- Packet of coefficient functionals, at a given aperture. -/
def packetSpan : Submodule (ZMod p) (Ambient p s q → ZMod p) :=
  Submodule.span _ (Set.range fun b : Aperture p s q a => o.gen q g b.val)

open Matrix

end OAI.NumberTheory.ABC.Decoder.Orbit
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_Statement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Equivariant polarization (§5)

This is the interface used by the decoders in §6. We package the required
consequence of the polynomial identity in Lemma "Equivariant polarization":
a linear map carrying jet congruences along the encoding matrix, with a degree
bound in each channel separately.
-/

section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt Filter

/-- A linear polarization along the integer matrix `A`, through weight `D`,
with degree bound `d` per channel. -/
structure Polarization {I J : Type} [Fintype J] [DecidableEq I]
    (A : I → J → ℤ) (p s : ℕ) [Fact p.Prime] (D d : ℝ) where
  T : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p)
  one : T 1 = 1
  deg (f) (i : I) : Deg (fun x => if x.1 = i then wt p x else 0) d (T f)
  jet {f g z r} : Deg (wt p) D f → Deg (wt p) D g → Jet z r f g →
    Jet (fun i => ∑ j, (A i j : W p s (ZMod p)) * z j) r (T f) (T g)

/-- Required conclusion of the equivariant polarization lemma (§5). -/
def PolarStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq I]
    {A : I → J → ℤ} {s q : ℕ},
    Moments A → 0 < s → 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Nonempty (Polarization A p s
        ((Fintype.card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000)
        ((s : ℝ) * q * (p : ℝ) ^ (s - 1)))

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Spec
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder interface

See §6 and the elementary-line interpolation lemma in §7.

For fixed aperture and Witt length, for large `q`, we obtain a strong
system of packets (packet size bounds and interpolation on elementary
lines). It allows robust decoding whenever given a family of probe matrices,
certificates, polarization, and suitable degree and jet-order parameters.
-/

section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt Polar Filter

/-- A packet decodes probe matrices admitting polarization of a Witt jet
certificate. The inequality on `radius` ensures enough jet order even
with a small fraction of arbitrary inputs. -/
def Packet.Robust {s p : ℕ} [NeZero s] [Fact p.Prime]
    (P : Packet (G s ℤ) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → ℤ} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central s (∑ x, A j x * z i x)))

/-- Strong packet systems with robust decoding exist for `q ≥ s³`. -/
def Spec : Prop :=
  ∀ (s : ℕ) [NeZero s], 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ q : ℕ, s^3 ≤ q → ∃ P : PacketSys (G s ℤ),
        P.Strong a q ∧ ∀ (p : ℕ) [Fact p.Prime], (P p).Robust a q

end OAI.NumberTheory.ABC.Decoder
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Params
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective

open Real

/-- Parameters for the one-target criterion.
All integer-valued except `H` (target log-height) and `X` (an auxiliary scale). -/
structure Params where
  /-- Witt length; also the master scale. -/
  s : ℕ
  /-- Digit parameter. -/
  k : ℕ
  /-- Log-height. -/
  H : ℝ
  /-- `H^(1/1000)` -/
  X : ℝ
  /-- Multiplicity parameter in transport. -/
  q : ℕ
  /-- Probe degree parameter. -/
  T : ℕ
  s_lo : 10 ^ 10 ≤ (s : ℝ)
  k_pow : ∃ l : ℕ, k = 2 ^ l
  k_lo : exp ((s : ℝ) ^ 300) ≤ k
  X_lo : exp ((k : ℝ) ^ 10000) ≤ X
  H_eq : H = X ^ 1000
  q_lo : H ^ 3 ≤ q
  q_hi : (q : ℝ) ≤ H ^ 4
  T_eq : (T : ℝ) = (1 / (s : ℝ)^3) * (k : ℝ)^6 * (q : ℝ)

namespace Params

variable (P : Params)

/-! ## Positivity -/

lemma s_pos : 0 < (P.s : ℝ) := lt_of_lt_of_le (by norm_num) P.s_lo
lemma k_pos : 0 < (P.k : ℝ) := (exp_pos _).trans_le P.k_lo

instance instNeZeroNatS : NeZero P.s := ⟨(Nat.cast_pos.mp P.s_pos).ne'⟩
instance instNeZeroNatK : NeZero P.k := ⟨(Nat.cast_pos.mp P.k_pos).ne'⟩

/-! ## Master scale for assembly -/

/-- Input dimension bound. The number of channels is its square. -/
def Q : ℕ := P.k ^ 3

/-- The obstruction scale used at these parameters. -/
def σ : ABC.Scale :=
  ⟨P.s, P.s_lo, P.k ^ 6, pow_pos (NeZero.pos P.k) 6⟩

/-! ## Auxiliary primes -/

/-- All primes in the closed interval. -/
irreducible_def primes : Finset ℕ :=
  (Finset.Icc ⌈P.H ^ 50⌉₊ ⌊P.H ^ 100⌋₊).filter Nat.Prime

/-! ## Labels -/

/-- One target (`none`) and its cheap replacements. -/
abbrev Label := Option ↥P.primes

/-- Height allowance for each label. -/
def height : P.Label → ℝ
  | none => P.T * P.H
  | some _ => P.T * P.X ^ 995

end Params
end OAI.NumberTheory.ABC.Effective
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Bounds
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A few convenient parameter bounds
-/

section

namespace OAI.NumberTheory.ABC.Effective.Params

open Real
variable (P : Params)

lemma s_pow : (P.s : ℝ) ^ 300 ≤ P.k :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans P.k_lo)

lemma one_le_s : 1 ≤ (P.s : ℝ) := le_trans (by norm_num) P.s_lo

end OAI.NumberTheory.ABC.Effective.Params
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Controlled
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Control conditions for probes

Shared by the statement of our version of the one-target
criterion and the statement of the underlying price obstruction.
-/

section

namespace OAI.NumberTheory.ABC.Effective

open ABC NumberField
open Real (log)

/-- Conditions on a system of probes indexed by one target and its cheap
replacements. In particular: a price saving at the target, and congruences
for each replacement at its indexing prime. -/
structure Controlled (P : Params) {K : Type} [Field K] [NumberField K]
    (d : LooseProbeData K P.σ P.Label) : Prop where
  height : d.h = P.height
  row : log (Fintype.card d.Row) ≤ P.X ^ 5
  col : log (Fintype.card d.Col) ≤ P.X ^ 5
  saving : d.Saves none
  congr (ℓ : P.primes) (l : d.Alt) (r : d.Row) (c : d.Col) :
    (ℓ.val : 𝓞 K) ∣ d.probe none l r c - d.probe (some ℓ) l r c

end OAI.NumberTheory.ABC.Effective
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Criterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-target criterion (paper §2)

An exceptional triple gives a saving at one label. Each auxiliary prime
indexes a cheaper congruent replacement. The criterion rules out these
data when polynomial certificates exist at every label for arbitrarily
large characteristics. This form works over ℚ and allows general number
fields without a separate unramifiedness or rank hypothesis.
-/

section

namespace OAI.NumberTheory.ABC.Effective

open ABC NumberField Filter
open Real (exp)

/-- Candidate data for the one-target obstruction.
See also `Controlled` and `ABC.LooseProbeData`. -/
structure Example (P : Params) (K : Type) [Field K] [NumberField K]
    extends LooseProbeData K P.σ P.Label where
  controlled : Controlled P toLooseProbeData
  /-- Integer-vector coordinates. -/
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  axis_bound : Fintype.card Axis ≤ P.Q
  z : P.Label → Axis → ℤ
  z_none (x) : |(z none x : ℝ)| ≤ exp (2 * P.H / P.k)
  z_some (ℓ x) : |(z (some ℓ) x : ℝ)| ≤ exp (P.X ^ 5)
  z_congr (ℓ : P.primes) (x : Axis) : (ℓ.val : ℤ) ^ P.s ∣ z none x - z (some ℓ) x
  cert : ∃ᶠ p : ℕ in atTop,
    ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
    ∀ target, HasCert (fun i x => (z i x : Witt.W p P.s (ZMod p)))
      (fun i l => (probe i l).map red) first target
      (P.σ.Cstar * P.T * (p : ℝ) ^ (P.s - 1))
      (P.σ.rho * P.T * (p : ℝ) ^ (P.s - 1))

attribute [instance] Example.axisFin Example.axisDec Example.axisNe

/-- **One-target criterion:** simultaneous data are impossible. -/
def Criterion : Prop :=
  ∀ (P : Params) (K : Type) [Field K] [NumberField K] (_ : Example P K), False

end OAI.NumberTheory.ABC.Effective
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_ExpansionSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A budget problem on the path of boxes

We will use a geometric grid of log box scales. At step `i` we must choose
an interpolation parameter `σ`. The choice must ensure the node offsets
fit and the leakage and height bounds sum over the grid.

This file records the inequalities we need, isolating this purely real
scheduling problem from the construction of integral transports. Constants
match our interfaces for integer Hermite interpolation and for a path in
unitriangular matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Expansion

open Real (exp log)

/-- Grid location. -/
def level (s L : ℝ) (i : ℕ) : ℝ := (1 + 1 / (8*s)) ^ i * L

/-- Maximum leakage for matching boxes at one stage of an elementary move. -/
def strip (s X : ℝ) : ℝ := exp (-X / (16*s))

/-- Budgeted leakage of one elementary move, with matching
steps on both sides of the Hermite change of nodes. -/
def fee (s a X σ : ℝ) : ℝ :=
  strip s X + 10 * s^3 * σ / a + strip s X

/-- Budgeted row log-height of one elementary move (`m` nodes,
`ν` samples per node). -/
def charge (X m ν : ℝ) : ℝ :=
  10 * m * ν * log (2 + m + exp (2 * X))

/-- Feasibility of funding a step from scale `X` to the next,
with budgets `q*h` and `ℓ` for log-height and leakage respectively.
Here `N` stands for the number of elementary moves. -/
structure Funded (s a X σ h ℓ : ℝ) : Prop where
  scale : s^4 ≤ X
  pos : 0 < σ
  small : σ ≤ a / (2 * s^3)
  tiny : σ ≤ 1
  offsets : 12 * s^2 / σ^2 ≤ exp (X/4)
  height {N q m ν : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) (hq : 0 ≤ q)
      (hm : 0 ≤ m) (hν : 0 ≤ ν) (hnodes : m ≤ 12 * s^2 / σ^2)
      (hsamples : ν ≤ σ * q) : N * charge X m ν ≤ q * h
  leakage {N : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ ℓ

/-- Stepwise and total budgets for the chosen interpolation parameters. -/
def PathBudgets (s a L : ℝ) (j : ℕ) (σ h ℓ : ℕ → ℝ) : Prop :=
  (∀ i < j, Funded s a (level s L i) (σ i) (h i) (ℓ i)) ∧
  (∑ i ∈ Finset.range j, h i) ≤ level s L j * exp L ∧
  (∑ i ∈ Finset.range j, ℓ i) ≤ exp (-L / (64*s))

/-- Budgets with a lower bound on each interpolation parameter. -/
def ScheduledWithLowerBound (s a L : ℝ) (j : ℕ) : Prop :=
  ∃ σ h ℓ : ℕ → ℝ,
    (∀ i < j, strip s L * Real.sqrt (level s L i / level s L j) ≤ σ i) ∧
    PathBudgets s a L j σ h ℓ

end OAI.NumberTheory.ABC.Transport.Expansion
end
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

abbrev neg (a : ℝ) := -a
abbrev add (a b : ℝ) := a + b
abbrev scale (n : Nat) (a : ℝ) := n * a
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

structure Env where
  b : Nat
  cap : Nat
  slots : Slots b cap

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

def den (binary : Bool) : ℝ := bif binary then Real.log 2 else 1

@[expose] def L (binary : Bool) (x : ℝ) : ℝ :=
  bif binary then Real.logb 2 x else Real.log x

variable {b : Bool} {x y : ℝ}

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

def K (b : Bool) (n d : Nat) := L b ((n : ℝ) / d)

end Scale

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
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_BoxScales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC.Transport

/-- Scales on the geometric grid. We work with *log* sizes as in
`ABC.Transport.Box`. -/
structure Plan (p : Params) where
  start : ℝ
  hub : ℝ
  far : ℝ
  pad : ℝ
  grid_hub : ∃ j, hub = Expansion.level p.s start j
  grid_far : ∃ j, far = Expansion.level p.s hub j
  grid_pad : ∃ j, pad = Expansion.level p.s hub j
  bounds :
    start = 512 * (p.s : ℝ) ^ 196 ∧
    (p.s : ℝ) ^ 214 ≤ hub ∧ hub ≤ 2 * (p.s : ℝ) ^ 214 ∧
    10 * p.H / p.k ≤ far ∧ far ≤ 2 * (10 * p.H / p.k) ∧
    p.X ^ 100 ≤ pad ∧ pad ≤ 2 * p.X ^ 100

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_Defs
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport interfaces

Definitions for Section 7 of "Witt jets, the abc conjecture, and uniform heights
on marked curves". A `Trip` asserts existence of an integer transport matrix from
one list of masks to another, valid simultaneously at all sufficiently large primes,
with bounds on log row sums and on leakage (= relative rank of the discrepancy). We
ask for the latter bound also after any simultaneous left translation: this stronger
invariant will let us bypass equivariance considerations in reversing box expansions.

A `Ride` is a bidirectional `Trip`, between two specific lists. A `Shuttle` is flexible
as to the indexing of the lists: one can realize given empirical laws on any common
index set of cardinality divisible by a given number.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

open Decoder OAI.NumberTheory.Transcendence.MatrixApprox Filter

variable {G ι κ : Type} [Mul G] [Fintype ι] [Fintype κ]

/-- Transport estimates at a single prime (relative-rank bound). -/
def Leaks {p : ℕ} [Fact p.Prime] (P : Packet G p) (x y : ι → G)
    (R : Matrix ι ι ℤ) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) (red p R))

/-- Transport estimates between fixed lists. -/
structure Good (P : PacketSys G) (x y : ι → G)
    (R : Matrix ι ι ℤ) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : R.det ≠ 0
  row : RowCost R h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G), Leaks (P p) (g * x ·) (g * y ·) R ℓ

/-- Existence of a transport between two fixed lists. -/
def Trip (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop :=
  ∃ R, Good P x y R h ℓ

/-- Existence of transports in both directions between two fixed lists. -/
structure Ride (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop where
  forward : Trip P x y h ℓ
  backward : Trip P y x h ℓ

end OAI.NumberTheory.ABC.Transport
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_Matrix
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Discrepancy and cost identities

Elementary identities used in composing transports (Section 7.1).
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Matrix
open scoped Kronecker

variable {ι κ τ V B K : Type}

section Discrepancy

variable [CommRing K]

theorem discrepancy_apply (x y : ι → Matrix V B K) (R : Matrix ι ι K)
    (i : ι × V) (j : ι × B) :
    discrepancy x y R i j =
      R i.1 j.1 * (x j.1 i.2 j.2 - y i.1 i.2 j.2) := rfl

/-- Main composition rule (manuscript, §7.1). -/
theorem discrepancy_mul [Fintype ι] [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B]
    (x y z : ι → Matrix V B K) (R S : Matrix ι ι K) :
    discrepancy x z (S * R) =
      (S ⊗ₖ (1 : Matrix V V K)) * discrepancy x y R +
      discrepancy y z S * (R ⊗ₖ (1 : Matrix B B K)) := by
  ext ⟨i, v⟩ ⟨j, b⟩
  simp only [discrepancy_apply, mul_apply, Matrix.add_apply, Fintype.sum_prod_type,
    Finset.sum_mul, kroneckerMap_apply, one_apply, mul_ite, ite_mul, zero_mul,
    mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem discrepancy_blockDiagonal [DecidableEq κ]
    (x y : ι × κ → Matrix V B K) (R : κ → Matrix ι ι K) :
    discrepancy x y (blockDiagonal R) =
      (blockDiagonal fun k =>
        discrepancy (fun i => x (i, k)) (fun i => y (i, k)) (R k)).submatrix
          (fun u => ((u.1.1, u.2), u.1.2)) (fun u => ((u.1.1, u.2), u.1.2)) := by
  ext ⟨⟨i, k⟩, v⟩ ⟨⟨j, l⟩, b⟩
  simp only [submatrix_apply, blockDiagonal_apply, discrepancy_apply]
  by_cases h : k = l
  · subst l
    simp only [ite_true, if_true]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

end Discrepancy

section Reduction

variable (p : ℕ)

theorem red_one [DecidableEq ι] : red p (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)

theorem red_mul [Fintype κ] (R : Matrix ι κ ℤ) (S : Matrix κ τ ℤ) :
    red p (R * S) = red p R * red p S :=
  Matrix.map_mul

theorem red_blockDiagonal [DecidableEq κ] (R : κ → Matrix ι τ ℤ) :
    red p (blockDiagonal R) = blockDiagonal (fun k => red p (R k)) :=
  blockDiagonal_map _ _ (_root_.map_zero _)

end Reduction

namespace RowCost

variable [Fintype κ] {R : Matrix ι κ ℤ} {h k : ℝ}

theorem mono (hR : RowCost R h) (hh : h ≤ k) : RowCost R k :=
  fun i => (hR i).trans (Real.exp_le_exp.mpr hh)

theorem entry_le (hR : RowCost R h) (i : ι) (j : κ) :
    |(R i j : ℝ)| ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => abs_nonneg (R i x : ℝ)) (Finset.mem_univ j)).trans (hR i)

theorem one [DecidableEq κ] : RowCost (1 : Matrix κ κ ℤ) 0 := by
  intro i
  simp [one_apply, apply_ite]

theorem submatrix {σ : Type} [Fintype σ] (hR : RowCost R h)
    (f : τ → ι) (g : σ ≃ κ) : RowCost (R.submatrix f g) h := by
  intro t
  exact le_trans (g.sum_comp (fun j => |(R (f t) j : ℝ)|)).le (hR (f t))

theorem blockDiagonal [Fintype τ] [DecidableEq τ] {Q : τ → Matrix ι κ ℤ}
    (hQ : ∀ t, RowCost (Q t) h) : RowCost (blockDiagonal Q) h := by
  rintro ⟨i, t⟩
  simpa [Fintype.sum_prod_type, blockDiagonal_apply, apply_ite] using hQ t i

theorem mul [Fintype τ] {S : Matrix κ τ ℤ}
    (hR : RowCost R h) (hS : RowCost S k) : RowCost (R * S) (h + k) := by
  intro i
  calc
    _ ≤ ∑ t, ∑ j, |(R i j : ℝ)| * |(S j t : ℝ)| := by
      simp only [mul_apply, Int.cast_sum, Int.cast_mul, ← abs_mul]
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(R i j : ℝ)| * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR i) (Real.exp_pos _).le

end RowCost

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_Good
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closure properties of transports (Section 7.1)

`Good` keeps track of estimates for a specific integer transport matrix. We show
compatibility with matrix multiplication, reindexing and forming block diagonal
matrices. The identity matrix works for masks agreeing on a large fraction of indices.
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Decoder Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter

variable {G ι κ : Type} [Fintype ι] [Fintype κ]

namespace Good

section

variable [Mul G] {P : PacketSys G} {x y z : ι → G}
  {R S : Matrix ι ι ℤ} {h h' ℓ ℓ' : ℝ}

/-- Constructor: it suffices to check the determinant with one particular
`DecidableEq` instance. -/
theorem mk' [i : DecidableEq ι]
    (hd : R.det ≠ 0) (hr : RowCost R h)
    (hl : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G),
      Leaks (P p) (g * x ·) (g * y ·) R ℓ) :
    Good P x y R h ℓ := by
  refine ⟨?_, hr, hl⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact hd

theorem mono (t : Good P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ g
  apply LowRank.mono (hp g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Compose two good transports (the second matrix acts on the output of the first). -/
theorem trans (t : Good P x y R h ℓ) (u : Good P y z S h' ℓ') :
    Good P x z (S * R) (h + h') (ℓ + ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks, u.leaks] with p ht hu
  intro _ g
  unfold Leaks
  rw [red_mul, discrepancy_mul _ ((P p).F ∘ (g * y ·)), add_mul, add_mul]
  exact (LowRank.mul_left (ht g) _).add (LowRank.mul_right (hu g) _)

/-- Change input and output indexing independently. -/
theorem reindex (t : Good P x y R h ℓ) (e f : κ ≃ ι) :
    Good P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · rw [← abs_ne_zero, abs_det_submatrix_equiv_equiv, abs_ne_zero]
    exact t.det_ne
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ g
  unfold Leaks
  rw [Fintype.card_congr e]
  have eq :
      discrepancy ((P p).F ∘ (g * (x ∘ e) ·)) ((P p).F ∘ (g * (y ∘ f) ·))
          (red p (R.submatrix f e)) =
        (discrepancy ((P p).F ∘ (g * x ·)) ((P p).F ∘ (g * y ·)) (red p R)).submatrix
          (fun i => (f i.1, i.2)) (fun j => (e j.1, j.2)) := by
    ext
    rfl
  rw [eq]
  exact LowRank.submatrix (ht g) _ _

/-- Combine parallel transports in block diagonal. -/
theorem blockDiagonal [DecidableEq κ] {A : κ → Matrix ι ι ℤ}
    {x y : ι × κ → G}
    (t : ∀ k, Good P (fun i => x (i, k)) (fun i => y (i, k)) (A k) h ℓ) :
    Good P x y (blockDiagonal A) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ g
  unfold Leaks
  rw [red_blockDiagonal, discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Identity transport: each column over an agreeing pair of masks has zero discrepancy. -/
theorem one [DecidableEq ι] (P : PacketSys G)
    (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ * Fintype.card ι) :
    Good P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ g
  unfold Leaks
  rw [red_one]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i, v⟩ ⟨j, b⟩ h
    have hj : x j = y j := not_not.mp h
    by_cases hij : i = j
    · subst j
      simp only [discrepancy_apply, Function.comp_apply, hj, sub_self, mul_zero]
    · simp only [discrepancy_apply, one_apply_ne hij, zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)), Fintype.card_prod, Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)

end

/-- Uniformity in the simultaneous left translation. -/
theorem leftTranslate [Semigroup G] {P : PacketSys G} {x y : ι → G}
    {R : Matrix ι ι ℤ} {h ℓ : ℝ} (t : Good P x y R h ℓ) (g : G) :
    Good P (g * x ·) (g * y ·) R h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ a
  simpa only [mul_assoc] using ht (a * g)

end Good

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruentTransport
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {G I ι κ : Type} [Fintype ι] [Fintype κ] {m : I → ℕ} {P : PacketSys G}

/-- Transport between concrete lists, in all scenarios with congruences. -/
def FamilyTrip [Mul G] (P : PacketSys G) (m : I → ℕ) (x y : Option I → ι → G)
    (h : Option I → ℝ) (l : ℝ) : Prop :=
  ∃ R : Option I → Matrix ι ι ℤ, (∀ i, Good P (x i) (y i) (R i) (h i) l) ∧
    ∀ i, red (m i) (R (some i)) = red (m i) (R none)

namespace FamilyTrip

variable {x y z : Option I → ι → G} {h k : Option I → ℝ} {l l' : ℝ}

section

variable [Mul G]

theorem mono (t : FamilyTrip P m x y h l) (hh : h ≤ k) (hl : l ≤ l') :
    FamilyTrip P m x y k l' := by
  obtain ⟨_, g, c⟩ := t
  exact ⟨_, fun i => (g i).mono (hh i) hl, c⟩

/-- Composition in each scenario adds the cost and leakage bounds. -/
theorem trans (t : FamilyTrip P m x y h l) (u : FamilyTrip P m y z k l') :
    FamilyTrip P m x z (h + k) (l + l') := by
  obtain ⟨R, g, c⟩ := t
  obtain ⟨S, g', c'⟩ := u
  refine ⟨fun i => S i * R i, fun i => (g i).trans (g' i), fun i => ?_⟩
  rw [red_mul, red_mul, c i, c' i]

/-- Reindex the two endpoints independently (but throughout all scenarios). -/
theorem reindex (t : FamilyTrip P m x y h l) (e f : κ ≃ ι) :
    FamilyTrip P m (fun i => x i ∘ e) (fun i => y i ∘ f) h l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨fun i => (R i).submatrix f e, fun i => (g i).reindex e f,
    fun i => congrArg (·.submatrix f e) (c i)⟩

/-- Parallelize over the right index. -/
theorem batch_right {x y : Option I → ι × κ → G}
    (t : ∀ k : κ, FamilyTrip P m (fun i j => x i (j, k)) (fun i j => y i (j, k)) h l) :
    FamilyTrip P m x y h l := by
  classical
  choose R g c using t
  refine ⟨fun i => Matrix.blockDiagonal fun k => R k i,
    fun i => Good.blockDiagonal fun k => g k i, fun i => ?_⟩
  rw [red_blockDiagonal, red_blockDiagonal]
  exact congrArg Matrix.blockDiagonal (funext fun k => c k i)

/-- Parallelize over the left index. -/
theorem batch {x y : Option I → ι × κ → G}
    (t : ∀ j : ι, FamilyTrip P m (fun i k => x i (j, k)) (fun i k => y i (j, k)) h l) :
    FamilyTrip P m x y h l := by
  have u : FamilyTrip P m (fun i => x i ∘ Prod.swap) (fun i => y i ∘ Prod.swap) h l :=
    batch_right t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

/-- Two lists that match give transport after deterministic postprocessing of
the masks. A single matrix works in all scenarios even when the postprocessing
varies with the scenario. -/
theorem of_match (P : PacketSys G) {A : Type} {x y : ι → A}
    (hm : Match x y l) (f : Option I → A → G) :
    FamilyTrip P m (fun i => f i ∘ x) (fun i => f i ∘ y) 0 l := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : FamilyTrip P m (fun i => f i ∘ x) (fun i => (f i ∘ y) ∘ e) 0 l := by
    refine ⟨fun _ => 1, fun i => Good.one P ?_, fun _ => rfl⟩
    refine le_trans (Nat.cast_le.mpr ?_) he
    exact Nat.card_mono (Set.toFinite _)
      (fun j hj h => hj (congrArg (f i) h))
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

end

end FamilyTrip
end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_BoxSpec
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of expansion (§7): interface

`Box s L` indexes the masks for a given length s and scale L. We vary
slightly from the paper by taking coordinate side intervals
`[0, exp(wL))`, instead of `[-exp(wL),exp(wL)]`, where `w` is distance from
the diagonal. Box cardinality and boundary estimates work equally well.

`BoxTheorems` packages all facts used later about these boxes. In
particular `exists_word` builds words of elementary moves for any mask
in the larger box. The matching guarantee on word prefixes supplies
the vertical arrows in the figure in “Expansion by elementary moves.”
The matches `match_mul` and `match_central` are used at the end of one
step of expansion and at the central translation of §8 respectively.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

open Decoder Real

/-- Width of the interval of entries at a given root. -/
def boxWidth (L : ℝ) {s : ℕ} (r : Root s) : ℕ :=
  ⌈exp (r.step * L)⌉₊

/-- Masks in a box of logarithmic scale `L`. -/
structure Box (s : ℕ) (L : ℝ) where
  coord : (r : Root s) → Fin (boxWidth L r)

namespace Box

variable {s : ℕ} {L : ℝ}

def equivCoord : Box s L ≃ ((r : Root s) → Fin (boxWidth L r)) :=
  ⟨coord, Box.mk, fun _ => rfl, fun _ => rfl⟩

instance instFintype : Fintype (Box s L) :=
  Fintype.ofEquiv _ equivCoord.symm

instance instNonempty : Nonempty (Box s L) :=
  ⟨⟨fun _ => ⟨0, Nat.ceil_pos.mpr (exp_pos _)⟩⟩⟩

/-- The mask as a unitriangular matrix. -/
def val (g : Box s L) : G s ℤ :=
  G.ofEntry fun r => (g.coord r).val

end Box

/-- Number of elementary moves sufficient to construct any one mask. -/
def wordLength (s : ℕ) : ℕ := (s + 1) ^ 2 * 8 ^ s

/-- Quantitative geometry of the boxes used for expansion in §7. -/
structure BoxTheorems : Prop where
  wordLength_le {s : ℕ} (hs : 1000 ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2)
  log_card {s : ℕ} {L : ℝ} (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) :
    Real.log (Fintype.card (Box s L)) ≤ 4 * (s : ℝ) ^ 3 * L
  match_central {s : ℕ} [NeZero s] {L : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) (y : ℤ) (hy : |(y : ℝ)| ≤ exp (L / 2)) :
    Match (fun g : Box s L => g.val) (fun g => central s y * g.val)
      (exp (-L / (16 * s)))
  match_mul {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (g : Box s L) :
    Match (fun u : Box s L' => g.val * u.val) (fun u => u.val)
      (exp (-L / (16 * s)))
  /-- There is a word (padded indefinitely), represented here by its prefix products
  `F k`, reaching `u.val` in `wordLength s` elementary moves. Also, the list of
  masks `g.val * F k` at each prefix is approximately invariant, up to permutation,
  under elementary moves of sufficiently small size. -/
  exists_word {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (u : Box s L') :
    ∃ F : ℕ → G s ℤ, F 0 = 1 ∧ F (wordLength s) = u.val ∧
      (∀ k, ∃ (i : Fin s) (t : ℤ), |(t : ℝ)| ≤ exp (2 * L) ∧
        F (k + 1) = F k * simple i t) ∧
      ∀ k (i : Fin s) (j : ℤ), |(j : ℝ)| ≤ exp (L / 4) →
        Match (fun g : Box s L => g.val * F k)
          (fun g => g.val * F k * simple i j)
          (exp (-L / (16 * s)))

end OAI.NumberTheory.ABC.Transport
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_Match
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching empirical distributions by a permutation

§7. Loss here is the fraction unmatched. In transport this directly
bounds the leakage of transporting along the permutation.
-/

section

namespace OAI.NumberTheory.ABC.Transport

variable {ι α β : Type} [Fintype ι]

namespace Match

open Function

variable {x y : ι → α} {a : ℝ}

theorem symm (h : Match x y a) : Match y x a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  let E : {i // y i ≠ x (e.symm i)} ≃ {i // x i ≠ y (e i)} :=
    e.symm.subtypeEquiv fun _ => by rw [e.apply_symm_apply]; exact ne_comm
  simpa only [Nat.card_congr E] using he

end Match

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_Ride
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport between concrete lists (Section 7.1)

Composition, matching, reindexing and batching. See `ABC.Transport.Shuttle`
for the length-flexible API.
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Decoder

variable {G ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G} {h h' ℓ ℓ' : ℝ}

section

variable [Mul G] {P : PacketSys G}

namespace Trip

theorem mono (t : Trip P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩

theorem trans (t : Trip P x y h ℓ) (u : Trip P y z h' ℓ') :
    Trip P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩

theorem reindex (t : Trip P x y h ℓ) (e f : κ ≃ ι) :
    Trip P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩

theorem of_match (P : PacketSys G) (hm : Match x y ℓ) :
    Trip P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

theorem batch {x y : ι × κ → G}
    (t : ∀ i, Trip P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

end Trip

namespace Ride

theorem mono (t : Ride P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩

theorem symm (t : Ride P x y h ℓ) : Ride P y x h ℓ :=
  ⟨t.backward, t.forward⟩

/-- Compose and add the two costs. -/
theorem trans (t : Ride P x y h ℓ) (u : Ride P y z h' ℓ') :
    Ride P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward

/-- Reindex both lists independently. -/
theorem reindex₂ (t : Ride P x y h ℓ) (e f : κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩

/-- Agreement up to permutation and a small exceptional set. -/
theorem of_match (P : PacketSys G) (hm : Match x y ℓ) :
    Ride P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩

/-- Batch separate transports, indexed by the first factor of a product. -/
theorem batch {x y : ι × κ → G}
    (t : ∀ i, Ride P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩

end Ride

end

section Translation

variable [Semigroup G] {P : PacketSys G}

theorem Trip.leftTranslate (t : Trip P x y h ℓ) (g : G) :
    Trip P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩

/-- Simultaneous left translation of both lists. -/
theorem Ride.leftTranslate (t : Ride P x y h ℓ) (g : G) :
    Ride P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩

end Translation

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_Shuttle
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport with flexible indexing

Final API for Section 7.1. A `Shuttle` between lists can carry us between any of
their expansions of suitable common length. Construct it from one concrete `Ride`
using `Shuttle.of_ride`. Compose shuttles via `Shuttle.trans`.

`Routing.Shuttle` extends the construction to other transport relations and
height budgets. Effective abc uses it to control folding modulo primes.
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Decoder

/-- Abstract laws for transport budgets, sufficient to assemble box expansion.
`ride x y h ℓ` is a certificate, at height budget `h` and leakage budget `ℓ`,
to move between lists `x` and `y`. Height budgets can be multidimensional.
In the ordinary transport instance (`Routing.plain`), `ride` is simply `Ride`. -/
structure Routing (G H : Type) [Mul G] [AddCommMonoid H] [Preorder H] where
  ride {ι : Type} [Fintype ι] (x y : ι → G) (h : H) (ℓ : ℝ) : Prop
  mono {ι : Type} [Fintype ι] {x y : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → h ≤ h' → ℓ ≤ ℓ' → ride x y h' ℓ'
  symm {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ride y x h ℓ
  trans {ι : Type} [Fintype ι] {x y z : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → ride y z h' ℓ' → ride x z (h + h') (ℓ + ℓ')
  reindex {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ∀ e f : κ ≃ ι, ride (x ∘ e) (y ∘ f) h ℓ
  of_match {ι : Type} [Fintype ι] {x y : ι → G} {ℓ : ℝ} :
    Match x y ℓ → ride x y 0 ℓ
  batch {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι × κ → G} {h : H} {ℓ : ℝ} :
    (∀ i, ride (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) → ride x y h ℓ
  leftTranslate {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    (∀ a b c : G, a * b * c = a * (b * c)) → ride x y h ℓ →
      ∀ g : G, ride (g * x ·) (g * y ·) h ℓ

section General

variable {G H ι κ τ : Type} [Mul G] [AddCommMonoid H] [Preorder H]
    [Fintype ι] [Fintype κ] [Fintype τ] {h h' : H} {ℓ ℓ' : ℝ} {D E : ℕ}

/-- Ability to transport between expanded lists of any length divisible by `D`. -/
structure Routing.Shuttle (R : Routing G H) (x : ι → G) (y : κ → G) (h : H) (ℓ : ℝ) (D : ℕ) :
    Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      R.ride (x ∘ f) (y ∘ g) h ℓ

end General

/-! ## Specialization to integer transport matrices -/

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_ExpansionBounds
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conditions for expanding and folding paths

Sections 8–9 of OpenAI's *Effective abc and exceptional hypersurfaces for
higher sums* adapt box expansion from *Witt jets, the abc conjecture,
and uniform heights on marked curves*. Here the expansion must respect
explicit dimension and height bounds and allow folding modulo any
auxiliary prime.

The relation `Routing.ride` allows reversal, composition and batching
of steps. A `Routing.Shuttle` between boxes gives transport between
uniform lists of any common length divisible by a prescribed integer.
In the application the relation tracks ordinary transport and padded
transports with congruent matrices for the target and each replacement.
The expansion proof needs only the routing laws and `CanMove`.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

variable (p : Params) {I : Type}

/-- Height bounds for the target and the replacement labels, respectively. -/
def labelCost (a b : ℝ) : Option I → ℝ
  | none => a
  | some _ => b

@[simp] theorem labelCost_none (a b : ℝ) : labelCost (I := I) a b none = a := rfl
@[simp] theorem labelCost_some (a b : ℝ) (i : I) : labelCost a b (some i) = b := rfl

/-- Availability of elementary moves on a list of nodes. In ordinary transport
the analogous `Transport.Hermite.Spec` uses integral Hermite matrices.
Connecting the folded moves costs at most `1 / p.X ^ 40` in additional
leakage and allows a smaller height bound. -/
def CanMove (R : Routing (G p.s ℤ) (Option I → ℝ)) : Prop :=
  ∀ σ : ℝ, 1 / p.X ^ 510 ≤ σ → σ ≤ p.σ.a / (2 * (p.s : ℝ)^3) →
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (p.s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * p.q ∧
      ∀ (i : Fin p.s) (g : G p.s ℤ) (t : ℤ),
        R.ride (fun j : Fin m × Fin ν => g * simple i (j.1.val : ℤ))
          (fun j => g * simple i (t + j.1.val))
          (labelCost (10 * m * ν * log (2 + m + |(t : ℝ)|)) (p.q * p.X^600))
          (10 * (p.s : ℝ)^3 * σ / p.σ.a + 1 / p.X^40)

/-- Expansion between boxes, with explicit size/leakage bounds and controlled
height costs on both the original path and its folds. The ending log-scale
`B` is on the geometric grid beginning at `A`.

The cost is linear in `B` on the original path and uniformly bounded by
`p.q * p.X ^ 610` on the folds. -/
def CanExpand (R : Routing (G p.s ℤ) (Option I → ℝ)) : Prop :=
  ∀ (A : ℝ) (j : ℕ) (B : ℝ), (p.s : ℝ)^56 ≤ A → A ≤ (p.s : ℝ)^220 →
    B = Expansion.level p.s A j → B ≤ p.X^1000 →
      ∃ D : ℕ, log D ≤ p.X^1100 ∧
        Routing.Shuttle R (fun g : Box p.s A => g.val) (fun g : Box p.s B => g.val)
          (labelCost (p.q * B * exp A) (p.q * p.X^610))
          (2 * exp (-A / (64 * p.s))) D

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_FoldableTransport
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {G I B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype B]
  {P : PacketSys G} {m : I → ℕ} {f : Option I → G → B → G}
  {x y z : ι → G} {h k : Option I → ℝ} {l l' : ℝ}

/-- Encode a list by sending each of its entries to a block in each scenario. -/
def encode [Mul G] (f : Option I → G → B → G) (u : G) (x : ι → G) :
    Option I → ι × B → G :=
  fun i jb => f i (u * x jb.1) jb.2

/-- An ordinary ride, plus transports both ways in all scenarios and after
arbitrary left multiplication before encoding. -/
structure FoldRide [Mul G] (P : PacketSys G) (m : I → ℕ)
    (f : Option I → G → B → G) (x y : ι → G) (h : Option I → ℝ) (l : ℝ) : Prop where
  plain : Ride P x y (h none) l
  forward (u : G) : FamilyTrip P m (encode f u x) (encode f u y) h l
  backward (u : G) : FamilyTrip P m (encode f u y) (encode f u x) h l

namespace FoldRide

section

variable [Mul G]

theorem mono (t : FoldRide P m f x y h l) (hh : h ≤ k) (hl : l ≤ l') :
    FoldRide P m f x y k l' :=
  ⟨t.plain.mono (hh none) hl,
   fun u => (t.forward u).mono hh hl, fun u => (t.backward u).mono hh hl⟩

theorem symm (t : FoldRide P m f x y h l) : FoldRide P m f y x h l :=
  ⟨t.plain.symm, t.backward, t.forward⟩

theorem trans (s : FoldRide P m f x y h l) (t : FoldRide P m f y z k l') :
    FoldRide P m f x z (h + k) (l + l') := by
  refine ⟨s.plain.trans t.plain, fun u => (s.forward u).trans (t.forward u), fun u => ?_⟩
  rw [add_comm h, add_comm l]
  exact (t.backward u).trans (s.backward u)

theorem reindex (t : FoldRide P m f x y h l) (e d : κ ≃ ι) :
    FoldRide P m f (x ∘ e) (y ∘ d) h l :=
  ⟨t.plain.reindex₂ e d,
    fun u => (t.forward u).reindex (e.prodCongr (.refl B)) (d.prodCongr (.refl B)),
    fun u => (t.backward u).reindex (d.prodCongr (.refl B)) (e.prodCongr (.refl B))⟩

lemma batch_encoded {x y : ι × κ → G} {u : G}
    (t : ∀ j : ι, FamilyTrip P m
      (encode f u fun k => x (j, k)) (encode f u fun k => y (j, k)) h l) :
    FamilyTrip P m (encode f u x) (encode f u y) h l := by
  let e := Equiv.prodAssoc ι κ B
  have v : FamilyTrip P m
      (fun i => encode f u x i ∘ e.symm) (fun i => encode f u y i ∘ e.symm) h l :=
    FamilyTrip.batch t
  exact v.reindex e e

theorem batch {x y : ι × κ → G}
    (t : ∀ j : ι, FoldRide P m f (fun k => x (j, k)) (fun k => y (j, k)) h l) :
    FoldRide P m f x y h l :=
  ⟨Ride.batch fun j => (t j).plain,
   fun u => batch_encoded fun j => (t j).forward u,
   fun u => batch_encoded fun j => (t j).backward u⟩

/-- Matching is automatically respected by all encodings. -/
theorem of_match (hm : Match x y l) : FoldRide P m f x y 0 l :=
  ⟨Ride.of_match P hm,
   fun u => FamilyTrip.batch_right fun b => FamilyTrip.of_match P hm
     (fun i g => f i (u * g) b),
   fun u => FamilyTrip.batch_right fun b => FamilyTrip.of_match P hm.symm
     (fun i g => f i (u * g) b)⟩

end

theorem leftTranslate [Semigroup G] (t : FoldRide P m f x y h l) (a : G) :
    FoldRide P m f (fun j => a * x j) (fun j => a * y j) h l := by
  refine ⟨t.plain.leftTranslate a, fun u => ?_, fun u => ?_⟩
  · unfold encode
    simp only [← mul_assoc]
    exact t.forward (u * a)
  · unfold encode
    simp only [← mul_assoc]
    exact t.backward (u * a)

end FoldRide
end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_IdentityTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport

variable {M ι κ : Type} [Mul M] [Fintype ι] [Fintype κ]

/-- Existence of a `Trip` of height ≤ `h`, leakage ≤ `e`, reducing to
the identity mod ℓ. -/
def IdTrip (P : PacketSys M) (ℓ : ℕ) (x y : ι → M) (h e : ℝ) : Prop :=
  ∃ R, Good P x y R h e ∧ ∀ [DecidableEq ι], red ℓ R = 1

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_Padding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Padded transports between congruent masks

The buffer list `Pad` supplies an independent index for reconnecting
consecutive layers of a folded path. For small masks `x` and `y`
congruent modulo `ℓ^s`, `Pad.repair` transports the list of products
`g * x` to the list of products `g * y`. Its matrix reduces to the
identity modulo `ℓ`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

/-- Reduction of a mask to the unitriangular group mod ℓ^s. -/
def reduceHom (s ℓ : ℕ) : G s ℤ →* G s (ZMod (ℓ^s)) :=
  Unitriangular.map (Int.castRingHom _)

/-- An integer mask of small entries with the same reduction. -/
def reduce {s : ℕ} (ℓ : ℕ) (x : G s ℤ) : G s ℤ :=
  G.ofEntry fun r => Decoder.entry x r % (ℓ^s : ℕ)

/-- All entries bounded in absolute value by exp W. -/
def Tiny {s : ℕ} (W : ℝ) (x : G s ℤ) : Prop :=
  ∀ i j, |(x i j : ℝ)| ≤ exp W

/-- A repeated box list at log scale L serving as buffer. -/
structure Pad (p : Params) (P : PacketSys (G p.s ℤ)) (L : ℝ) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  box : I → Box p.s L
  even : EvenFibers box
  log_card : log (Fintype.card I) ≤ p.X ^ 200
  match_small {x : G p.s ℤ} : Tiny (p.X ^ 10) x →
    Match (fun i => (box i).val) (fun i => (box i).val * x) (1 / p.X ^ 50)
  repair (ℓ : p.primes) {x y : G p.s ℤ} :
    Tiny (p.X ^ 10) x → Tiny (p.X ^ 10) y → reduceHom p.s ℓ x = reduceHom p.s ℓ y →
    IdTrip P ℓ (fun i => (box i).val * x) (fun i => (box i).val * y)
      (p.q * p.X ^ 200) (1 / p.X ^ 50)

attribute [instance] Pad.finite Pad.nonempty

/-- The repeated mask list. -/
abbrev Pad.mask {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ} (b : Pad p P L)
    (i : b.I) : G p.s ℤ :=
  (b.box i).val

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_BoxArithmetic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Box expansion: estimates for one step size

We only need the case of very long Witt vectors and very large
starting box scale. Then the step increment `d = L/(8s)` is small
compared to the scale `L`, but large compared to `s` and the log of
the number of moves. Here we record elementary scale inequalities
useful for the group geometry.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open Real

structure Scales (s : ℕ) (L d : ℝ) : Prop where
  s_ge : (1000 : ℝ) ≤ s
  L_eq : L = 8 * s * d
  d_ge : 100 * (s : ℝ) ^ 2 ≤ d

end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_BoxDilation
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carnot dilation and growth

To estimate relative displacements in a mask box, we will apply the
group's dilation with parameter `exp (-L)`. Then ordinary matrix
product estimates suffice. We need one stronger estimate for products
of many matrices (up to the word length), supplied by
`entry_norm_prod_le`: unitriangular products have polynomial,
not exponential, growth in the number of factors and their norms.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open Matrix (BlockUnitriangular )

open Decoder OAI.LinearAlgebra Real

abbrev RM (s : ℕ) := Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ

variable {s : ℕ}

/-- Morphism from integral masks to real unitriangular matrices by dilation. -/
def dilUT (L : ℝ) : G s ℤ →* G s ℝ :=
  (Unitriangular.scale (exp (-L))).comp (Unitriangular.map (Int.castRingHom ℝ))

/-- The underlying matrix. -/
def dil (L : ℝ) : G s ℤ →* RM s where
  toFun g := (dilUT L g).toMatrix
  map_one' := by rw [map_one, Unitriangular.toMatrix_one]
  map_mul' _ _ := by rw [map_mul, Unitriangular.toMatrix_mul]

/-- Entrywise absolute value bound, specified on log scale. -/
def Bound (A : RM s) (E : ℝ) : Prop :=
  ∀ i j, |A i j| ≤ exp E

open scoped Pointwise

end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_Encoding
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding masks along a folded path

At the target we multiply each mask on the left by a buffer mask.
At a replacement prime `ℓ` we first reduce the entries modulo `ℓ^s`.
Matches between lists survive this encoding.

Reduction to chosen representatives need not preserve multiplication.
The additional buffer index lets us pass between small representatives
of a single residue class using `Pad.to_enc` and `Pad.of_enc`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}

/-- A tiny representative at each replacement scenario. -/
def FitsLabel (x : p.Label → G p.s ℤ) : Prop :=
  ∀ ℓ : p.primes, Tiny (p.X ^ 10) (x (some ℓ)) ∧
    reduceHom p.s ℓ (x (some ℓ)) = reduceHom p.s ℓ (x none)

/-- Use canonical representatives in the replacements. -/
def rep (x : G p.s ℤ) : p.Label → G p.s ℤ
  | none => x
  | some ℓ => reduce ℓ x

namespace Pad

variable (b : Pad p P L)

/-- The encoding for folding. -/
def enc (i : p.Label) (x : G p.s ℤ) (j : b.I) : G p.s ℤ :=
  b.mask j * rep x i

/-- `FoldRide` with this encoding makes a routing. -/
def routing : Routing (G p.s ℤ) (p.Label → ℝ) where
  ride := FoldRide P Subtype.val b.enc
  mono := FoldRide.mono
  symm := FoldRide.symm
  trans := FoldRide.trans
  reindex := FoldRide.reindex
  of_match := FoldRide.of_match
  batch := FoldRide.batch
  leftTranslate _ := FoldRide.leftTranslate

end Pad
end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_HermiteMatrix
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral Hermite transport matrix

This is the node-change matrix for §7 (`transport:hermite`) with a
per-node change of input basis, to keep it integral.

Taylor sampling determines a polynomial of degree less than the total number
of sample slots, over any field, provided the nodes are distinct. For each
input slot we exhibit an integral polynomial of such degree: its samples vanish
at every other input node, and the samples for its own node give an invertible
triangular block. Our matrix consists of the samples of these polynomials at
the *output* nodes; in other words this implements the node change of the manuscript
after independent mixing at each input node.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

/-- A node number and Taylor order. -/
abbrev Slot (m ν : ℕ) := Fin m × Fin ν

variable {R : Type*} [CommRing R] {m ν : ℕ}

/-- Nodes `x + j`; `x` is the shift. Sample at these nodes through order `ν - 1`. -/
def sample (x : R) : R[X] →ₗ[R] (Slot m ν → R) :=
  LinearMap.pi fun j => (lcoeff R j.2.val).comp (taylor (x + j.1.val))

/-- Integral node-local basis polynomial. -/
def fundamental (R : Type*) [CommRing R] (j : Slot m ν) : R[X] :=
  (X - C (j.1.val : R)) ^ j.2.val *
    ∏ k ∈ Finset.univ.erase j.1, (X - C (k.val : R)) ^ ν

/-- The Hermite transport matrix from nodes starting at 0 to nodes starting at `x`. -/
def matrix (x : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => sample x (fundamental R j) i

variable {K : Type*} [Field K]

/-- Taylor sampling restricted by degree. -/
def sampleLT (x : R) : degreeLT R (m * ν) →ₗ[R] (Slot m ν → R) :=
  (sample x).comp (degreeLT R (m * ν)).subtype

end OAI.NumberTheory.ABC.Transport.Hermite
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_HermiteLeakage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

open Module (finrank)

/-- A line of packets with sections and polynomial lifting at 0.
`η` is a bound for the relative increase in packet dimension needed
to accommodate Taylor coefficients of the lifts. -/
structure Line (K V B : Type) [Field K] [Fintype V]
    [Fintype B] [DecidableEq B] (ν D : ℕ) (η : ℝ) where
  F : ℤ → Matrix V B K
  π : Matrix B V K
  left_inv (z) : π * F z = 1
  plus : ℤ → Submodule K (V → K)
  sub (z) : LinearMap.range (F z).mulVecLin ≤ plus z
  size (z) : (finrank K (plus z) : ℝ) ≤ (1 + η) * Fintype.card B
  w : B → V → K[X]
  degree (b v) : (w b v).natDegree ≤ D
  constantCoeff (b v) : (w b v).coeff 0 = F 0 v b
  samples (b) (z : ℤ) (h : ℕ) : h < ν →
    (fun v => (taylor (z : K) (w b v)).coeff h) ∈ plus z

end OAI.NumberTheory.ABC.Transport.Hermite
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_HermiteMain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the Hermite move

Apply the integral matrix and leakage lemmas from this directory with
aperture growth coming from strong packets; this proves `Hermite.Spec`.
Our node count is chosen via the aperture budget alone (rather than
defining it in terms of the multiplicity); only multiplicity grows with q.
-/

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Decoder Filter

variable {s m ν q : ℕ} {a σ : ℝ}

/-- The numerical conditions needed for applying the leakage bound. -/
structure Fits (s : ℕ) (a σ : ℝ) (q m ν : ℕ) : Prop where
  σpos : 0 < σ
  small : σ ≤ a / (2 * (s : ℝ)^3)
  large : (s : ℝ)^3 ≤ σ * q
  many : (ν : ℝ) ≤ σ * q
  loss : 4 * (s : ℝ)^2 * q ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν)

end OAI.NumberTheory.ABC.Transport.Hermite
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_ElementaryMove
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The folded elementary move

Our padding approach to §9 is described at `Fold.Encoding`. Here we
show that the foldable-ride requirement with that encoding permits elementary
moves (`Pad.canMove`).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold.Pad
open ABC.Transport ABC.Decoder
open Hermite Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

/-- Height allowance for one elementary move in the original scenario. -/
def cost (m ν : ℕ) (t : ℤ) : ℝ := 10 * m * ν * log (2 + m + |(t : ℝ)|)

/-- Use the original shift and its least residues. -/
def shift (t : ℤ) : p.Label → ℤ
  | none => t
  | some ℓ => t % (ℓ.val ^ p.s : ℕ)

/-- Cost and node bound for folded moves. In the product of the node
and multiplicity bounds one power of `σ` cancels. -/
structure Affordable (p : Params) (m ν : ℕ) : Prop where
  small : (m : ℝ) ≤ exp (p.X ^ 2)
  budget (t : ℤ) (ℓ : p.primes) : cost m ν (shift t (some ℓ)) ≤ p.q * p.X ^ 570

@[reducible] noncomputable def ec70722_1642_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec70722_1642_1_3 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec70722_1642_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec70722_1642_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) (nat_lit 1)

@[reducible] noncomputable def ec70722_1642_1_6 :
    Real → Real :=
  fun (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false σ

@[reducible] noncomputable def ec70722_1642_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec70722_1642_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec70722_1642_1_10 :
    Nat → Real :=
  fun (m : Nat) ↦ ec70722_1642_1_4 m

@[reducible] noncomputable def ec70722_1642_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec70722_1642_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec70722_1642_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec70722_1642_1_15 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec70722_1642_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec70722_1642_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))

@[reducible] noncomputable def ec70722_1642_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec70722_1642_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_5

@[reducible] noncomputable def ec70722_1642_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec70722_1642_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_1642_1_2

@[reducible] noncomputable def ec70722_1642_1_22 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1642_1_4 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec70722_1642_1_24 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1642_1_10 m)

@[reducible] noncomputable def ec70722_1642_1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec70722_1642_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_19

@[reducible] noncomputable def ec70722_1642_1_31 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1642_1_22 p)

@[reducible] noncomputable def ec70722_1642_1_33 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec70722_1642_1_35 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) (nat_lit 1) ec70722_1642_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 543506214516))

@[reducible] noncomputable def ec70722_1642_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_30

@[reducible] noncomputable def ec70722_1642_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_36

@[reducible] noncomputable def ec70722_1642_1_41 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec70722_1642_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec70722_1642_1_42 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec70722_1642_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_40

@[reducible] noncomputable def ec70722_1642_1_46 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1642_1_42 (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec70722_1642_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_45

@[reducible] noncomputable def ec70722_1642_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_47

@[reducible] noncomputable def ec70722_1642_1_50 :
    Real → Real :=
  fun (σ : Real) ↦ ec70722_1642_1_42 σ ec70722_1642_1_20

@[reducible] noncomputable def ec70722_1642_1_52 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec70722_1642_1_53 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1642_1_46 p ec70722_1642_1_17

@[reducible] noncomputable def ec70722_1642_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_49

@[reducible] noncomputable def ec70722_1642_1_55 :
    Real :=
  @OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc ec70722_1642_1_18)))

@[reducible] noncomputable def ec70722_1642_1_56 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1642_1_46 p ec70722_1642_1_20

@[reducible] noncomputable def ec70722_1642_1_57 :
    Real → Real :=
  fun (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1642_1_50 σ)

@[reducible] noncomputable def ec70722_1642_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_5 ec70722_1642_1_25 ec70722_1642_1_35

@[reducible] noncomputable def ec70722_1642_1_60 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec70722_1642_1_56 p)

@[reducible] noncomputable def ec70722_1642_1_62 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1642_1_53 p)

@[reducible] noncomputable def ec70722_1642_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec70722_1642_1_64 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1642_1_56 p)

@[reducible] noncomputable def ec70722_1642_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_54

@[reducible] noncomputable def ec70722_1642_1_67 :
    Real → Real :=
  fun (σ : Real) ↦ ec70722_1642_1_3 (ec70722_1642_1_50 σ)

@[reducible] noncomputable def ec70722_1642_1_68 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1642_1_60 p)

@[reducible] noncomputable def ec70722_1642_1_69 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1642_1_42 (ec70722_1642_1_22 p) ec70722_1642_1_20

@[reducible] noncomputable def ec70722_1642_1_70 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1642_1_3 (ec70722_1642_1_53 p)

@[reducible] noncomputable def ec70722_1642_1_71 :
    Real → Real :=
  fun (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1642_1_67 σ)

@[reducible] noncomputable def ec70722_1642_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_66

@[reducible] noncomputable def ec70722_1642_1_73 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1642_1_69 p)

@[reducible] noncomputable def ec70722_1642_1_74 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1642_1_70 p)

@[reducible] noncomputable def ec70722_1642_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_72

@[reducible] noncomputable def ec70722_1642_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_75

@[reducible] noncomputable def ec70722_1642_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_76

@[reducible] noncomputable def ec70722_1642_1_79 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_19 ec70722_1642_1_16 ec70722_1642_1_58

@[reducible] noncomputable def ec70722_1642_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_77

@[reducible] noncomputable def ec70722_1642_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_80

@[reducible] noncomputable def ec70722_1642_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_81

@[reducible] noncomputable def ec70722_1642_1_83 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1642_1_33 ec70722_1642_1_25 (ec70722_1642_1_70 p)

@[reducible] noncomputable def ec70722_1642_1_84 :
    Real :=
  ec70722_1642_1_42 ec70722_1642_1_52 ec70722_1642_1_18

@[reducible] noncomputable def ec70722_1642_1_85 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1642_1_83 p)

@[reducible] noncomputable def ec70722_1642_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_82

@[reducible] noncomputable def ec70722_1642_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_1642_1_84

@[reducible] noncomputable def ec70722_1642_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_86

@[reducible] noncomputable def ec70722_1642_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_88

@[reducible] noncomputable def ec70722_1642_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_89

@[reducible] noncomputable def ec70722_1642_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_90

@[reducible] noncomputable def ec70722_1642_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_91

@[reducible] noncomputable def ec70722_1642_1_93 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1642_1_33 ec70722_1642_1_55 (ec70722_1642_1_69 p)

@[reducible] noncomputable def ec70722_1642_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_92

@[reducible] noncomputable def ec70722_1642_1_96 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1642_1_93 p)

@[reducible] noncomputable def ec70722_1642_1_100 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_1642_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec70722_1642_1_2 ec70722_1642_1_84 ec70722_1642_1_41

@[reducible] noncomputable def ec70722_1642_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_1642_1_21 ec70722_1642_1_100

@[reducible] noncomputable def ec70722_1642_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_30 ec70722_1642_1_63 ec70722_1642_1_79

@[reducible] noncomputable def ec70722_1642_1_142 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_1642_1_33 (ec70722_1642_1_93 p) (ec70722_1642_1_67 σ)

@[reducible] noncomputable def ec70722_1642_1_145 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1642_1_142 p σ)

@[reducible] noncomputable def ec70722_1642_1_174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_36 ec70722_1642_1_87 ec70722_1642_1_123

@[reducible] noncomputable def ec70722_1642_1_199 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_40) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_40 (ec70722_1642_1_85 p) ec70722_1642_1_174

@[reducible] noncomputable def ec70722_1642_1_210 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_45 (ec70722_1642_1_24 m) (ec70722_1642_1_199 p)

@[reducible] noncomputable def ec70722_1642_1_223 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_47 ec70722_1642_1_8 (ec70722_1642_1_210 p m)

@[reducible] noncomputable def ec70722_1642_1_227 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m)

@[reducible] noncomputable def ec70722_1642_1_231 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m)

@[reducible] noncomputable def ec70722_1642_1_238 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_66 (ec70722_1642_1_145 p σ) (ec70722_1642_1_231 p m)

@[reducible] noncomputable def ec70722_1642_1_243 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_72 (ec70722_1642_1_96 p) (ec70722_1642_1_238 p σ m)

@[reducible] noncomputable def ec70722_1642_1_246 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_75) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_75 (ec70722_1642_1_71 σ) (ec70722_1642_1_243 p σ m)

@[reducible] noncomputable def ec70722_1642_1_248 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_76 (ec70722_1642_1_68 p) (ec70722_1642_1_246 p σ m)

@[reducible] noncomputable def ec70722_1642_1_251 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_77 (ec70722_1642_1_56 p) (ec70722_1642_1_248 p σ m)

@[reducible] noncomputable def ec70722_1642_1_253 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_80 (ec70722_1642_1_74 p) (ec70722_1642_1_251 p σ m)

@[reducible] noncomputable def ec70722_1642_1_254 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_81 (ec70722_1642_1_62 p) (ec70722_1642_1_253 p σ m)

@[reducible] noncomputable def ec70722_1642_1_255 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_82 (ec70722_1642_1_57 σ) (ec70722_1642_1_254 p σ m)

@[reducible] noncomputable def ec70722_1642_1_256 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_86 (ec70722_1642_1_73 p) (ec70722_1642_1_255 p σ m)

@[reducible] noncomputable def ec70722_1642_1_260 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_88 ec70722_1642_1_9 (ec70722_1642_1_256 p σ m)

@[reducible] noncomputable def ec70722_1642_1_261 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_89) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_89 (ec70722_1642_1_64 p) (ec70722_1642_1_260 p σ m)

@[reducible] noncomputable def ec70722_1642_1_262 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_90) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_90 (ec70722_1642_1_15 p) (ec70722_1642_1_261 p σ m)

@[reducible] noncomputable def ec70722_1642_1_263 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_91 (ec70722_1642_1_31 p) (ec70722_1642_1_262 p σ m)

@[reducible] noncomputable def ec70722_1642_1_264 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) ec70722_1642_1_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) ec70722_1642_1_92 (ec70722_1642_1_6 σ) (ec70722_1642_1_263 p σ m)

@[reducible] noncomputable def ec70722_1642_1_270 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

@[reducible] noncomputable def ec70722_1642_1_500 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_1642_1_142 p σ

@[reducible] noncomputable def ec70722_1790_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_3 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_16 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec70722_1790_1_17 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec70722_1790_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_27 :
    Real → Real :=
  fun (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false σ

@[reducible] noncomputable def ec70722_1790_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_34 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_42 :
    Nat → Real :=
  fun (m : Nat) ↦ ec70722_1790_1_17 m

@[reducible] noncomputable def ec70722_1790_1_43 :
    Nat → Real :=
  fun (ν : Nat) ↦ ec70722_1790_1_17 ν

@[reducible] noncomputable def ec70722_1790_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_46 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec70722_1790_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec70722_1790_1_50 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_1790_1_7 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_1790_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec70722_1790_1_7

@[reducible] noncomputable def ec70722_1790_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_31

@[reducible] noncomputable def ec70722_1790_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_1790_1_12

@[reducible] noncomputable def ec70722_1790_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec70722_1790_1_10

@[reducible] noncomputable def ec70722_1790_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_36

@[reducible] noncomputable def ec70722_1790_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70722_1790_1_18

@[reducible] noncomputable def ec70722_1790_1_56 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70722_1790_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_1790_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec70722_1790_1_19

@[reducible] noncomputable def ec70722_1790_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec70722_1790_1_24

@[reducible] noncomputable def ec70722_1790_1_58 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_17 (OAI.NumberTheory.ABC.Effective.Params.q p)

@[reducible] noncomputable def ec70722_1790_1_59 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70722_1790_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70722_1790_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec70722_1790_1_30

@[reducible] noncomputable def ec70722_1790_1_61 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 570) (instOfNatNat (nat_lit 570))

@[reducible] noncomputable def ec70722_1790_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_32

@[reducible] noncomputable def ec70722_1790_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70722_1790_1_30

@[reducible] noncomputable def ec70722_1790_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) ec70722_1790_1_2

@[reducible] noncomputable def ec70722_1790_1_65 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec70722_1790_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70722_1790_1_29

@[reducible] noncomputable def ec70722_1790_1_68 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_17 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec70722_1790_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec70722_1790_1_13

@[reducible] noncomputable def ec70722_1790_1_71 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))

@[reducible] noncomputable def ec70722_1790_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec70722_1790_1_33

@[reducible] noncomputable def ec70722_1790_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec70722_1790_1_37

@[reducible] noncomputable def ec70722_1790_1_74 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec70722_1790_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_1790_1_7

@[reducible] noncomputable def ec70722_1790_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_1790_1_22

@[reducible] noncomputable def ec70722_1790_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_1790_1_19

@[reducible] noncomputable def ec70722_1790_1_82 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_1790_1_46 p)

@[reducible] noncomputable def ec70722_1790_1_87 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec70722_1790_1_93 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec70722_1790_1_46 p)

@[reducible] noncomputable def ec70722_1790_1_97 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 570) (ec70722_1790_1_46 p)

@[reducible] noncomputable def ec70722_1790_1_98 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_42 m)

@[reducible] noncomputable def ec70722_1790_1_100 :
    Nat → Real :=
  fun (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_43 ν)

@[reducible] noncomputable def ec70722_1790_1_101 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 510) (ec70722_1790_1_46 p)

@[reducible] noncomputable def ec70722_1790_1_106 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_58 p)

@[reducible] noncomputable def ec70722_1790_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_1790_1_52

@[reducible] noncomputable def ec70722_1790_1_108 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec70722_1790_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70722_1790_1_55

@[reducible] noncomputable def ec70722_1790_1_110 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70722_1790_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_1790_1_78) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec70722_1790_1_78

@[reducible] noncomputable def ec70722_1790_1_113 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec70722_1790_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec70722_1790_1_69

@[reducible] noncomputable def ec70722_1790_1_115 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_68 p)

@[reducible] noncomputable def ec70722_1790_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_62

@[reducible] noncomputable def ec70722_1790_1_119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70722_1790_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70722_1790_1_63

@[reducible] noncomputable def ec70722_1790_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70722_1790_1_66

@[reducible] noncomputable def ec70722_1790_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) ec70722_1790_1_64

@[reducible] noncomputable def ec70722_1790_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec70722_1790_1_72

@[reducible] noncomputable def ec70722_1790_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_54

@[reducible] noncomputable def ec70722_1790_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_1790_1_78

@[reducible] noncomputable def ec70722_1790_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec70722_1790_1_57

@[reducible] noncomputable def ec70722_1790_1_132 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_1790_1_76 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_1790_1_76) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec70722_1790_1_76

@[reducible] noncomputable def ec70722_1790_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_1790_1_76

@[reducible] noncomputable def ec70722_1790_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_51

@[reducible] noncomputable def ec70722_1790_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec70722_1790_1_53

@[reducible] noncomputable def ec70722_1790_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_1790_1_87

@[reducible] noncomputable def ec70722_1790_1_155 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70722_1790_1_87

@[reducible] noncomputable def ec70722_1790_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_128

@[reducible] noncomputable def ec70722_1790_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70722_1790_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_1790_1_129

@[reducible] noncomputable def ec70722_1790_1_178 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec70722_1790_1_115 p)

@[reducible] noncomputable def ec70722_1790_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_134

@[reducible] noncomputable def ec70722_1790_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec70722_1790_1_131

@[reducible] noncomputable def ec70722_1790_1_188 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_1790_1_115 p)

@[reducible] noncomputable def ec70722_1790_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec70722_1790_1_136

@[reducible] noncomputable def ec70722_1790_1_192 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_1790_1_133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_1790_1_133

@[reducible] noncomputable def ec70722_1790_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec70722_1790_1_114

@[reducible] noncomputable def ec70722_1790_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_118

@[reducible] noncomputable def ec70722_1790_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_164

@[reducible] noncomputable def ec70722_1790_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7931071955075392))

@[reducible] noncomputable def ec70722_1790_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820648800))

@[reducible] noncomputable def ec70722_1790_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec70722_1790_1_229 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 129832144))

@[reducible] noncomputable def ec70722_1790_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec70722_1790_1_231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec70722_1790_1_234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec70722_1790_1_235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec70722_1790_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_181

@[reducible] noncomputable def ec70722_1790_1_241 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_27 σ) (ec70722_1790_1_106 p)

@[reducible] noncomputable def ec70722_1790_1_242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17549758354036))

@[reducible] noncomputable def ec70722_1790_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec70722_1790_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 572520))

@[reducible] noncomputable def ec70722_1790_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec70722_1790_1_34 ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec70722_1790_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec70722_1790_1_191

@[reducible] noncomputable def ec70722_1790_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_208

@[reducible] noncomputable def ec70722_1790_1_257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49992))

@[reducible] noncomputable def ec70722_1790_1_261 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec70722_1790_1_262 :
    Nat → Real → Real :=
  fun (ν : Nat) ↦ ec70722_1790_1_113 (ec70722_1790_1_43 ν)

@[reducible] noncomputable def ec70722_1790_1_269 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec70722_1790_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_255

@[reducible] noncomputable def ec70722_1790_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_215

@[reducible] noncomputable def ec70722_1790_1_293 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_1790_1_113 σ (ec70722_1790_1_58 p)

@[reducible] noncomputable def ec70722_1790_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec70722_1790_1_254

@[reducible] noncomputable def ec70722_1790_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_238

@[reducible] noncomputable def ec70722_1790_1_318 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_1790_1_76 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_1790_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_132 (ec70722_1790_1_115 p)

@[reducible] noncomputable def ec70722_1790_1_319 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_269 (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec70722_1790_1_326 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_293 p σ)

@[reducible] noncomputable def ec70722_1790_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_307

@[reducible] noncomputable def ec70722_1790_1_333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_291

@[reducible] noncomputable def ec70722_1790_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_282

@[reducible] noncomputable def ec70722_1790_1_346 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_334

@[reducible] noncomputable def ec70722_1790_1_347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_327

@[reducible] noncomputable def ec70722_1790_1_348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_333

@[reducible] noncomputable def ec70722_1790_1_360 :
    Real → Real :=
  fun (σ : Real) ↦ ec70722_1790_1_269 σ ec70722_1790_1_74

@[reducible] noncomputable def ec70722_1790_1_361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_347

@[reducible] noncomputable def ec70722_1790_1_362 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec70722_1790_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_346

@[reducible] noncomputable def ec70722_1790_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_348

@[reducible] noncomputable def ec70722_1790_1_369 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_319 p ec70722_1790_1_71

@[reducible] noncomputable def ec70722_1790_1_372 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_319 p ec70722_1790_1_61

@[reducible] noncomputable def ec70722_1790_1_374 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec70722_1790_1_375 :
    Real :=
  @OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc ec70722_1790_1_65)))

@[reducible] noncomputable def ec70722_1790_1_378 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_319 p ec70722_1790_1_74

@[reducible] noncomputable def ec70722_1790_1_380 :
    Real → Real :=
  fun (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_360 σ)

@[reducible] noncomputable def ec70722_1790_1_381 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec70722_1790_1_378 p)

@[reducible] noncomputable def ec70722_1790_1_383 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_1790_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_50 (ec70722_1790_1_46 p) ec70722_1790_1_244

@[reducible] noncomputable def ec70722_1790_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec70722_1790_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec70722_1790_1_24 ec70722_1790_1_40 ec70722_1790_1_231

@[reducible] noncomputable def ec70722_1790_1_386 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec70722_1790_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec70722_1790_1_33 ec70722_1790_1_48 ec70722_1790_1_261

@[reducible] noncomputable def ec70722_1790_1_389 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_1790_1_374

@[reducible] noncomputable def ec70722_1790_1_392 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_369 p)

@[reducible] noncomputable def ec70722_1790_1_395 :
    Real → Real :=
  fun (σ : Real) ↦ ec70722_1790_1_16 (ec70722_1790_1_360 σ)

@[reducible] noncomputable def ec70722_1790_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_365

@[reducible] noncomputable def ec70722_1790_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_364

@[reducible] noncomputable def ec70722_1790_1_398 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_378 p)

@[reducible] noncomputable def ec70722_1790_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_361

@[reducible] noncomputable def ec70722_1790_1_400 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_372 p)

@[reducible] noncomputable def ec70722_1790_1_403 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_381 p)

@[reducible] noncomputable def ec70722_1790_1_404 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_269 (ec70722_1790_1_68 p) ec70722_1790_1_74

@[reducible] noncomputable def ec70722_1790_1_405 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_16 (ec70722_1790_1_369 p)

@[reducible] noncomputable def ec70722_1790_1_406 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_392 p)

@[reducible] noncomputable def ec70722_1790_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_396

@[reducible] noncomputable def ec70722_1790_1_413 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec70722_1790_1_398 p)

@[reducible] noncomputable def ec70722_1790_1_418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_399

@[reducible] noncomputable def ec70722_1790_1_419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_397

@[reducible] noncomputable def ec70722_1790_1_420 :
    Real → Real :=
  fun (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_395 σ)

@[reducible] noncomputable def ec70722_1790_1_422 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @Int.cast Real Real.instIntCast (@OAI.NumberTheory.ABC.Effective.Fold.Pad.shift p t (@Option.some (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ℓ))

@[reducible] noncomputable def ec70722_1790_1_425 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_404 p)

@[reducible] noncomputable def ec70722_1790_1_426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec70722_1790_1_34 ec70722_1790_1_374 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec70722_1790_1_427 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_405 p)

@[reducible] noncomputable def ec70722_1790_1_428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_412

@[reducible] noncomputable def ec70722_1790_1_440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_419

@[reducible] noncomputable def ec70722_1790_1_442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_418

@[reducible] noncomputable def ec70722_1790_1_445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_428

@[reducible] noncomputable def ec70722_1790_1_447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_440

@[reducible] noncomputable def ec70722_1790_1_450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_442

@[reducible] noncomputable def ec70722_1790_1_455 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @abs Real Real.lattice Real.instAddGroup (ec70722_1790_1_422 p t ℓ)

@[reducible] noncomputable def ec70722_1790_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_450

@[reducible] noncomputable def ec70722_1790_1_462 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_106 p) (ec70722_1790_1_400 p)

@[reducible] noncomputable def ec70722_1790_1_463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_447

@[reducible] noncomputable def ec70722_1790_1_464 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_425 p) ec70722_1790_1_47

@[reducible] noncomputable def ec70722_1790_1_468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_445

@[reducible] noncomputable def ec70722_1790_1_469 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_455 p t ℓ)

@[reducible] noncomputable def ec70722_1790_1_470 :
    Nat → Real :=
  fun (m : Nat) ↦ ec70722_1790_1_113 ec70722_1790_1_362 (ec70722_1790_1_42 m)

@[reducible] noncomputable def ec70722_1790_1_472 :
    Nat → Real :=
  fun (m : Nat) ↦ ec70722_1790_1_108 ec70722_1790_1_374 (ec70722_1790_1_42 m)

@[reducible] noncomputable def ec70722_1790_1_475 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_1790_1_455 p t ℓ)

@[reducible] noncomputable def ec70722_1790_1_476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec70722_1790_1_72) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec70722_1790_1_72 ec70722_1790_1_44 ec70722_1790_1_386

@[reducible] noncomputable def ec70722_1790_1_477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_459

@[reducible] noncomputable def ec70722_1790_1_478 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_113 (ec70722_1790_1_58 p) (ec70722_1790_1_372 p)

@[reducible] noncomputable def ec70722_1790_1_479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_463

@[reducible] noncomputable def ec70722_1790_1_480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec70722_1790_1_57) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec70722_1790_1_57 ec70722_1790_1_45 ec70722_1790_1_385

@[reducible] noncomputable def ec70722_1790_1_481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_468

@[reducible] noncomputable def ec70722_1790_1_483 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_472 m)

@[reducible] noncomputable def ec70722_1790_1_489 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_470 m)

@[reducible] noncomputable def ec70722_1790_1_490 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_472 m)

@[reducible] noncomputable def ec70722_1790_1_491 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_478 p)

@[reducible] noncomputable def ec70722_1790_1_492 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_479

@[reducible] noncomputable def ec70722_1790_1_494 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_477

@[reducible] noncomputable def ec70722_1790_1_495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_481

@[reducible] noncomputable def ec70722_1790_1_498 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_1790_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_318 p (ec70722_1790_1_383 p)

@[reducible] noncomputable def ec70722_1790_1_499 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec70722_1790_1_3 (ec70722_1790_1_470 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec70722_1790_1_500 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_113 ec70722_1790_1_87 (ec70722_1790_1_405 p)

@[reducible] noncomputable def ec70722_1790_1_501 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70722_1790_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_1790_1_19) :=
  fun (m : Nat) ↦ ec70722_1790_1_56 (ec70722_1790_1_472 m)

@[reducible] noncomputable def ec70722_1790_1_503 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_31 ec70722_1790_1_374 ec70722_1790_1_217

@[reducible] noncomputable def ec70722_1790_1_504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_495

@[reducible] noncomputable def ec70722_1790_1_506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_492

@[reducible] noncomputable def ec70722_1790_1_507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_494

@[reducible] noncomputable def ec70722_1790_1_509 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_1790_1_19) :=
  ec70722_1790_1_56 ec70722_1790_1_374 ec70722_1790_1_253

@[reducible] noncomputable def ec70722_1790_1_512 :
    Real :=
  ec70722_1790_1_269 ec70722_1790_1_362 ec70722_1790_1_65

@[reducible] noncomputable def ec70722_1790_1_513 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70722_1790_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec70722_1790_1_29 ec70722_1790_1_389 ec70722_1790_1_230

@[reducible] noncomputable def ec70722_1790_1_514 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_506

@[reducible] noncomputable def ec70722_1790_1_515 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_32 ec70722_1790_1_389 ec70722_1790_1_242

@[reducible] noncomputable def ec70722_1790_1_516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec70722_1790_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec70722_1790_1_37 ec70722_1790_1_389 ec70722_1790_1_234

@[reducible] noncomputable def ec70722_1790_1_517 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_504

@[reducible] noncomputable def ec70722_1790_1_518 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) ec70722_1790_1_2) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) ec70722_1790_1_2 (ec70722_1790_1_398 p) ec70722_1790_1_257

@[reducible] noncomputable def ec70722_1790_1_520 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_36 ec70722_1790_1_389 ec70722_1790_1_229

@[reducible] noncomputable def ec70722_1790_1_521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70722_1790_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec70722_1790_1_18 ec70722_1790_1_389 ec70722_1790_1_235

@[reducible] noncomputable def ec70722_1790_1_522 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_500 p)

@[reducible] noncomputable def ec70722_1790_1_523 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec70722_1790_1_113 (ec70722_1790_1_470 m)

@[reducible] noncomputable def ec70722_1790_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_507

@[reducible] noncomputable def ec70722_1790_1_525 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec70722_1790_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) ec70722_1790_1_13 (ec70722_1790_1_398 p) ec70722_1790_1_246

@[reducible] noncomputable def ec70722_1790_1_526 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec70722_1790_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec70722_1790_1_10 ec70722_1790_1_389 ec70722_1790_1_222

@[reducible] noncomputable def ec70722_1790_1_527 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_1790_1_512

@[reducible] noncomputable def ec70722_1790_1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_517

@[reducible] noncomputable def ec70722_1790_1_532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_514

@[reducible] noncomputable def ec70722_1790_1_534 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_524

@[reducible] noncomputable def ec70722_1790_1_537 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476

@[reducible] noncomputable def ec70722_1790_1_541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_534

@[reducible] noncomputable def ec70722_1790_1_542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_531

@[reducible] noncomputable def ec70722_1790_1_543 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ ec70722_1790_1_523 m (ec70722_1790_1_43 ν)

@[reducible] noncomputable def ec70722_1790_1_545 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_532

@[reducible] noncomputable def ec70722_1790_1_551 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_1790_1_78 ec70722_1790_1_509

@[reducible] noncomputable def ec70722_1790_1_553 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_192 (ec70722_1790_1_498 p)

@[reducible] noncomputable def ec70722_1790_1_554 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_545

@[reducible] noncomputable def ec70722_1790_1_555 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_543 m ν)

@[reducible] noncomputable def ec70722_1790_1_556 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_541

@[reducible] noncomputable def ec70722_1790_1_560 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_542

@[reducible] noncomputable def ec70722_1790_1_562 :
    Nat → Real :=
  fun (m : Nat) ↦ ec70722_1790_1_523 m ec70722_1790_1_87

@[reducible] noncomputable def ec70722_1790_1_565 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70722_1790_1_73 ec70722_1790_1_516

@[reducible] noncomputable def ec70722_1790_1_569 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70722_1790_1_30) :=
  fun (m : Nat) ↦ ec70722_1790_1_59 (ec70722_1790_1_42 m) (ec70722_1790_1_499 m)

@[reducible] noncomputable def ec70722_1790_1_570 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec70722_1790_1_131) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec70722_1790_1_131 ec70722_1790_1_44 ec70722_1790_1_480

@[reducible] noncomputable def ec70722_1790_1_575 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_560

@[reducible] noncomputable def ec70722_1790_1_576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_554

@[reducible] noncomputable def ec70722_1790_1_577 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_556

@[reducible] noncomputable def ec70722_1790_1_580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_575

@[reducible] noncomputable def ec70722_1790_1_581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_577

@[reducible] noncomputable def ec70722_1790_1_582 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_576

@[reducible] noncomputable def ec70722_1790_1_583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70722_1790_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec70722_1790_1_66 ec70722_1790_1_40 ec70722_1790_1_513

@[reducible] noncomputable def ec70722_1790_1_584 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) ec70722_1790_1_64) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) ec70722_1790_1_64 (ec70722_1790_1_46 p) (ec70722_1790_1_518 p)

@[reducible] noncomputable def ec70722_1790_1_586 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec70722_1790_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec70722_1790_1_55 ec70722_1790_1_48 ec70722_1790_1_521

@[reducible] noncomputable def ec70722_1790_1_587 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_113 ec70722_1790_1_375 (ec70722_1790_1_404 p)

@[reducible] noncomputable def ec70722_1790_1_588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_582

@[reducible] noncomputable def ec70722_1790_1_592 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_581

@[reducible] noncomputable def ec70722_1790_1_593 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_580

@[reducible] noncomputable def ec70722_1790_1_594 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_587 p)

@[reducible] noncomputable def ec70722_1790_1_595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_588

@[reducible] noncomputable def ec70722_1790_1_596 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec70722_1790_1_119 (ec70722_1790_1_569 m)

@[reducible] noncomputable def ec70722_1790_1_599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_592

@[reducible] noncomputable def ec70722_1790_1_600 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_593

@[reducible] noncomputable def ec70722_1790_1_605 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec70722_1790_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) ec70722_1790_1_69 ec70722_1790_1_150 (ec70722_1790_1_525 p)

@[reducible] noncomputable def ec70722_1790_1_607 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec70722_1790_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec70722_1790_1_22 ec70722_1790_1_512 ec70722_1790_1_228

@[reducible] noncomputable def ec70722_1790_1_608 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_600

@[reducible] noncomputable def ec70722_1790_1_609 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_599

@[reducible] noncomputable def ec70722_1790_1_610 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_595

@[reducible] noncomputable def ec70722_1790_1_612 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_1790_1_7) :=
  ec70722_1790_1_50 ec70722_1790_1_527 ec70722_1790_1_244

@[reducible] noncomputable def ec70722_1790_1_614 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_608

@[reducible] noncomputable def ec70722_1790_1_616 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570

@[reducible] noncomputable def ec70722_1790_1_619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_609

@[reducible] noncomputable def ec70722_1790_1_620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_610

@[reducible] noncomputable def ec70722_1790_1_628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_619

@[reducible] noncomputable def ec70722_1790_1_632 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p)

@[reducible] noncomputable def ec70722_1790_1_635 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_614

@[reducible] noncomputable def ec70722_1790_1_638 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586

@[reducible] noncomputable def ec70722_1790_1_640 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_620

@[reducible] noncomputable def ec70722_1790_1_642 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583

@[reducible] noncomputable def ec70722_1790_1_654 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_1790_1_19) :=
  fun (m : Nat) ↦ ec70722_1790_1_501 m ec70722_1790_1_426

@[reducible] noncomputable def ec70722_1790_1_655 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_628

@[reducible] noncomputable def ec70722_1790_1_658 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_635

@[reducible] noncomputable def ec70722_1790_1_659 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607

@[reducible] noncomputable def ec70722_1790_1_661 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_483 m (ec70722_1790_1_455 p t ℓ)

@[reducible] noncomputable def ec70722_1790_1_663 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_640

@[reducible] noncomputable def ec70722_1790_1_664 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_658

@[reducible] noncomputable def ec70722_1790_1_665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_663

@[reducible] noncomputable def ec70722_1790_1_666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_655

@[reducible] noncomputable def ec70722_1790_1_668 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_666

@[reducible] noncomputable def ec70722_1790_1_669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_664

@[reducible] noncomputable def ec70722_1790_1_670 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_665

@[reducible] noncomputable def ec70722_1790_1_671 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_51 ec70722_1790_1_389 ec70722_1790_1_503

@[reducible] noncomputable def ec70722_1790_1_673 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_670

@[reducible] noncomputable def ec70722_1790_1_674 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_1790_1_76) :=
  ec70722_1790_1_132 ec70722_1790_1_45 ec70722_1790_1_612

@[reducible] noncomputable def ec70722_1790_1_675 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_669

@[reducible] noncomputable def ec70722_1790_1_676 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_108 (ec70722_1790_1_472 m) (ec70722_1790_1_455 p t ℓ)

@[reducible] noncomputable def ec70722_1790_1_677 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_668

@[reducible] noncomputable def ec70722_1790_1_681 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ Real.log (ec70722_1790_1_676 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_684 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_676 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_688 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_677

@[reducible] noncomputable def ec70722_1790_1_691 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec70722_1790_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_318 p ec70722_1790_1_612

@[reducible] noncomputable def ec70722_1790_1_692 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_684 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_702 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_688

@[reducible] noncomputable def ec70722_1790_1_704 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec70722_1790_1_676 p m t ℓ) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec70722_1790_1_705 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_1790_1_78) :=
  fun (m : Nat) ↦ ec70722_1790_1_110 (ec70722_1790_1_42 m) (ec70722_1790_1_654 m)

@[reducible] noncomputable def ec70722_1790_1_706 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_34 (ec70722_1790_1_676 p m t ℓ) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec70722_1790_1_707 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_702

@[reducible] noncomputable def ec70722_1790_1_716 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70722_1790_1_692 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_730 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_707

@[reducible] noncomputable def ec70722_1790_1_735 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_594 p) (ec70722_1790_1_420 σ)

@[reducible] noncomputable def ec70722_1790_1_738 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec70722_1790_1_192 ec70722_1790_1_674

@[reducible] noncomputable def ec70722_1790_1_739 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_113 (ec70722_1790_1_684 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_748 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_1790_1_113 (ec70722_1790_1_587 p) (ec70722_1790_1_395 σ)

@[reducible] noncomputable def ec70722_1790_1_749 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_684 p m t ℓ) ec70722_1790_1_155

@[reducible] noncomputable def ec70722_1790_1_757 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_192 (ec70722_1790_1_691 p)

@[reducible] noncomputable def ec70722_1790_1_765 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_748 p σ)

@[reducible] noncomputable def ec70722_1790_1_768 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_262 ν (ec70722_1790_1_684 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_778 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec70722_1790_1_166 (ec70722_1790_1_705 m)

@[reducible] noncomputable def ec70722_1790_1_783 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_739 p m t ℓ ec70722_1790_1_87

@[reducible] noncomputable def ec70722_1790_1_794 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_54 ec70722_1790_1_527 ec70722_1790_1_520

@[reducible] noncomputable def ec70722_1790_1_795 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_62 ec70722_1790_1_527 ec70722_1790_1_515

@[reducible] noncomputable def ec70722_1790_1_796 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec70722_1790_1_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) ec70722_1790_1_114 ec70722_1790_1_389 (ec70722_1790_1_605 p)

@[reducible] noncomputable def ec70722_1790_1_805 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_113 (ec70722_1790_1_768 p m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_821 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_805 p m ν t ℓ (ec70722_1790_1_42 m)

@[reducible] noncomputable def ec70722_1790_1_832 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_262 ν (ec70722_1790_1_783 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_836 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec70722_1790_1_821 p m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_843 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p)

@[reducible] noncomputable def ec70722_1790_1_886 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_1790_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_501 m (ec70722_1790_1_706 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_889 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_1790_1_12) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec70722_1790_1_12 (ec70722_1790_1_472 m) (ec70722_1790_1_704 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_907 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_134) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_134 ec70722_1790_1_527 ec70722_1790_1_671

@[reducible] noncomputable def ec70722_1790_1_911 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec70722_1790_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec70722_1790_1_53 (ec70722_1790_1_684 p m t ℓ) ec70722_1790_1_526

@[reducible] noncomputable def ec70722_1790_1_923 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_555 m ν) (ec70722_1790_1_692 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_926 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_113 (ec70722_1790_1_543 m ν) (ec70722_1790_1_681 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_938 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_926 p m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_941 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_739 p m t ℓ (ec70722_1790_1_562 m)

@[reducible] noncomputable def ec70722_1790_1_948 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_3 (ec70722_1790_1_926 p m ν t ℓ) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec70722_1790_1_993 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_118 (ec70722_1790_1_522 p) ec70722_1790_1_795

@[reducible] noncomputable def ec70722_1790_1_994 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_262 ν (ec70722_1790_1_941 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_995 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_128 (ec70722_1790_1_522 p) ec70722_1790_1_794

@[reducible] noncomputable def ec70722_1790_1_1022 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_1790_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec70722_1790_1_52 (ec70722_1790_1_455 p t ℓ) (ec70722_1790_1_889 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1023 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70722_1790_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_110 (ec70722_1790_1_455 p t ℓ) (ec70722_1790_1_886 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1029 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_208) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_208 ec70722_1790_1_45 (ec70722_1790_1_993 p)

@[reducible] noncomputable def ec70722_1790_1_1031 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_164 ec70722_1790_1_45 (ec70722_1790_1_995 p)

@[reducible] noncomputable def ec70722_1790_1_1042 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70722_1790_1_107 (ec70722_1790_1_1022 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1046 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_166 (ec70722_1790_1_1023 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1053 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec70722_1790_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec70722_1790_1_136 (ec70722_1790_1_469 p t ℓ) (ec70722_1790_1_911 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1060 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_181) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_181 (ec70722_1790_1_490 m) ec70722_1790_1_907

@[reducible] noncomputable def ec70722_1790_1_1067 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_255) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_255 ec70722_1790_1_44 (ec70722_1790_1_1029 p)

@[reducible] noncomputable def ec70722_1790_1_1069 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_215 ec70722_1790_1_44 (ec70722_1790_1_1031 p)

@[reducible] noncomputable def ec70722_1790_1_1084 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_238) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_238 (ec70722_1790_1_42 m) (ec70722_1790_1_1060 m)

@[reducible] noncomputable def ec70722_1790_1_1095 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec70722_1790_1_191) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec70722_1790_1_191 (ec70722_1790_1_403 p) (ec70722_1790_1_1053 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1098 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_307) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_307 ec70722_1790_1_45 (ec70722_1790_1_1084 m)

@[reducible] noncomputable def ec70722_1790_1_1160 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70722_1790_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_59 (ec70722_1790_1_821 p m ν t ℓ) (ec70722_1790_1_948 p m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1161 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec70722_1790_1_254) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) ec70722_1790_1_254 (ec70722_1790_1_378 p) (ec70722_1790_1_1095 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1177 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_119 (ec70722_1790_1_1160 p m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1193 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1216 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_327) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_327 (ec70722_1790_1_455 p t ℓ) (ec70722_1790_1_1098 m)

@[reducible] noncomputable def ec70722_1790_1_1239 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_282) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_282 (ec70722_1790_1_765 p σ) (ec70722_1790_1_1067 p)

@[reducible] noncomputable def ec70722_1790_1_1242 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_291) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_291 (ec70722_1790_1_765 p σ) (ec70722_1790_1_1069 p)

@[reducible] noncomputable def ec70722_1790_1_1244 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_347) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_347 ec70722_1790_1_44 (ec70722_1790_1_1216 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1296 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_334) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_334 (ec70722_1790_1_594 p) (ec70722_1790_1_1239 p σ)

@[reducible] noncomputable def ec70722_1790_1_1297 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_333) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_333 (ec70722_1790_1_594 p) (ec70722_1790_1_1242 p σ)

@[reducible] noncomputable def ec70722_1790_1_1316 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_361) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_361 (ec70722_1790_1_765 p σ) (ec70722_1790_1_1244 p m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1321 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_346) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_346 (ec70722_1790_1_420 σ) (ec70722_1790_1_1296 p σ)

@[reducible] noncomputable def ec70722_1790_1_1323 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_348) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_348 (ec70722_1790_1_420 σ) (ec70722_1790_1_1297 p σ)

@[reducible] noncomputable def ec70722_1790_1_1337 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_365) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_365 (ec70722_1790_1_326 p σ) (ec70722_1790_1_1323 p σ)

@[reducible] noncomputable def ec70722_1790_1_1338 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_364) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_364 (ec70722_1790_1_326 p σ) (ec70722_1790_1_1321 p σ)

@[reducible] noncomputable def ec70722_1790_1_1351 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_396) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_396 (ec70722_1790_1_27 σ) (ec70722_1790_1_1337 p σ)

@[reducible] noncomputable def ec70722_1790_1_1352 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_397 (ec70722_1790_1_27 σ) (ec70722_1790_1_1338 p σ)

@[reducible] noncomputable def ec70722_1790_1_1353 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_399) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_399 (ec70722_1790_1_594 p) (ec70722_1790_1_1316 p σ m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1365 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_419) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_419 (ec70722_1790_1_106 p) (ec70722_1790_1_1352 p σ)

@[reducible] noncomputable def ec70722_1790_1_1366 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_412) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_412 (ec70722_1790_1_106 p) (ec70722_1790_1_1351 p σ)

@[reducible] noncomputable def ec70722_1790_1_1371 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_418) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_418 (ec70722_1790_1_420 σ) (ec70722_1790_1_1353 p σ m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1374 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_440) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_440 (ec70722_1790_1_491 p) (ec70722_1790_1_1365 p σ)

@[reducible] noncomputable def ec70722_1790_1_1375 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_428) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_428 (ec70722_1790_1_491 p) (ec70722_1790_1_1366 p σ)

@[reducible] noncomputable def ec70722_1790_1_1376 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_442) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_442 (ec70722_1790_1_326 p σ) (ec70722_1790_1_1371 p σ m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1382 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_450) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_450 (ec70722_1790_1_27 σ) (ec70722_1790_1_1376 p σ m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1389 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_447) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_447 (ec70722_1790_1_400 p) (ec70722_1790_1_1374 p σ)

@[reducible] noncomputable def ec70722_1790_1_1390 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_445) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_445 (ec70722_1790_1_400 p) (ec70722_1790_1_1375 p σ)

@[reducible] noncomputable def ec70722_1790_1_1393 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_459) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_459 (ec70722_1790_1_106 p) (ec70722_1790_1_1382 p σ m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1405 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_477) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_477 (ec70722_1790_1_491 p) (ec70722_1790_1_1393 p σ m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1406 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_463) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_463 (ec70722_1790_1_684 p m t ℓ) (ec70722_1790_1_1389 p σ)

@[reducible] noncomputable def ec70722_1790_1_1413 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_494) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_494 (ec70722_1790_1_400 p) (ec70722_1790_1_1405 p σ m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1414 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_468) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_468 (ec70722_1790_1_938 p m ν t ℓ) (ec70722_1790_1_1390 p σ)

@[reducible] noncomputable def ec70722_1790_1_1416 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_481) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_481 (ec70722_1790_1_555 m ν) (ec70722_1790_1_1414 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1418 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_479 (ec70722_1790_1_938 p m ν t ℓ) (ec70722_1790_1_1406 p σ m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1419 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_507) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_507 (ec70722_1790_1_676 p m t ℓ) (ec70722_1790_1_1413 p σ m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1424 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_492) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_492 (ec70722_1790_1_555 m ν) (ec70722_1790_1_1418 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1425 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_495) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_495 (ec70722_1790_1_692 p m t ℓ) (ec70722_1790_1_1416 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1427 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_524) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_524 (ec70722_1790_1_684 p m t ℓ) (ec70722_1790_1_1419 p σ m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1430 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_504) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_504 (ec70722_1790_1_427 p) (ec70722_1790_1_1425 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1433 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_506) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_506 (ec70722_1790_1_692 p m t ℓ) (ec70722_1790_1_1424 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1434 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_517) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_517 (ec70722_1790_1_392 p) (ec70722_1790_1_1430 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1442 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_514) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_514 (ec70722_1790_1_427 p) (ec70722_1790_1_1433 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1443 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_531) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_531 (ec70722_1790_1_380 σ) (ec70722_1790_1_1434 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1444 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_534) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_534 (ec70722_1790_1_938 p m ν t ℓ) (ec70722_1790_1_1427 p σ m t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1447 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_532) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_532 (ec70722_1790_1_392 p) (ec70722_1790_1_1442 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1448 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_542) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_542 (ec70722_1790_1_425 p) (ec70722_1790_1_1443 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1450 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_541) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_541 (ec70722_1790_1_555 m ν) (ec70722_1790_1_1444 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1453 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_545) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_545 (ec70722_1790_1_380 σ) (ec70722_1790_1_1447 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1454 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_560) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_560 ec70722_1790_1_47 (ec70722_1790_1_1448 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1456 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_554) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_554 (ec70722_1790_1_425 p) (ec70722_1790_1_1453 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1457 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_575) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_575 (ec70722_1790_1_398 p) (ec70722_1790_1_1454 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1458 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_556) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_556 (ec70722_1790_1_692 p m t ℓ) (ec70722_1790_1_1450 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1460 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_576) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_576 ec70722_1790_1_47 (ec70722_1790_1_1456 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1461 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_580) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_580 (ec70722_1790_1_46 p) (ec70722_1790_1_1457 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1463 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_577) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_577 (ec70722_1790_1_380 σ) (ec70722_1790_1_1458 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1464 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_582) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_582 (ec70722_1790_1_46 p) (ec70722_1790_1_1460 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1465 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_593) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_593 (ec70722_1790_1_489 m) (ec70722_1790_1_1461 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1468 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_581) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_581 (ec70722_1790_1_425 p) (ec70722_1790_1_1463 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1470 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_588) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_588 (ec70722_1790_1_489 m) (ec70722_1790_1_1464 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1471 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_600) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_600 (ec70722_1790_1_100 ν) (ec70722_1790_1_1465 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1473 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_592) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_592 ec70722_1790_1_47 (ec70722_1790_1_1468 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1474 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_595) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_595 (ec70722_1790_1_100 ν) (ec70722_1790_1_1470 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1475 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_608) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_608 (ec70722_1790_1_115 p) (ec70722_1790_1_1471 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1476 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_599) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_599 (ec70722_1790_1_46 p) (ec70722_1790_1_1473 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1477 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_610) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_610 (ec70722_1790_1_115 p) (ec70722_1790_1_1474 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1478 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_614) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_614 ec70722_1790_1_40 (ec70722_1790_1_1475 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1480 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_609) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_609 (ec70722_1790_1_470 m) (ec70722_1790_1_1476 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1481 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_620) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_620 ec70722_1790_1_40 (ec70722_1790_1_1477 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1486 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_635) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_635 ec70722_1790_1_39 (ec70722_1790_1_1478 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1488 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_640) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_640 ec70722_1790_1_39 (ec70722_1790_1_1481 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1489 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_619) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_619 (ec70722_1790_1_489 m) (ec70722_1790_1_1480 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1490 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_658) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_658 (ec70722_1790_1_98 m) (ec70722_1790_1_1486 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1491 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_663) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_663 (ec70722_1790_1_98 m) (ec70722_1790_1_1488 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1492 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_628) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_628 (ec70722_1790_1_100 ν) (ec70722_1790_1_1489 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1494 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_664) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_664 ec70722_1790_1_41 (ec70722_1790_1_1490 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1497 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_665 ec70722_1790_1_41 (ec70722_1790_1_1491 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1498 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) ec70722_1790_1_669) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) ec70722_1790_1_669 ec70722_1790_1_48 (ec70722_1790_1_1494 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1499 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_655) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_655 (ec70722_1790_1_472 m) (ec70722_1790_1_1492 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1500 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) ec70722_1790_1_670) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) ec70722_1790_1_670 ec70722_1790_1_48 (ec70722_1790_1_1497 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1503 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1517 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_666) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_666 (ec70722_1790_1_115 p) (ec70722_1790_1_1499 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1521 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1535 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_668) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_668 ec70722_1790_1_40 (ec70722_1790_1_1517 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1544 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_677) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_677 ec70722_1790_1_39 (ec70722_1790_1_1535 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1547 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_688) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_688 (ec70722_1790_1_98 m) (ec70722_1790_1_1544 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1549 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_702) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_702 ec70722_1790_1_41 (ec70722_1790_1_1547 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1550 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) ec70722_1790_1_707) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) ec70722_1790_1_707 ec70722_1790_1_48 (ec70722_1790_1_1549 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_1556 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)

@[reducible] noncomputable def ec70722_1790_1_2496 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_1790_1_748 p σ

@[reducible] noncomputable def ec70722_1790_1_2500 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_1790_1_293 p σ

@[reducible] noncomputable def ec70722_1790_1_2501 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_475 p t ℓ

@[reducible] noncomputable def ec70722_1790_1_2502 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_455 p t ℓ

@[reducible] noncomputable def ec70722_1790_1_2503 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_469 p t ℓ

@[reducible] noncomputable def ec70722_1790_1_2506 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_941 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2511 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_783 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2515 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_1790_1_12) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_889 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2519 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_684 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2520 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_704 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2521 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec70722_1790_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_911 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2522 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_676 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2524 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1042 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2525 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_926 p m ν t ℓ

@[reducible] noncomputable def ec70722_1790_1_2528 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_994 p m ν t ℓ

@[reducible] noncomputable def ec70722_1790_1_2530 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_836 p m ν t ℓ

@[reducible] noncomputable def ec70722_1790_1_2532 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_948 p m ν t ℓ

@[reducible] noncomputable def ec70722_1790_1_2533 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_832 p m ν t ℓ

@[reducible] noncomputable def ec70722_1790_1_2534 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1177 p m ν t ℓ

@[reducible] noncomputable def ec70722_1790_1_2535 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_768 p m ν t ℓ

@[reducible] noncomputable def ec70722_1790_1_2536 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_821 p m ν t ℓ

@[reducible] noncomputable def ec70722_1790_1_2563 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2503 p t ℓ

@[reducible] noncomputable def ec70722_1790_1_2568 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) ec70722_1790_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2521 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2570 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2519 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2574 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2502 p t ℓ

@[reducible] noncomputable def ec70722_1790_1_2575 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2522 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2576 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2524 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2577 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2520 p m t ℓ

@[reducible] noncomputable def ec70722_1790_1_2579 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Int → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70722_1790_1_12) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2515 p m t ℓ

/-- Representatives of masks at one node. -/
def node (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) (j : _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (i : p.Label) :
    G p.s ℤ :=
  rep g i * simple k (shift t i + j.1.val)

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_BoxWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Efficient words for larger masks

Construct each mask as a product of short elementary moves. There
are two components:

* A unitriangular element is a product of one transvection per root,
  with parameter the corresponding entry, by taking rows in
  descending order.
* A transvection at a root of height `w` with parameter in
  `[0, M^w]` can be written as a word of length `8^w` (we allow
  padding) in simple-root transvections with parameter in
  `[-M, M]`. Here we recurse directly using the base-`M` quotient
  and remainder. Write the parameter as `q*M + 1*r`, and realize the
  two products as two commutators. We do not optimize the word length.

We use powers of sets for word length control.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open scoped Pointwise
open Decoder OAI.LinearAlgebra

variable {s : ℕ}

/-- Simple-root letters of size at most `M`. -/
def letters (s M : ℕ) : Set (G s ℤ) :=
  {z | ∃ (i : Fin s) (t : ℤ), t.natAbs ≤ M ∧ z = simple i t}

end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_IntegralWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open OAI.LinearAlgebra
open BoxAux

/-- Alphabet of elementary moves used in the repair. -/
@[expose] def alphabet (s ℓ : ℕ) (W : ℝ) : Set (G s ℤ) :=
  {g | ∃ (i : Fin s) (t : ℤ), |(t : ℝ)| ≤ exp W ∧ (ℓ : ℤ) ∣ t ∧ g = simple i t}

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_Network
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

noncomputable section

variable (p : Params)

/-- Two stages of transports compatible modulo auxiliary primes. -/
structure Network (P : PacketSys (G p.s ℤ)) (y : p.Label → Fin p.σ.n → ℤ) where
  start : ℝ
  hub : ℝ
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  size : log (Fintype.card D) ≤ p.H ^ 3
  size_minus : log (Fintype.card (Box p.s start)) ≤ p.σ.B
  size_plus : log (Fintype.card (Box p.s hub)) ≤ p.σ.cmask * p.σ.B
  minus : D → Box p.s start
  plus : D → Box p.s hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  via : Matrix D D ℤ
  leg : p.Label → Fin p.σ.n → Matrix D D ℤ
  via_good (i : p.Label) :
    Good P (fun x => (minus x).val) (fun x => (plus x).val)
      via (p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.lam * p.σ.B))
  leg_good (i j) :
    Good P (fun x => (plus x).val) (fun x => (plus x).val * central p.s (y i j))
      (leg i j) (p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.kappa * p.σ.B))
  leg_cong (ℓ : p.primes) (j) : red ℓ (leg (some ℓ) j) = red ℓ (leg none j)

attribute [instance] Network.fin Network.dec Network.nonempty

end

/-- Folding proposition, rational rank-two variant. -/
def SimultaneousTransport : Prop :=
  ∀ (p : Params) (P : PacketSys (G p.s ℤ)) (y : p.Label → Fin p.σ.n → ℤ),
    P.Strong p.σ.a p.q →
    (∀ j, |(y none j : ℝ)| ≤ exp (3 * p.H / p.k)) →
    (∀ ℓ j, |(y (some ℓ) j : ℝ)| ≤ exp (p.X ^ 6)) →
    (∀ (ℓ : p.primes) j, (ℓ.val : ℤ) ^ p.s ∣ y none j - y (some ℓ) j) →
    Nonempty (Network p P y)

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_PaddedPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From a folded path to a transport on the pad

Match each block of pads to its right translate by a small mask.
A repair modulo `ℓ^s` connects this translate to the encoded list.
Centrality lets us use the same match at the other end of the path,
after repairing the small translation for `ℓ`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
    (b : Pad p P L)

/-- Connector budgets. -/
def connectorCost (p : Params) : p.Label → ℝ :=
  labelCost 0 (p.q * p.X ^ 200)

/-- Each connector combines the leakage from a match and an amendment. -/
def connectorLeak (p : Params) : ℝ :=
  1 / p.X ^ 50 + 1 / p.X ^ 50

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_MvPolynomial_Norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

/-- Weight of a monomial at a nonnegative polyradius. -/
def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity

@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]

@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]

lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)

end Radius

/-- Triangle inequality for any subadditive function. -/
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f

section Weighted

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)

namespace L1Aux

-- Construct additive seminorm first; multiplicativity bound by expanding both factors.
def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)

lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]

lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul_monomial, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)

end L1Aux

/-- Weighted ℓ¹ seminorm on polynomials. -/
def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r

lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl

lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)

lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p

@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..

@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]

@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..

@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]

end Weighted

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

scoped instance instSeminormedCommRingMvPolynomial_solutions [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))

end OAI.NumberTheory.Transcendence.MvPolynomialNorm

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

variable {σ R : Type*} [SeminormedCommRing R]

lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_MvPolynomial_Support
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracking monomials under polynomial substitution

`MvPolynomial.mem_support_bind₁_rel`: Any output monomial lifts to an input monomial to which
it is related, for any relation respecting addition and relating each variable to each
monomial in its image. `mem_support_bind₁_le` and `mem_support_bind₁_eq` specialize to weights.
-/

section

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Add one variable at a time. -/
@[elab_as_elim]
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

end MvPolynomial
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_MvPolynomial_Sum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting variables into two blocks

API for `MvPolynomial.sumAlgEquiv`: coefficient and degree formulas;
compatibility with change of coefficients, substitution and ℓ¹-(semi)norms.
-/

section
noncomputable section

open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ τ : Type*}

namespace Finsupp

@[elab_as_elim]
lemma induction_sumElim {γ : Type*} [Zero γ] {motive : (σ ⊕ τ →₀ γ) → Prop}
    (d : σ ⊕ τ →₀ γ) (sumElim : ∀ a b, motive (sumElim a b)) : motive d := by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..

@[simp]
lemma degree_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)

end Finsupp

namespace MvPolynomial

variable {R S : Type*}

section

variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))

lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a, b)

lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b, a)

lemma eval₂Hom_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h =>
    rw [map_mul, map_mul, map_mul, h]
    cases i <;> simp

lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]

lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add, h, g]
  | mul_X _ i h => cases i <;> simp [h]

end

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_WeightsCoeffL
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taking coefficients in one block

Here `coeffL m` extracts a coefficient in the *left* variable block in `σ ⊕ τ`.
It lowers the weighted degree by the weight of the extracted monomial.

For sums reconstructing the polynomial we take as index set
`(sumAlgEquiv R σ τ f).support`. Equivalently, the set of
`m` such that `coeffL m f ≠ 0`.

The last section collects substitution and naturality formulas.
-/

section
noncomputable section

variable {σ τ υ R S : Type*}

namespace OAI.NumberTheory.ABC.Witt

open Finsupp in
theorem weight_sumElim {M : Type*} [AddCommMonoid M]
    (w : σ → M) (v : τ → M) (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    weight (Sum.elim w v) (m.sumElim n) = weight w m + weight v n := by
  rw [weight_apply, sum_sumElim]
  rfl

open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m : σ →₀ ℕ) (n : τ →₀ ℕ) (f g : MvPolynomial (σ ⊕ τ) R)

@[simp] theorem coeff_coeffL :
    (coeffL m f).coeff n = f.coeff (m.sumElim n) :=
  coeff_coeff_sumAlgEquiv m n f

theorem mem_support_coeffL :
    n ∈ (coeffL m f).support ↔ m.sumElim n ∈ f.support :=
  mem_support_coeff_sumAlgEquiv m n f

variable {m n f g}

/-! ## Degree bounds -/

variable {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}

theorem Deg.coeffL (hf : Deg (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Deg v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [le_sub_iff_add_le', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

theorem Homog.coeffL (hf : Homog (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Homog v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [eq_sub_iff_add_eq', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

/-! ## Naturality -/

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Vanishing_Extract
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A coefficient-extraction transform

We use the same transform twice in the proof of `TargetLemma`: once to take
a coefficient after scaling by a formal variable, and once for invariant
differentiation with a scale factor. We develop basic formulas here,
including compatibility with linear change (`pull_extract`),
dehomogenization (`exists_slice`) and evaluation (`waeval_scaledDiff`).

The first use avoids enlarging the field to get a nonzero restriction.
A nonzero f remains nonzero under the substitution (Unitriangular,U): specialize
to U = Y, T = X/Y over the fraction field. So for some monomial n the
slice `[U^n] f(UX,UY)` is nonzero on the chart (T,1).
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

variable {p s : ℕ} [Fact p.Prime] {σ ι τ R : Type*} [CommRing R]
variable (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R))
variable (m : σ →₀ ℕ) (f : WP ι s R)

/-- Extract coefficient m in f(uX + δ). -/
def extract : WP ι s R :=
  coeffL m (waeval (fun i => W.map (rename Sum.inl) u * W.map (rename Sum.inr) (wx i) +
    W.map (rename Sum.inl) (δ i)) f)

/-! ## Scaling and dehomogenization -/

/-! ## Scaling and differentiation -/

end OAI.NumberTheory.ABC.Vanishing
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Vanishing_Shear
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A coefficient identity for monomial substitution

Multiplying each indeterminate by a power of one fixed indeterminate
is injective on monomials. We'll use this in the proof of the stability
lemma for divisibility-after-power-substitution.
-/

section

namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial

noncomputable section

namespace Shear

variable {σ R : Type*} [CommSemiring R] (b : σ) (r : σ → ℕ)

/-- How the substitution changes a monomial. -/
def move (m : σ →₀ ℕ) : σ →₀ ℕ :=
  m + Finsupp.single b (Finsupp.weight r m)

/-- Shear multiplies each variable `X i` by `X b ^ r i`. -/
def send : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X b ^ r i * X i

@[simp] lemma send_X (i : σ) : send b r (X i : MvPolynomial σ R) = X b ^ r i * X i :=
  aeval_X _ _

end Shear
end
end OAI.NumberTheory.ABC.Vanishing
end
end

section
-- module Solutions.OAIQ842AE.ABC_Vanishing_Statement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous vanishing in Witt coordinates: stability and targets

§§3.2 and 3.4 of “Witt jets, the abc conjecture, and uniform heights on marked curves”.

* `StabilityLemma` is the loss estimate for divisibility under translation.
* `TargetLemma` is the form of `wit:target` needed in §4. Together with
  `StabilityLemma`, it gives simultaneous vanishing on power jets and
  nonvanishing at almost any desired target.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Filter

/-- Translation of a power, expressed via a weight on substituted variables.

For example take independent Witt variables `G`, `Z`, `Δ`, `Y` and weight charging only
* 1 for the base of `G`,
* `e*s*p^j` for slot `j` of `Δ`.

Then `Low w b` on the result says that through Δ-weight `d`, divisibility in the base of G has
order ≥ `b - e*s*d`. We use `e*s` instead of `e+s-1`, which suffices. -/
def StabilityLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {R σ : Type} [CommRing R] [CharP R p]
    {w : σ → ℝ}, (∀ i, 0 ≤ w i) →
    ∀ {e : ℕ}, 0 < e → e < p →
    ∀ {b : ℝ} {f : WP (Fin 2) s R}, Low xBase b (powX p e f) →
    ∀ {G Z Δ Y : W p s (MvPolynomial σ R)}, Low w 1 (W.base G) → WLow w (e*s) Δ →
    Low w b (waeval ![G^e * Z + Δ, Y] f)

section
variable {s : ℕ} [NeZero s] {R ι : Type*} [CommRing R]

/-- Directional properties of the target polynomial, stated *after* pullback to that
direction's coordinate system. Compared to `Strong`, the allowances have loosened
to pay for differentiation (and we keep only exponents `e<p`).

Given the second condition, stability gives the order
`((e-1)/2 - 2*ε*e)*D` through Δ-weight `ε*D/(2*s)`. -/
def DirGood (p : ℕ) [Fact p.Prime] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε) * D) f ∧ ∀ e : ℕ, 0 < e → e < p →
    Low xBase ((((e : ℝ) - 1)/2 - (3/2) * ε * e) * D) (powX p e f)

/-- Overall degree and directional properties of target polynomial. -/
def TargetGood {p : ℕ} [Fact p.Prime] (ε D : ℝ)
    (c : ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) : Prop :=
  Deg (wt p) D f ∧ ∀ i, DirGood p ε D (pull (c i) f)
end

end OAI.NumberTheory.ABC.Vanishing
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Vanishing_Stability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Divisibility under translation

Here we prove `wit:stability` from §3.2 of “Witt jets, the abc conjecture, and
uniform heights on marked curves”. The result is `Stability.translation`,
over any coefficient ring of characteristic p, with a convenient
specialization `stability` (see `Statement`).

Assume `f(G^e,Y)` has order ≥ b in the base slot G₀.

* Then so does `f(G^e Z,Y)` with a new Witt variable Z. Rather than argue
  by density, substitute Z ← [Z₀]^e · (1,Z₁,Z₂,...). This is injective on
  monomials (cf. `Shear`), preserves G₀-order and makes Z into an e-th power
  by nilpotent lifting.
* Now in `f(G^e Z + Δ,Y)`, give slot j of Δ weight k p^j for k ≥ e+s−1.
  The substitution Δ ← [G₀]^k Δ is again injective on monomials, adding
  the Δ cost to G₀-order. Since G^e divides [G₀]^k at Witt length s, the
  resulting perturbation can be absorbed in the factor Z (using the previous
  step first, to avoid truncating and extracting roots here).
* Specialize the result at any Witt vectors of polynomials respecting
  these weight lower bounds.
-/

namespace OAI.NumberTheory.ABC.Vanishing

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

noncomputable section

namespace Stability

/-! ## Preliminaries -/

variable {p s e k : ℕ} {R : Type*} [Fact p.Prime] [NeZero s] [CommRing R]

variable {σ : Type*}

variable {w : σ → ℝ} {b : ℝ} {f : WP (Fin 2) s R}

/-! ## The four formal variables, and their weight -/

inductive Var | g | z | δ | y
open Var

def cost (p k : ℕ) : Var × Fin s → ℝ
  | (g, j) => if j.val = 0 then 1 else 0
  | (δ, j) => k * (p:ℝ)^j.val
  | _ => 0

def pack {A : Type*} (G Z Δ Y : A) : Var → A
  | g => G
  | z => Z
  | δ => Δ
  | y => Y

/-! ## First shear: adding Z as a factor -/

/-- Multiply by powers of Z₀, sending Z to an e-th power. -/
def rZ (p e : ℕ) : Var × Fin s → ℕ
  | (z, j) => if j.val = 0 then e - 1 else e*p^j.val
  | _ => 0

variable [CharP R p]

/-! ## Second shear: adding the perturbation -/

def rΔ (p k : ℕ) : Var × Fin s → ℕ
  | (δ, j) => k*p^j.val
  | _ => 0

end Stability

end

end OAI.NumberTheory.ABC.Vanishing
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Bounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution bounds

Here we combine the `WDeg`, `WLow`, `WHomog` and `WEnergy` calculus
with substitution via `waeval`. In particular `Deg.shift` for
translation by a fixed tuple.

See also `ABC.Witt.Expand` for substitution by Witt ring polynomials.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R S : Type*} [CommRing R] [CommRing S]
variable {v : σ → ℝ} {w : τ → ℝ} {d : ℝ}

/-! ## The weights -/

theorem wt_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ wt p i :=
  pow_nonneg (Nat.cast_nonneg _) _

theorem wt_pos (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 0 < wt p i :=
  pow_pos (Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos) _

theorem one_le_wt (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr (Fact.out (p := p.Prime)).one_lt.le)

/-! ## Variable and substitution rules -/

section
variable [Algebra R S]
variable {i : σ} {f : WP σ s R} {v' : σ × Fin s → ℝ}
variable {x : σ → W p s (MvPolynomial τ S)}

protected theorem WDeg.wx :
    WDeg (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Deg.X le_rfl

protected theorem Deg.waeval (hf : Deg v' d f)
    (hx : ∀ i j, Deg w (v' (i, j)) ((x i).slot j)) :
    Deg w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

theorem Deg.waeval_scaled (hf : Deg (scaledWt p v) d f)
    (hx : ∀ i, WDeg w (v i) (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx

theorem Deg.waeval_wt (hf : Deg (wt p) d f)
    (hx : ∀ i, WDeg w 1 (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j

protected theorem Homog.waeval (hf : Homog v' d f)
    (hx : ∀ i j, Homog w (v' (i, j)) ((x i).slot j)) :
    Homog w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

theorem Homog.waeval_scaled (hf : Homog (scaledWt p v) d f)
    (hx : ∀ i, WHomog w (v i) (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval hx

end

/-! ## Translations -/

variable [Fact p.Prime] {f : WP σ s R}

protected theorem Deg.shift (hf : Deg (wt p) d f) (z : σ → W p s R) :
    Deg (wt p) d (Witt.shift z f) :=
  hf.waeval_wt fun _ => (WDeg.map_C.mono zero_le_one).add WDeg.wx

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Vanishing_Bounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds after extraction

Scaling, differentiating and the more general `extract` respect the degree bound,
with controlled losses in the two directional vanishing conditions. Stability
does the essential work on the power condition. We budget the losses with
`WithLoss`: zero loss at the start from the conditions in `Count.Strong`, and
at the end `DirGood` if the loss fits.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

variable {p s : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R]
variable {d : ℝ} {f : WP (Fin 2) s R}

/-! ## Degree -/

/-! ## One extraction step -/

variable {w : σ → ℝ}

/-! ## Tracking the losses -/

variable [NeZero s] {ε D L : ℝ}

variable (p) in
/-- Directional orders allowing a loss of `L` weight. -/
def WithLoss (ε D L : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4)*D - L) f ∧
    ∀ e : ℕ, 0 < e → e < p →
      Low xBase ((((e:ℝ) - 1)/2 - ε*e)*D - e*s*L) (powX p e f)

end OAI.NumberTheory.ABC.Vanishing
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_DegreeBound
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restoring the degree (statement)
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line
open ABC.Witt ABC.Count ABC.Vanishing

/-- Directional vanishing with losses in all directions. -/
def Loss {s : ℕ} [NeZero s] {R ι : Type} [CommRing R]
    (p : ℕ) [Fact p.Prime] (ε D L : ℝ)
    (c : ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) : Prop :=
  ∀ i, WithLoss p ε D L (pull (c i) f)

/-- A nonvanishing auxiliary polynomial is given at some high Frobenius scale;
restore its degree keeping nonvanishing. -/
def Restore : Prop :=
  ∀ {R ι : Type} [Field R] {p s : ℕ} [NeZero s] [Fact p.Prime] [CharP R p] [PerfectRing R p]
    {ε T : ℝ} (_ : 12 * (s : ℝ) ≤ ε * T)
    {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)}
    (_ : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c i * d = 1)
    {n : ℕ} {f : WP (Fin 2) s R}
    (_ : Deg (wt p) ((p : ℝ) ^ n * (T * (p : ℝ) ^ (s-1))) f)
    (_ : Loss p ε ((p : ℝ) ^ n * (T * (p : ℝ) ^ (s-1)))
      ((p : ℝ) ^ n * (2 * (p : ℝ) ^ (s-1))) c f)
    {x : Fin 2 → W p s R} (_ : waeval x f ≠ 0),
    ∃ g, TargetGood ε (T * (p : ℝ) ^ (s-1)) c g ∧ waeval x g ≠ 0

end OAI.NumberTheory.ABC.Effective.Line
end
end
end

section
-- module Solutions.OAIQ842AE.LogValuation_Basic
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Logarithmic valuations

A wrapper for Mathlib valuations with values in a linearly ordered additive group
adjoined a **bottom** element. Larger values mean larger norms.

* Use `v x : WithBot Γ` in estimates with possibly-zero elements.
* For nonzero elements prefer `v.value x : Γ` (zero if `v x = ⊥`).
* `[v.Faithful]`: kernel zero.
* `[v.Trivial k]`: trivial on coefficient field.
* `v.map` postcomposes with an ordered hom.
* `v.comap` precomposes with a ring hom.
* `v.toValuation` gives access to Mathlib's multiplicative API.
-/

section

namespace OAI.RingTheory

open WithZero

noncomputable section

variable {A B C k Γ Δ Ω : Type*}
  [CommRing A] [CommRing B] [CommRing C] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  [AddCommGroup Ω] [LinearOrder Ω] [IsOrderedAddMonoid Ω]

/-- A valuation written additively like a logarithm of the absolute value. -/
structure LogValuation (A Γ : Type*) [CommRing A] [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] where
  toFun : A → WithBot Γ
  map_zero' : toFun 0 = ⊥
  map_one' : toFun 1 = 0
  map_mul' : ∀ x y, toFun (x * y) = toFun x + toFun y
  map_add' : ∀ x y, toFun (x + y) ≤ max (toFun x) (toFun y)

namespace LogValuation

instance instFunLikeWithBot : FunLike (LogValuation A Γ) A (WithBot Γ) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

variable (v : LogValuation A Γ) {x y : A} {g : Γ} {b : WithBot Γ}

@[ext]
theorem ext {v w : LogValuation A Γ} : (∀ x, v x = w x) → v = w := DFunLike.ext _ _

@[simp] theorem toFun_eq_coe : v.toFun = v := rfl
@[simp] theorem coe_mk (f : A → WithBot Γ) (h i j l) :
    ⇑(mk f h i j l) = f := rfl

instance instPartialOrder : PartialOrder (LogValuation A Γ) := .lift (⇑) DFunLike.coe_injective

@[simp] protected theorem map_zero : v 0 = ⊥ := v.map_zero'
@[simp] protected theorem map_one : v 1 = 0 := v.map_one'
@[simp] protected theorem map_mul (x y) : v (x * y) = v x + v y := v.map_mul' x y
protected theorem map_add (x y) : v (x + y) ≤ max (v x) (v y) := v.map_add' x y

/-- Trivial kernel. -/
class Faithful : Prop where
  eq_bot_iff' {x : A} : v x = ⊥ ↔ x = 0

/-- Value in the ordered group, zero for kernel elements. -/
def value (x : A) : Γ := (v x).unbotD 0

/-- Write the valuation multiplicatively to leverage Mathlib's `Valuation` API. -/
def toValuation : Valuation A Γᵐ⁰ where
  toFun := v
  map_one' := v.map_one
  map_zero' := v.map_zero
  map_mul' := v.map_mul
  map_add_le_max' := v.map_add

def ofValuation (w : Valuation A Γᵐ⁰) : LogValuation A Γ where
  toFun := w
  map_zero' := w.map_zero
  map_one' := w.map_one
  map_mul' := w.map_mul
  map_add' := w.map_add

@[simp] theorem of_toValuation : ofValuation v.toValuation = v := rfl
@[simp] theorem to_ofValuation (w : Valuation A Γᵐ⁰) : (ofValuation w).toValuation = w := rfl

/-- Precompose with ring homomorphism. -/
def comap (f : B →+* A) : LogValuation B Γ where
  toFun := fun x => v (f x)
  map_zero' := by rw [map_zero, v.map_zero]
  map_one' := by rw [map_one, v.map_one]
  map_mul' x y := by rw [map_mul, v.map_mul]
  map_add' x y := by rw [map_add]; exact v.map_add _ _

@[simp] theorem comap_apply (f : B →+* A) (x : B) : (v.comap f) x = v (f x) := rfl

/-- Change log-value group functorially; includes coarsening. -/
def map (f : Γ →+o Δ) : LogValuation A Δ where
  toFun := fun x => WithBot.map f (v x)
  map_zero' := by rw [v.map_zero, WithBot.map_bot]
  map_one' := by rw [v.map_one, WithBot.map_zero, map_zero, WithBot.coe_zero]
  map_mul' x y := by rw [v.map_mul, WithBot.map_add]
  map_add' x y := by
    have h := (OrderHomClass.monotone f).withBot_map
    exact (h (v.map_add x y)).trans_eq (h.map_max)

@[simp] theorem map_apply (f : Γ →+o Δ) (x : A) : v.map f x = WithBot.map f (v x) := rfl

/-! ## Basic rules -/

@[simp] theorem eq_bot_iff [v.Faithful] : v x = ⊥ ↔ x = 0 := Faithful.eq_bot_iff'

theorem ne_bot_iff [v.Faithful] : v x ≠ ⊥ ↔ x ≠ 0 := v.eq_bot_iff.not

theorem ne_bot [v.Faithful] (h : x ≠ 0) : v x ≠ ⊥ := v.ne_bot_iff.mpr h

instance instFaithful (w : LogValuation k Γ) : w.Faithful where
  eq_bot_iff' := w.toValuation.zero_iff

@[simp] protected theorem map_neg (x : A) : v (-x) = v x := v.toValuation.map_neg _

@[simp] protected theorem map_pow (x : A) (n : ℕ) : v (x ^ n) = n • v x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, succ_nsmul, v.map_mul, ih]

section
variable {ι : Type*} {s : Finset ι} {f : ι → A}

theorem map_sum_le (h : ∀ i ∈ s, v (f i) ≤ b) : v (∑ i ∈ s, f i) ≤ b :=
  v.toValuation.map_sum_le h

theorem map_sum_eq_of_lt {j : ι} (hj : j ∈ s) (h : ∀ i ∈ s, i ≠ j → v (f i) < v (f j)) :
    v (∑ i ∈ s, f i) = v (f j) := by
  classical
  refine v.toValuation.map_sum_eq_of_lt hj fun i hi => ?_
  obtain ⟨hi, hj⟩ := Finset.mem_sdiff.mp hi
  exact h i hi (by simpa using hj)

protected theorem map_prod (f : ι → A) (s : Finset ι) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

end

/-! ## Group-valued interface -/

@[simp] theorem value_zero : v.value 0 = 0 := by simp [value]
@[simp] theorem value_neg (x : A) : v.value (-x) = v.value x := by simp [value]

/-! ## Scalar field, functoriality, and order -/

@[simp] theorem comap_id : v.comap (.id A) = v := rfl

@[simp] theorem comap_value (f : B →+* A) (x : B) : (v.comap f).value x = v.value (f x) := rfl

@[simp] theorem map_id : v.map (.id Γ) = v := by
  ext x
  simp

@[simp] theorem map_value (f : Γ →+o Δ) (x : A) : (v.map f).value x = f (v.value x) := by
  simp only [value, map_apply]
  cases v x <;> simp

end LogValuation

end

end OAI.RingTheory
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_DerivativeBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From valued estimate to invariant derivative

The output used for the span lemma (`lem:span` in the Effective abc paper).
Uniform for large primes. The bound on derivative weight is P = p^(s−1)
rather than ρD₀. We allow several Witt vectors, an arbitrary value group,
and even support (nonzero elements of norm zero) for the valuation.
-/

section

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt OAI.RingTheory MvPolynomial

def DerivativeBound (σ : Type) (s T p : ℕ) [NeZero s] : Prop :=
  ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
      {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
      (t : Γ), 0 < t →
    ∀ v : LogValuation (WP σ s K) Γ,
      (∀ {g : MvPolynomial σ K}, g ≠ 0 → v (rename (fun i => (i, 0)) g) = 0) →
      (∀ i, v (X i) ≤ ↑(p ^ i.2.val • t)) →
    ∀ f, f ≠ 0 → Deg (wt p) (T * (p : ℝ) ^ (s - 1)) f →
      ∃ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s - 1) ∧
        0 ≤ v (invDeriv p m f) + ↑(p ^ (s - 1) • t)

end OAI.NumberTheory.ABC.Effective.Line
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_DirectionalLoss
attribute [-simp] _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directional vanishing budgets

Track `ABC.Vanishing.WithLoss` simultaneously in all directions.
Loss is additive under products. Raising the nominal degree by `2 * r`
can be paid for with additional loss `r`. Differentiation costs the
weight of the invariant derivative (the seed stability argument).
-/

section
namespace OAI.NumberTheory.ABC.Effective.Line
open ABC.Witt ABC.Count ABC.Vanishing MvPolynomial

variable {p s : ℕ}

theorem xWt_nonneg (j : Fin 2 × Fin s) : 0 ≤ xWt p j :=
  ite_nonneg (wt_nonneg _ _) le_rfl

variable [NeZero s]

theorem xBase_nonneg (j : Fin 2 × Fin s) : 0 ≤ xBase j :=
  ite_nonneg zero_le_one le_rfl

namespace Loss
variable [Fact p.Prime] {R ι : Type} [CommRing R] {ε D D' L L' : ℝ}
variable {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)} {f g : WP (Fin 2) s R}

theorem zero : Loss p ε D L c 0 := by simp [Loss, WithLoss]

theorem add (hf : Loss p ε D L c f) (hg : Loss p ε D L c g) : Loss p ε D L c (f + g) := by
  intro i
  rw [map_add]
  refine ⟨(hf i).1.add (hg i).1, fun e he hep => ?_⟩
  rw [map_add]
  exact ((hf i).2 e he hep).add ((hg i).2 e he hep)

theorem mul (hf : Loss p ε D L c f) (hg : Loss p ε D' L' c g) :
    Loss p ε (D + D') (L + L') c (f * g) := by
  intro i
  rw [map_mul]
  constructor
  · rw [mul_add, add_sub_add_comm]
    exact (hf i).1.mul (hg i).1
  · intro e he hep
    rw [map_mul, mul_add, mul_add, add_sub_add_comm]
    exact ((hf i).2 e he hep).mul ((hg i).2 e he hep)

theorem any : Loss p ε 0 0 c f := by
  intro i
  constructor
  · rw [mul_zero, sub_self]
    exact Low.any xWt_nonneg
  · intro e _ _
    rw [mul_zero, mul_zero, sub_self]
    exact Low.any xBase_nonneg

theorem mul_left (hf : Loss p ε D L c f) (g : WP (Fin 2) s R) :
    Loss p ε D L c (g * f) := by simpa only [zero_add] using mul (any (f := g)) hf

end Loss
end OAI.NumberTheory.ABC.Effective.Line
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_Division
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Division at an admissible ratio

The projective-line algebra for specialising an identity obtained over
generic bases (compare `prop:line` in the paper).

Let X,Y be the base variables, L = X − aY where a = x/y is the target ratio.
Suppose a homogeneous space V meets the following conditions:

* division closure: Lf ∈ V ⟹ Yf ∈ V;
* the base module K[X,Y] V contains a nonzero element of K[X,Y].

Then V has an element nonvanishing at the target. Indeed, if not,
every element of the base module vanishes under scaled evaluation
at the target, so a base element vanishes on L = 0. But the base
module has the division closure too (proof by grading) and the
division operation preserves baseness, so we could keep lowering
the X-degree.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Division

open ABC.Witt MvPolynomial
variable {K σ : Type*} [Field K]

/-! ## Expressions in a module extended by two multipliers -/

/-- Expression as a linear combination of elements of V with coefficients
polynomials in L,Y. We encode it as a tree so we can process by layers. -/
inductive Expands (L Y : MvPolynomial σ K) (V : Submodule K (MvPolynomial σ K)) :
    MvPolynomial σ K → Prop
  | zero : Expands L Y V 0
  | node {f g h} (hf : f ∈ V) (hg : Expands L Y V g) (hh : Expands L Y V h) :
      Expands L Y V (f + L * g + Y * h)

/-! ## Division of expressions -/

/-! ## Descent -/

/-! ## Scaling evaluation -/

/-! ## Conclusion -/

end OAI.NumberTheory.ABC.Effective.Line.Division
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Translate
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.W.base_teich _root_.OAI.NumberTheory.ABC.Witt.W.single_zero _root_.OAI.NumberTheory.ABC.Witt.W.slot_single _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Invariant Taylor expansion

Witt translation by a formal increment gives rise to invariant derivatives,
indexed by monomials. We give polynomial identities expressing this action:
evaluation (`waeval_invDeriv`, `waeval_add`), product rule, commutativity.
These complement §2 "Substitution and translation" of the manuscript.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]

section
variable (p)

/-- Monomial support in the increment variables. -/
@[expose] def invSupport (f : WP σ s R) : Finset (σ × Fin s →₀ ℕ) :=
  (sumAlgEquiv R _ _ (coadd p f)).support

variable {p} in
@[simp] theorem mem_invSupport_iff {m : σ × Fin s →₀ ℕ} {f : WP σ s R} :
    m ∈ invSupport p f ↔ invDeriv p m f ≠ 0 := mem_support_iff

theorem invDeriv_apply (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m f = coeff m (sumAlgEquiv R _ _ (coadd p f)) := rfl

theorem invDeriv_mul [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (f g : WP σ s R) :
    invDeriv p m (f * g) =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal m, invDeriv p i.1 f * invDeriv p i.2 g := by
  rw [invDeriv_apply, map_mul, map_mul, coeff_mul_apply]; rfl

theorem coeff_invDeriv (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff (n.sumElim m) (coadd p f) :=
  coeff_coeff_sumAlgEquiv n m _

theorem swap_coadd (f : WP σ s R) :
    rename Sum.swap (coadd p f) = coadd p f := by
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, add_comm]
  congr 1 <;> ext <;> simp

theorem coeff_invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff n (invDeriv p m f) := by
  rw [invDeriv_apply, invDeriv_apply, ← coeff_coeff_commAlgEquiv,
    commAlgEquiv_sumAlgEquiv, swap_coadd]

theorem map_coadd (g : R →+* A) (f : WP σ s R) :
    map g (coadd p f) = coadd p (map g f) := by
  rw [coadd, coadd, map_waeval]
  apply waeval_congr
  intro i
  rw [map_add]
  congr 1 <;> ext <;> simp

theorem map_invDeriv (g : R →+* A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    map g (invDeriv p m f) = invDeriv p m (map g f) := by
  ext i
  change coeff i (map g (invDeriv p m f)) = coeff i (invDeriv p m (map g f))
  rw [coeff_map_apply, coeff_invDeriv, coeff_invDeriv, ← map_coadd, coeff_map_apply]

end

section Evaluation

variable [Algebra R A]

/-! ## Taylor's formula -/

theorem aeval_coadd (x y : σ → W p s A) (f : WP σ s R) :
    aeval (Sum.elim (fun i => (y i.1).slot i.2) (fun i => (x i.1).slot i.2)) (coadd p f) =
      waeval (x + y) f := by
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, Pi.add_apply]
  congr 1 <;> ext <;> simp

/-- Taylor expansion with increment `y`. -/
theorem waeval_add (x y : σ → W p s A) (f : WP σ s R) :
    waeval (x + y) f =
      ∑ m ∈ invSupport p f, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  rw [← aeval_coadd, aeval_eq_eval₂Hom, ← eval₂Hom_sumAlgEquiv]
  simp only [waeval_monomial, map_one, one_mul]
  exact eval₂_eq ..

theorem waeval_add_of_subset (x y : σ → W p s A) (f : WP σ s R)
    {t : Finset (σ × Fin s →₀ ℕ)} (h : invSupport p f ⊆ t) :
    waeval (x + y) f =
      ∑ m ∈ t, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  rw [waeval_add]
  refine Finset.sum_subset h fun m _ hm => ?_
  simp only [mem_invSupport_iff, not_not] at hm
  rw [hm, map_zero, zero_mul]

/-- Evaluation is increment coefficient extraction. -/
theorem waeval_invDeriv_self (x : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) = coeff m (shift x f) := by
  classical
  have h (g : WP σ s R) :
      waeval (fun i => W.map (C (σ := σ × Fin s)) (x i)) g = C (waeval x g) :=
    (algHom_waeval (Algebra.ofId ..) x g).symm
  rw [shift, show (fun i => W.map C (x i) + wx i) = (fun i => W.map C (x i)) + wx
    from funext fun i => by rw [Pi.add_apply]]
  rw [waeval_add_of_subset _ _ _ (Finset.subset_insert m _), coeff_sum_apply]
  simp [h]

theorem waeval_invDeriv (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) =
      coeff m (waeval (fun i => W.map C (x i) + wx i) f) := by
  have h := waeval_invDeriv_self x m (map (algebraMap R A) f)
  rwa [← map_invDeriv, waeval, aeval_map_algebraMap, shift,
    waeval, aeval_map_algebraMap] at h

theorem algHom_invDeriv (p : ℕ) [Fact p.Prime] (g : WP σ s R →ₐ[R] A)
    (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    g (invDeriv p m f) =
      coeff m (waeval (p := p) (fun i => W.map C (W.map g (wx i)) + wx i) f) := by
  rw [algHom_eq_waeval p, waeval_invDeriv]

end Evaluation

variable (p)

@[simp] theorem constantCoeff_invDeriv (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    constantCoeff (invDeriv p m f) = coeff m f := by
  simpa using waeval_invDeriv_self (p := p) 0 m f

@[simp] theorem invDeriv_zero (f : WP σ s R) : invDeriv p 0 f = f := by
  ext i
  exact (coeff_invDeriv_comm p i 0 f).trans (constantCoeff_invDeriv p i f)

variable {p} in
theorem shift_invDeriv (z : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    shift z (invDeriv p m f) = invDeriv p m (shift z f) := by
  rw [← waeval_wx (p := p) (invDeriv _ _ (shift z f)), waeval_invDeriv, waeval_shift,
    algHom_invDeriv]
  simp only [map_shift_wx, map_add, add_assoc]
  rfl

/-- Invariant derivatives commute, by commutativity and associativity of Witt addition. -/
theorem invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m (invDeriv p n f) = invDeriv p n (invDeriv p m f) := by
  let A := WP σ s R
  have h : waeval (wx (R := R) (p := p)) (invDeriv p m (invDeriv p n (map (algebraMap R A) f))) =
      waeval (wx (R := R) (p := p)) (invDeriv p n (invDeriv p m (map (algebraMap R A) f))) := by
    rw [waeval_invDeriv_self, waeval_invDeriv_self, shift_invDeriv, shift_invDeriv,
      coeff_invDeriv_comm]
  simpa only [← map_invDeriv, waeval, aeval_map_algebraMap, slot_wx, Prod.mk.eta,
    aeval_X_left_apply] using h

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Zero_Tangent
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Invariant tangent derivations

For the §3 projection lemma. The key identity is that iterating a
tangent vector field `p` times gives the tangent vector field in the
next slot. We derive this from the formula for multiplication by `p`,
using forward differences.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]

variable (p) in
/-- Tangent derivation in one slot. -/
@[expose] def D (i : σ) (k : Fin s) : Derivation R (WP σ s R) (WP σ s R) :=
  Derivation.mk' (invDeriv p (Finsupp.single (i, k) 1)) (by
    classical
    intro f g
    rw [invDeriv_mul, Finsupp.antidiagonal_single]
    rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
    simp [mul_comm])

variable (p) in
lemma D_apply (i : σ) (k : Fin s) (f : WP σ s R) :
    D p i k f = invDeriv p (Finsupp.single (i, k) 1) f := rfl

end OAI.NumberTheory.ABC.Zero
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_FrobeniusEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frobenius extraction with two valuations (statement)

Interface used in the valued zero estimate.
-/

section
namespace OAI.NumberTheory.ABC.Effective.Line.Root

open ABC.Witt ABC.Zero OAI.RingTheory MvPolynomial

/-- Extract a Frobenius coefficient with simultaneous valuation estimates.
`v` is the valuation to keep large. The reversed estimate on `w` expresses
that the coefficient was obtained by cheap differentiation.

Killing every level-`k` tangent saves work on that level and above, leading
to costs at scale `p ^ k`. -/
def Compare : Prop :=
  ∀ {σ K Γ : Type} [Fintype σ] [Field K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {p s : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p] [NeZero s]
    (k : Fin s)
    (v w : LogValuation (WP σ s K) Γ) {t u : WithBot Γ} (_ : 0 ≤ t) (_ : 0 ≤ u)
    (_ : ∀ j, v (X j) ≤ (p ^ j.2.val) • t)
    (_ : ∀ j, w (X j) ≤ (p ^ j.2.val) • t)
    (_ : ∀ i j f, w (D p i j f) ≤ w f + (p ^ j.val) • u)
    {f : WP σ s K} (_ : ∀ i, D p i k f = 0)
    {d : ℝ} (_ : Deg (wt p) (p * d) f),
    ∃ g, Deg (wt p) d g ∧
      v f ≤ p • v g + (Fintype.card σ * p ^ k.val) • t ∧
      p • w g ≤ w f + (Fintype.card σ * p ^ k.val) • (t + u)

end OAI.NumberTheory.ABC.Effective.Line.Root
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_TranslateBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Translation bounds

Translation by a formal increment respects the grading, so its
coefficients, the invariant derivatives, adjust weight bounds
accordingly. In particular, on jets the index loss is at most
the weight of the derivative. See §2 of the paper.
-/

section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
variable {f g : WP σ s R} {d : ℝ}

omit [Fact p.Prime] in
theorem scaledWt_one_p1 : scaledWt (σ := σ) (s := s) p 1 = wt p := by
  funext i; simp [scaledWt]

section
variable {v : σ → ℝ}

local notation "w" => scaledWt p v

theorem coadd_aux (i : σ) :
    WHomog (Sum.elim w w) (v i)
      (W.map (rename Sum.inr) (wx (p := p) (s := s) (R := R) i) +
        W.map (rename Sum.inl) (wx i)) := by
  apply WHomog.add <;> intro j <;> rw [W.slot_map, slot_wx, rename_X] <;> exact Homog.X rfl

theorem Deg.coadd_scaled (hf : Deg w d f) :
    Deg (Sum.elim w w) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).deg

theorem Homog.coadd_scaled (hf : Homog w d f) :
    Homog (Sum.elim w w) d (coadd p f) :=
  hf.waeval_scaled fun i => coadd_aux i

theorem Deg.invDeriv_scaled (hf : Deg w d f) (m : σ × Fin s →₀ ℕ) :
    Deg w (d - Finsupp.weight w m) (_root_.OAI.NumberTheory.ABC.Witt.invDeriv p m f) :=
  hf.coadd_scaled.coeffL m

theorem Homog.invDeriv_scaled (hf : Homog w d f) (m : σ × Fin s →₀ ℕ) :
    Homog w (d - Finsupp.weight w m) (_root_.OAI.NumberTheory.ABC.Witt.invDeriv p m f) :=
  hf.coadd_scaled.coeffL m

end

protected theorem Deg.invDeriv (hf : Deg (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_p1] at hf ⊢
  exact hf.invDeriv_scaled m

protected theorem Homog.invDeriv (hf : Homog (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Homog (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_p1] at hf ⊢
  exact hf.invDeriv_scaled m

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_Tangent
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt ABC.Zero MvPolynomial

variable {σ R : Type*} [CommRing R] {s : ℕ}

lemma eq_constant_of_degree {w : σ → ℝ} (hw : ∀ i, 0 < w i)
    {f : MvPolynomial σ R} (hf : Deg w 0 f) :
    f = C (constantCoeff f) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · subst m
    rw [constantCoeff_eq]
  apply hf.coeff_eq_zero
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (by ext; simp [h])
  exact (hw i).trans_le (Finsupp.le_weight_of_ne_zero (fun j => (hw j).le) hi)

variable (p : ℕ) [Fact p.Prime]

lemma D_degree {d : ℝ} {f : WP σ s R} (hf : Deg (wt p) d f) (i : σ) (j : Fin s) :
    Deg (wt p) (d - (p : ℝ) ^ j.val) (D p i j f) := by
  simpa only [D_apply, Finsupp.weight_single, one_smul, wt] using
    hf.invDeriv (Finsupp.single (i, j) 1)

lemma D_X [DecidableEq σ] (i i' : σ) (j j' : Fin s) (hle : j' ≤ j) :
    D (R := R) p i j (X (i', j')) = if (i', j') = (i, j) then 1 else 0 := by
  have h : Deg (wt p) ((p : ℝ) ^ j.val) (X (R := R) (i', j')) := by
    have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
    exact Deg.X (pow_le_pow_right₀ hp (show j'.val ≤ j.val from hle))
  have hd := D_degree p h i j
  rw [sub_self] at hd
  rw [eq_constant_of_degree (wt_pos p) hd, D_apply, constantCoeff_invDeriv]
  simp [coeff_X, eq_comm, Finsupp.single_eq_single_iff]

end OAI.NumberTheory.ABC.Effective.Line
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_FrobeniusExtraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Greedy Frobenius extraction

`greedy` constructs a Frobenius power by cheap operations that also
avoid losing much in **one chosen log valuation** (kernel allowed).
This serves both as

* a way of dropping a level in the valued zero estimate;
* a way of restoring the degree without losing nonvanishing.

This replaces uses of Lemma `lem:frob-coeff`. We need only a suitable
extraction, not a reconstruction as a sum of terms.

Each step applies

`f ↦ D^[p-1](f X^a)`,   `0 ≤ a ≤ p-1`,

where `X` is a slot variable and `D` the corresponding invariant tangent.
It removes dependence in the sense of killing that tangent: `D^p`
is the tangent on the next level, which we have arranged to kill
the input; also it kills `X`. At the end, `ABC.Zero.root_of_D` yields
a Frobenius root.

To choose `a`, use
`(n+1)D^[n](g) = D^[n+1](g X) - D^[n+1](g) X`.
Take either `g X` or `g` as next input.

The sequence of operations is recorded as `Reach`; in particular it
will bound the cost in a **second** log valuation.
-/

section
namespace OAI.NumberTheory.ABC.Effective.Line.Root
open ABC.Zero ABC.Witt OAI.RingTheory MvPolynomial

variable {σ K Γ : Type} [Field K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {p s : ℕ} [Fact p.Prime]

local notation "S" => WP σ s K

variable (p) in
/-- A string of Frobenius extraction operations, of total cost at most the
given integer. The cost bounds both differentiation weight and the degree
of the multiplying monomials. -/
inductive Reach : ℕ → S → S → Prop
  | refl (c f) : Reach c f f
  | trans {c d f g h} : Reach c f g → Reach d g h → Reach (c + d) f h
  | op (f) (i : σ) (j : Fin s) (n a : ℕ) (ha : a ≤ n) :
      Reach (n * p ^ j.val) f ((D p i j)^[n] (f * X (i, j) ^ a))

end OAI.NumberTheory.ABC.Effective.Line.Root
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Determinant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Further weight bounds

Weighted bounds for determinants, extracting p-th roots, and
restricting to base slots when degree is small. For §3.
-/

section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ ι R : Type*} [CommRing R] {p s : ℕ}
variable {w : σ → ℝ} {f : MvPolynomial σ R} {d : ℝ}

theorem Deg.le_of_mem_vars (hw : ∀ i, 0 ≤ w i) (hf : Deg w d f)
    {i : σ} (hi : i ∈ f.vars) : w i ≤ d := by
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support _).mp hi
  rw [← one_smul ℕ (w i)]
  exact le_trans (nsmul_le_nsmul_left (hw i)
    (show 1 ≤ m i from Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)))
    ((Witt.nsmul_le_weight hw m i).trans (hf m hm))

/-- Degree below `p` implies dependence only on base slots. -/
theorem Deg.exists_base [NeZero s] [Fact p.Prime] {f : WP σ s R}
    (hf : Deg (wt p) d f) (hd : d < p) :
    ∃ g : MvPolynomial σ R, MvPolynomial.rename (fun i => (i, 0)) g = f ∧ Deg 1 d g := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have he (i : σ × Fin s) : 1 ≤ wt p i := one_le_pow₀ hp
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i, 0))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i, k⟩ hik
      by_cases hk : k = 0
      · exact ⟨i, by rw [hk]⟩
      · have h : 1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
        have le := hf.le_of_mem_vars (fun j => zero_le_one.trans (he j)) hik
        exact ((le.trans_lt hd).not_ge
          ((pow_one _).symm.le.trans (pow_le_pow_right₀ hp h))).elim)
  refine ⟨g, rfl, ?_⟩
  have h := hf.rename (v := 1) (j := Prod.fst) he
  rw [rename_rename, show Prod.fst ∘ (fun i => (i, (0 : Fin s))) = id from rfl, rename_id] at h
  exact h

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ842AE.LogValuation_Gauss
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weighted Gauss valuations

For a log valuation `v`, `v.gauss g` is its Gauss extension to polynomials,
assigning weight `g` to the variable. `v.mvGauss g` does the same for
multivariate polynomials. More generally, `v.monoidGauss w` concerns an additive
monoid algebra (with `UniqueSums`) with weights given by an additive map.
Weights are group-valued; the coefficient-ring valuation need not be faithful.

For the univariate and multivariate versions we express the universal property:
this is the **greatest** valuation bounded by `v` on coefficients and by
the given weights on variables (`le_gauss_iff`, `le_mvGauss_iff`).

The `UniqueSums` strategy is analogous to Mathlib's
`Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors`.
-/

section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A B k M Γ Δ : Type*}
  [CommRing A] [CommRing B] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  (v : LogValuation A Γ) {b : WithBot Γ}

section Monoid

open AddMonoidAlgebra

variable [AddCommMonoid M] (w : M →+ Γ)

namespace MonoidGauss

/-- Maximum of the weighted values of the coefficients, with empty maximum equal to bottom. -/
def weightedSup (p : AddMonoidAlgebra A M) : WithBot Γ :=
  p.coeff.support.sup fun i => v (p.coeff i) + ↑(w i)

variable {p : AddMonoidAlgebra A M}

theorem term_le (p : AddMonoidAlgebra A M) (i : M) :
    v (p.coeff i) + ↑(w i) ≤ weightedSup v w p := by
  by_cases h : i ∈ p.coeff.support
  · exact Finset.le_sup (f := fun i => v (p.coeff i) + ↑(w i)) h
  · simp [Finsupp.notMem_support_iff.mp h]

theorem exists_term_eq_weightedSup (hp : p ≠ 0) :
    ∃ i ∈ p.coeff.support, v (p.coeff i) + ↑(w i) = weightedSup v w p := by
  have hn := Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hp)
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup _ hn (fun i => v (p.coeff i) + ↑(w i))
  exact ⟨i, hi, h.symm⟩

theorem le_of_terms (h : ∀ i, v (p.coeff i) + ↑(w i) ≤ b) :
    weightedSup v w p ≤ b :=
  Finset.sup_le fun i _ => h i

theorem weightedSup_single (i : M) (x : A) :
    weightedSup v w (single i x) = v x + ↑(w i) := by
  classical
  apply le_antisymm
  · refine le_of_terms _ _ fun j => ?_
    rw [coeff_single, Finsupp.single_apply]
    split
    · subst j; exact le_rfl
    · simp
  · simpa using term_le v w (single i x) i

theorem weightedSup_zero : weightedSup v w 0 = ⊥ := by
  simp [weightedSup]

theorem map_sum_shift_le {ι : Type*} {f : ι → A} {s : Finset ι} {g : WithBot Γ}
    (h : ∀ i ∈ s, v (f i) + g ≤ b) : v (∑ i ∈ s, f i) + g ≤ b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (add_le_add_left (v.map_add _ _) _).trans ?_
    rw [← max_add_add_right]
    exact max_le (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

theorem mul_term (p q : AddMonoidAlgebra A M) {i j t : M} (h : i + j = t) :
    v (p.coeff i * q.coeff j) + ↑(w t) =
      (v (p.coeff i) + ↑(w i)) + (v (q.coeff j) + ↑(w j)) := by
  rw [← h, v.map_mul, map_add, WithBot.coe_add, add_add_add_comm]

-- A coefficient witnessing multiplicativity: a degree with unique decomposition
-- into two degrees attaining the respective maxima.
theorem weightedSup_mul [UniqueSums M] (p q : AddMonoidAlgebra A M) :
    weightedSup v w (p * q) = weightedSup v w p + weightedSup v w q := by
  classical
  apply le_antisymm
  · refine le_of_terms _ _ fun t => ?_
    rw [coeff_mul]
    unfold Finsupp.sum
    refine map_sum_shift_le v fun i _ => map_sum_shift_le v fun j _ => ?_
    dsimp only
    split
    · next h =>
        rw [mul_term v w p q h]
        exact add_le_add (term_le ..) (term_le ..)
    · simp
  by_cases hb : weightedSup v w p + weightedSup v w q = ⊥
  · exact hb.le.trans bot_le
  obtain ⟨hp, hq⟩ := WithBot.add_ne_bot.mp hb
  let top (r : AddMonoidAlgebra A M) := r.coeff.support.filter
    fun i => v (r.coeff i) + ↑(w i) = weightedSup v w r
  have ne {r : AddMonoidAlgebra A M} (hr : weightedSup v w r ≠ ⊥) :
      (top r).Nonempty := by
    have hr' : r ≠ 0 := fun h => hr (h ▸ weightedSup_zero ..)
    obtain ⟨i, hi⟩ := exists_term_eq_weightedSup v w hr'
    exact ⟨i, Finset.mem_filter.mpr hi⟩
  obtain ⟨a, ha, b, hb', hu⟩ := UniqueSums.uniqueAdd_of_nonempty (ne hp) (ne hq)
  obtain ⟨haMem, haEq⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbMem, hbEq⟩ := Finset.mem_filter.mp hb'
  have he := mul_term v w p q (rfl : a + b = _)
  rw [haEq, hbEq] at he
  have hc : v ((p * q).coeff (a + b)) = v (p.coeff a * q.coeff b) := by
    simp only [coeff_mul, Finsupp.sum]
    rw [← Finset.sum_product']
    refine (v.map_sum_eq_of_lt (j := (a, b)) (Finset.mem_product.mpr ⟨haMem, hbMem⟩) ?_).trans ?_
    · rintro ⟨i, j⟩ hij hne
      dsimp only
      rw [ite_eq_left rfl]
      apply (WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := w (a + b)))).mp
      rw [he]
      split
      · next h =>
          rw [mul_term v w p q h]
          rcases (term_le v w p i).lt_or_eq with hlt | hi
          · exact lt_of_le_of_lt (add_le_add_right (term_le v w q j) _)
              (WithBot.add_lt_add_right hq hlt)
          rw [hi]
          rcases (term_le v w q j).lt_or_eq with hlt | hj
          · exact WithBot.add_lt_add_left hp hlt
          obtain ⟨iMem, jMem⟩ := Finset.mem_product.mp hij
          obtain ⟨h₁, h₂⟩ := hu
            (Finset.mem_filter.mpr ⟨iMem, hi⟩) (Finset.mem_filter.mpr ⟨jMem, hj⟩) h
          exact (hne (Prod.ext h₁ h₂)).elim
      · rw [v.map_zero, WithBot.bot_add]
        exact bot_lt_iff_ne_bot.mpr hb
    · simp
  rw [← he, ← hc]
  exact term_le ..

end MonoidGauss

open MonoidGauss

variable [UniqueSums M] {p : AddMonoidAlgebra A M}

/-- Weighted Gauss valuation on an additive monoid algebra. -/
def monoidGauss : LogValuation (AddMonoidAlgebra A M) Γ where
  toFun := weightedSup v w
  map_zero' := weightedSup_zero ..
  map_one' := by rw [one_def, weightedSup_single]; simp
  map_add' p q := by
    refine le_of_terms _ _ fun i => ?_
    rw [coeff_add, Finsupp.add_apply]
    refine (add_le_add_left (v.map_add _ _) _).trans ?_
    rw [← max_add_add_right]
    exact max_le_max (term_le ..) (term_le ..)
  map_mul' := weightedSup_mul v w

@[simp]
theorem monoidGauss_single (i : M) (x : A) :
    v.monoidGauss w (single i x) = v x + ↑(w i) :=
  weightedSup_single ..

theorem le_monoidGauss (p : AddMonoidAlgebra A M) (i : M) :
    v (p.coeff i) + ↑(w i) ≤ v.monoidGauss w p :=
  term_le ..

theorem monoidGauss_le_iff :
    v.monoidGauss w p ≤ b ↔ ∀ i, v (p.coeff i) + ↑(w i) ≤ b :=
  ⟨fun h i => (v.le_monoidGauss w p i).trans h, le_of_terms v w⟩

theorem exists_mem_eq_monoidGauss (hp : p ≠ 0) :
    ∃ i ∈ p.coeff.support, v (p.coeff i) + ↑(w i) = v.monoidGauss w p :=
  exists_term_eq_weightedSup v w hp

end Monoid

section MvPolynomial

open MvPolynomial

variable {σ : Type*} (g : σ → Γ) {p : MvPolynomial σ A}

/-- Weighted Gauss valuation for multivariate polynomials. -/
def mvGauss : LogValuation (MvPolynomial σ A) Γ :=
  v.monoidGauss (Finsupp.weight g)

theorem mvGauss_apply (p : MvPolynomial σ A) :
    v.mvGauss g p = p.support.sup fun i => v (p.coeff i) + ↑(Finsupp.weight g i) := rfl

@[simp]
theorem mvGauss_monomial (i : σ →₀ ℕ) (x : A) :
    v.mvGauss g (monomial i x) = v x + ↑(Finsupp.weight g i) :=
  v.monoidGauss_single (Finsupp.weight g) i x

@[simp]
theorem mvGauss_C (x : A) : v.mvGauss g (C x) = v x := by
  simpa using v.mvGauss_monomial g 0 x

@[simp]
theorem mvGauss_X (i : σ) : v.mvGauss g (X i) = ↑(g i) := by
  rw [X, mvGauss_monomial, Finsupp.weight_single, one_smul, v.map_one, zero_add]

@[simp]
theorem comap_mvGauss_C : (v.mvGauss g).comap C = v :=
  LogValuation.ext fun x => v.mvGauss_C g x

theorem le_mvGauss (p : MvPolynomial σ A) (i : σ →₀ ℕ) :
    v (p.coeff i) + ↑(Finsupp.weight g i) ≤ v.mvGauss g p :=
  v.le_monoidGauss (Finsupp.weight g) p i

theorem mvGauss_le_iff :
    v.mvGauss g p ≤ b ↔ ∀ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) ≤ b :=
  v.monoidGauss_le_iff (Finsupp.weight g) (p := p)

theorem exists_mem_eq_mvGauss (hp : p ≠ 0) :
    ∃ i ∈ p.support, v (p.coeff i) + ↑(Finsupp.weight g i) = v.mvGauss g p :=
  v.exists_mem_eq_monoidGauss (Finsupp.weight g) (p := p) hp

/-- The Gauss valuation is greatest among extensions respecting given bounds. -/
theorem le_mvGauss_iff {w : LogValuation (MvPolynomial σ A) Γ} :
    w ≤ v.mvGauss g ↔ w.comap C ≤ v ∧ ∀ i, w (X i) ≤ ↑(g i) := by
  constructor
  · intro h
    exact ⟨fun x => (h (C x)).trans_eq (mvGauss_C ..), fun i => (h (X i)).trans_eq (mvGauss_X ..)⟩
  · rintro ⟨hc, hx⟩ p
    conv_lhs => rw [as_sum p]
    refine w.map_sum_le fun i _ => le_trans ?_ (v.le_mvGauss g p i)
    rw [monomial_eq, w.map_mul]
    refine add_le_add (hc _) ?_
    rw [Finsupp.prod, w.map_prod, Finsupp.weight_apply, Finsupp.sum]
    generalize i.support = s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, w.map_pow,
        WithBot.coe_add, WithBot.coe_nsmul]
      exact add_le_add (nsmul_le_nsmul_right (hx j) _) ih

theorem mvGauss_mono {v w : LogValuation A Γ} {g h : σ → Γ} (hvw : v ≤ w) (hgh : g ≤ h) :
    v.mvGauss g ≤ w.mvGauss h := by
  rw [le_mvGauss_iff, comap_mvGauss_C]
  refine ⟨hvw, fun i => ?_⟩
  rw [mvGauss_X]
  exact WithBot.coe_le_coe.mpr (hgh i)

theorem mvGauss_map (f : B →+* A) (p : MvPolynomial σ B) :
    v.mvGauss g (MvPolynomial.map f p) = (v.comap f).mvGauss g p := by
  apply le_antisymm
  · rw [mvGauss_le_iff]
    intro i
    rw [coeff_map]
    exact (v.comap f).le_mvGauss g p i
  · rw [mvGauss_le_iff]
    intro i
    rw [comap_apply, ← coeff_map]
    exact v.le_mvGauss g (MvPolynomial.map f p) i

end MvPolynomial

end

end OAI.RingTheory.LogValuation
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_TranslatedGaussNorm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Gauss

open ABC.Witt ABC.Zero OAI.RingTheory MvPolynomial

variable {σ K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} (p : ℕ)

/-- Integral version of `wt`. -/
def wtNat (i : σ × Fin s) : ℕ := p ^ i.2.val

lemma cast_weight_wtNat (m : σ × Fin s →₀ ℕ) :
    (Finsupp.weight (wtNat p) m : ℝ) = Finsupp.weight (wt p) m := by
  unfold wt
  simp [← ABC.Witt.weight_natCast, wtNat]

/-- Log radius for each increment variable: `-p^j b` for slot `j`, enlarged to zero
from slot `n` on. -/
def radius (b : Γ) (n : ℕ) (i : σ × Fin s) : Γ :=
  if i.2.val < n then wtNat p i • (-b) else 0

lemma radius_nonpos {b : Γ} (hb : 0 ≤ b) (n : ℕ) (i : σ × Fin s) :
    radius p b n i ≤ 0 := by
  unfold radius
  split
  · rw [smul_neg, Left.neg_nonpos_iff]
    exact nsmul_nonneg hb _
  · exact le_rfl

lemma weight_radius_nonpos {b : Γ} (hb : 0 ≤ b) (n : ℕ) (m : σ × Fin s →₀ ℕ) :
    Finsupp.weight (radius p b n) m ≤ 0 := by
  simpa [ABC.Witt.weight_zero] using ABC.Witt.weight_mono (v := 0) (radius_nonpos p hb n) m

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
lemma weight_wtNat_smul (t : Γ) (m : σ × Fin s →₀ ℕ) :
    Finsupp.weight (fun i => wtNat p i • t) m = Finsupp.weight (wtNat p) m • t := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, mul_smul]

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
lemma weight_radius (b : Γ) (m : σ × Fin s →₀ ℕ) :
    Finsupp.weight (radius p b s) m = -(Finsupp.weight (wtNat p) m • b) := by
  have he : radius (σ := σ) p b s = fun i : σ × Fin s => wtNat p i • (-b) := by
    ext i
    rw [radius, ite_eq_left i.2.isLt]
  rw [he, weight_wtNat_smul, smul_neg]

variable [Fact p.Prime]

/-- Formal Witt translation into polynomials in increments. -/
def translate : WP σ s K →+* WP σ s (WP σ s K) :=
  (shift (p := p) wx).toRingHom.comp (map (algebraMap K _))

lemma degree_translate {f : WP σ s K} {d : ℝ} (hf : Deg (wt p) d f) :
    Deg (wt p) d (translate p f) :=
  (hf.map _).shift wx

lemma coeff_translate (m : σ × Fin s →₀ ℕ) (f : WP σ s K) :
    coeff m (translate p f) = invDeriv p m f := by
  unfold translate
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    ← waeval_invDeriv_self, ← map_invDeriv]
  rw [waeval, aeval_map_algebraMap]
  exact waeval_wx _

lemma translate_D (i : σ) (k : Fin s) (f : WP σ s K) :
    translate p (D p i k f) = D p i k (translate p f) := by
  simp [translate, D_apply, map_invDeriv, shift_invDeriv]

variable (v : LogValuation (WP σ s K) Γ) (b : Γ)

/-- Log Gauss norm after translation, enlarged from slot `n` on. -/
def μ (n : ℕ) : LogValuation (WP σ s K) Γ :=
  (v.mvGauss (radius p b n)).comap (translate p)

lemma μ_le {n : ℕ} {f : WP σ s K} {c : WithBot Γ} (hb : 0 ≤ b)
    (h : ∀ m, v (invDeriv p m f) ≤ c) :
    μ p v b n f ≤ c := by
  rw [μ, LogValuation.comap_apply, v.mvGauss_le_iff]
  intro m
  change v (coeff m (translate p f)) + _ ≤ _
  rw [coeff_translate]
  exact (add_le_of_nonpos_right (by exact_mod_cast weight_radius_nonpos p hb n m)).trans (h m)

lemma le_μ (n : ℕ) : v ≤ μ p v b n := by
  intro f
  simpa [μ, coeff_translate] using v.le_mvGauss (radius p b n) (translate p f) 0

lemma μ_enlarge (hb : 0 ≤ b) (n : ℕ) :
    μ p v b s ≤ μ p v b n := by
  have h : radius (σ := σ) (s := s) p b s ≤ radius p b n := by
    intro i
    by_cases hi : i.2.val < n
    · simp [radius, hi, i.2.isLt]
    · exact (radius_nonpos p hb s i).trans (by rw [radius, ite_eq_right hi])
  exact fun f => LogValuation.mvGauss_mono (v := v) le_rfl h (translate p f)

/-- Translation makes the log norm faithful, even if `v` is not:
one increment coefficient is a nonzero constant. -/
lemma μ_faithful (n : ℕ) : (μ p v b n).Faithful := by
  constructor
  intro f
  refine ⟨?_, fun h => h.symm ▸ (μ p v b n).map_zero⟩
  intro hv
  by_contra h
  obtain ⟨m, hm, hd⟩ := f.support.exists_max_image (Finsupp.weight (wt p))
    (support_nonempty.mpr h)
  have hf : Deg (wt p) (Finsupp.weight (wt p) m) f := hd
  have hm' := hf.invDeriv m
  rw [sub_self] at hm'
  rw [μ, LogValuation.comap_apply] at hv
  have he := v.le_mvGauss (radius p b n) (translate p f) m
  change v (coeff m (translate p f)) + _ ≤ _ at he
  rw [hv, coeff_translate, eq_constant_of_degree (wt_pos p) hm', constantCoeff_invDeriv,
    le_bot_iff, WithBot.add_eq_bot] at he
  exact (v.comap C).ne_bot (mem_support_iff.mp hm) (he.resolve_right WithBot.coe_ne_bot)

lemma degree_invDeriv {d : ℝ} {f : WP σ s K} (hf : Deg (wt p) d f)
    (m : σ × Fin s →₀ ℕ) : Deg (wt p) d (invDeriv p m f) :=
  (hf.invDeriv m).mono (sub_le_self _ (ABC.Witt.weight_nonneg (wt_nonneg p) m))

variable [NeZero s]

/-- Genericity of the bases in residue. -/
def BaseGeneric : Prop :=
  ∀ {g : MvPolynomial σ K}, g ≠ 0 → v (rename (fun i => (i, 0)) g) = 0

variable {v} in
lemma BaseGeneric.C_eq (hv : BaseGeneric v) {c : K} (hc : c ≠ 0) :
    v (C c) = 0 := by
  simpa using hv (g := C c) (C_ne_zero.mpr hc)

lemma μ_base (hv : BaseGeneric v) (hb : 0 ≤ b) {f : WP σ s K} {d : ℝ}
    (hd : d < (p : ℝ)) (hf : f ≠ 0) (hdeg : Deg (wt p) d f) (n : ℕ) :
    μ p v b n f = 0 := by
  have h0 (g : WP σ s K) (hg : g ≠ 0) (hg' : Deg (wt p) d g) : v g = 0 := by
    obtain ⟨r, rfl, -⟩ := hg'.exists_base hd
    exact hv (by rintro rfl; exact hg (map_zero _))
  apply le_antisymm
  · apply μ_le p v b hb
    intro m
    by_cases hm : invDeriv p m f = 0
    · simp [hm]
    · exact (h0 _ hm (degree_invDeriv p hdeg m)).le
  · exact (h0 f hf hdeg).ge.trans (le_μ p v b n f)

lemma trivial_mvGauss_le (hv : BaseGeneric v) {w : σ × Fin s → Γ} {c : WithBot Γ}
    {f : WP σ s K} (h : ∀ m ∈ f.support, ↑(Finsupp.weight w m) ≤ c) :
    (v.comap C).mvGauss w f ≤ c := by
  rw [LogValuation.mvGauss_apply]
  apply Finset.sup_le
  intro m hm
  rw [LogValuation.comap_apply, hv.C_eq (mem_support_iff.mp hm), zero_add]
  exact h m hm

omit [Fact p.Prime] in
lemma val_le_of_degree (hv : BaseGeneric v) {t : Γ} (ht : 0 ≤ t)
    (hX : ∀ i, v (X i) ≤ ↑(wtNat p i • t)) {f : WP σ s K} {d : ℕ}
    (hf : Deg (wt p) d f) : v f ≤ ↑(d • t) := by
  have h : v ≤ (v.comap C).mvGauss (fun i => wtNat p i • t) :=
    (LogValuation.le_mvGauss_iff _ _).mpr ⟨le_rfl, hX⟩
  refine (h f).trans (trivial_mvGauss_le v hv ?_)
  intro m hm
  rw [weight_wtNat_smul, WithBot.coe_le_coe]
  apply nsmul_le_nsmul_left ht
  rw [← Nat.cast_le (α := ℝ), cast_weight_wtNat]
  exact hf m hm

lemma μ_le_of_degree (hv : BaseGeneric v) (hb : 0 ≤ b) {t : Γ} (ht : 0 ≤ t)
    (hX : ∀ i, v (X i) ≤ ↑(wtNat p i • t)) {f : WP σ s K} {d : ℕ}
    (hf : Deg (wt p) d f) (n : ℕ) : μ p v b n f ≤ ↑(d • t) :=
  μ_le p v b hb fun m => val_le_of_degree p v hv ht hX (degree_invDeriv p hf m)

end OAI.NumberTheory.ABC.Effective.Line.Gauss
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_GaussDerivation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tangent action and recovering a large term

Two estimates:

* `μ_tangent` and `μ_free`: tangent operator costs are bounded by
  the negatives of the corresponding log radii. Translate the
  problem into one on the increment polynomial, reducing to
  operators on the increment variables.
* `μ_recover`: whenever the enlargement to slot level `k`
  increases the log norm of a low degree polynomial, some tangent in
  that slot retains the enlarged norm.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Gauss

open ABC.Witt ABC.Zero OAI.RingTheory MvPolynomial

variable {σ K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} (p : ℕ)

/-! ## Tangent action -/

/-- Operator log norm bound for a derivation with respect to a log Gauss norm:
enough to test on the variables. -/
lemma mvGauss_derivation_le {A : Type*} [CommRing A] (v : LogValuation A Γ)
    (w : σ → Γ) (δ : Derivation A (MvPolynomial σ A) (MvPolynomial σ A)) (c : Γ)
    (hw : ∀ i, v.mvGauss w (δ (X i)) ≤ ↑(w i) + ↑c) (f : MvPolynomial σ A) :
    v.mvGauss w (δ f) ≤ v.mvGauss w f + ↑c := by
  let P (g) := v.mvGauss w (δ g) ≤ v.mvGauss w g + ↑c
  have hm (m : σ →₀ ℕ) (a : A) : P (monomial m a) := by
    refine induction_on_monomial (motive := P) ?_ ?_ _ _
    · intro x
      have hx : δ (C x) = 0 := δ.map_algebraMap x
      simp [P, hx]
    · intro g i hg
      unfold P
      rw [δ.leibniz]
      refine ((v.mvGauss w).map_add _ _).trans (max_le ?_ ?_)
      · rw [smul_eq_mul, LogValuation.map_mul, LogValuation.map_mul, v.mvGauss_X, add_assoc]
        exact add_le_add le_rfl (hw i)
      · rw [smul_eq_mul, LogValuation.map_mul, mul_comm g, LogValuation.map_mul, add_assoc]
        exact add_le_add le_rfl hg
  conv_lhs => rw [as_sum f, map_sum]
  apply LogValuation.map_sum_le
  intro m _
  refine (hm _ _).trans (add_le_add ?_ le_rfl)
  rw [LogValuation.mvGauss_monomial]
  exact v.le_mvGauss w f m

variable [Fact p.Prime] [NeZero s] (v : LogValuation (WP σ s K) Γ) (b : Γ)

lemma tangent_aux (hv : BaseGeneric v)
    (i : σ) (k : Fin s) (n : ℕ) (c : Γ)
    (hc : ∀ (x : σ × Fin s) (m : σ × Fin s →₀ ℕ),
      Finsupp.weight (wtNat p) m + p ^ k.val = wtNat p x →
      Finsupp.weight (radius p b n) m ≤ radius p b n x + c)
    (f : WP σ s K) :
    μ p v b n (D p i k f) ≤ μ p v b n f + ↑c := by
  simp only [μ, LogValuation.comap_apply, translate_D]
  apply mvGauss_derivation_le
  intro x
  have he : D (R := WP σ s K) p i k (X x) =
      map C (D p i k (X x : WP σ s K)) := by
    rw [D_apply, D_apply, map_invDeriv, map_X]
  rw [he, LogValuation.mvGauss_map]
  refine trivial_mvGauss_le v hv ?_
  intro m hm
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  apply hc
  have hX : Homog (wt p) ((p : ℝ) ^ x.2.val) (X x : WP σ s K) := Homog.X rfl
  have hm' := hX.invDeriv (Finsupp.single (i, k) 1) m hm
  rw [Finsupp.weight_single, one_smul, eq_sub_iff_add_eq] at hm'
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_add, cast_weight_wtNat]
  simpa [wt, wtNat] using hm'

lemma μ_tangent (hv : BaseGeneric v) (i : σ) (k : Fin s) (f : WP σ s K) :
    μ p v b s (D p i k f) ≤ μ p v b s f + ↑(p ^ k.val • b) := by
  apply tangent_aux p v b hv
  intro x m he
  rw [weight_radius, radius, ite_eq_left x.2.isLt, ← he, smul_neg, add_nsmul, neg_add,
    add_assoc, neg_add_cancel, add_zero]

lemma μ_free (hv : BaseGeneric v) (hb : 0 ≤ b) (i : σ) (k : Fin s) (f : WP σ s K) :
    μ p v b k.val (D p i k f) ≤ μ p v b k.val f := by
  refine (tangent_aux p v b hv i k k.val 0 ?_ f).trans (by simp)
  intro x m he
  have hk : p ^ k.val ≤ p ^ x.2.val := (Nat.le_add_left _ _).trans_eq he
  have hk' := (pow_right_strictMono₀ (Fact.out (p := p.Prime)).one_lt).le_iff_le.mp hk
  conv_rhs => rw [radius, ite_eq_right (not_lt.mpr hk'), add_zero]
  exact weight_radius_nonpos p hb k.val m

/-! ## Recovery -/

omit [Fact p.Prime] in
lemma le_mvGauss_pderiv [CharP K p] (hv : BaseGeneric v)
    (g : WP σ s (WP σ s K)) (x : σ × Fin s) {m : σ × Fin s →₀ ℕ}
    (w : σ × Fin s → Γ) (hne : m x ≠ 0) (hlt : m x < p) (hx : w x = 0) :
    v (coeff m g) + ↑(Finsupp.weight w m) ≤
      v.mvGauss w (pderiv x g) := by
  have h := v.le_mvGauss w (pderiv x g) (m - Finsupp.single x 1)
  have he := Finsupp.sub_add_single_one_cancel hne
  have ew := Finsupp.weight_sub_single_add (w := w) hne
  rw [hx, add_zero] at ew
  rw [coeff_pderiv, he, ew, v.map_mul, ← Nat.cast_add_one] at h
  have en := DFunLike.congr_fun he x
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at en
  have hn : (m x : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun hd => hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)
  have hz : v (m x) = 0 := by simpa using hv.C_eq hn
  rwa [en, hz, add_zero] at h

lemma recover_aux [CharP K p] (hv : BaseGeneric v) (k : Fin s)
    {g : WP σ s (WP σ s K)} {d : ℝ}
    (hg : Deg (wt p) d g) (hd : d < (p : ℝ) ^ (k.val + 1))
    (h : v.mvGauss (radius p b s) g < v.mvGauss (radius p b k.val) g) :
    ∃ i, v.mvGauss (radius p b k.val) g ≤
      v.mvGauss (radius p b k.val) (D p i k g) := by
  classical
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  have hvar : ∀ x ∈ g.vars, x.2 ≤ k := by
    intro x hx
    have hlt : (p : ℝ) ^ x.2.val < _ :=
      (hg.le_of_mem_vars (wt_nonneg p) hx).trans_lt hd
    exact Fin.le_def.mpr (Nat.lt_succ_iff.mp ((pow_right_strictMono₀ hp).lt_iff_lt.mp hlt))
  have hpderiv (i : σ) : D p i k g = pderiv (i, k) g := by
    apply derivation_eq_of_forall_mem_vars
    rintro ⟨i', j⟩ hx
    rw [D_X p _ _ _ _ (hvar _ hx), pderiv_X, Pi.single_apply]
  obtain ⟨m, hm, he⟩ := v.exists_mem_eq_mvGauss (radius p b k.val)
    (p := g) (by rintro rfl; simp at h)
  obtain ⟨i, hi⟩ : ∃ i, m (i, k) ≠ 0 := by
    by_contra! hn
    have ew : Finsupp.weight (radius p b k.val) m = Finsupp.weight (radius p b s) m := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply]
      apply Finsupp.sum_congr
      rintro ⟨i, j⟩ hj
      have hjk : j < k := (hvar _ ((mem_vars_iff_mem_support _).mpr ⟨m, hm, hj⟩)).lt_of_ne (by
        rintro rfl
        exact (Finsupp.mem_support_iff.mp hj) (hn i))
      rw [radius, radius, ite_eq_left (Fin.lt_def.mp hjk), ite_eq_left j.isLt]
    rw [ew] at he
    exact h.not_ge (he.ge.trans (v.le_mvGauss _ _ m))
  refine ⟨i, ?_⟩
  rw [← he, hpderiv]
  refine le_mvGauss_pderiv p v hv g (i, k) _ hi ?_ (by simp [radius])
  have hlt := (ABC.Witt.nsmul_le_weight (wt_nonneg p) m (i, k)).trans_lt
    ((hg m hm).trans_lt hd)
  rw [wt, nsmul_eq_mul, pow_succ'] at hlt
  have e : (m (i, k) : ℝ) < p :=
    lt_of_mul_lt_mul_right hlt (by positivity)
  exact_mod_cast e

lemma μ_recover [CharP K p] (hv : BaseGeneric v) (k : Fin s)
    {f : WP σ s K} {L : ℕ} (hL : L < p)
    (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f)
    (h : μ p v b s f < μ p v b k.val f) :
    ∃ i, μ p v b k.val f ≤ μ p v b k.val (D p i k f) := by
  simp only [μ, LogValuation.comap_apply, translate_D]
  refine recover_aux p v b hv k (degree_translate p hd) ?_ h
  rw [pow_succ']
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hL) (by positivity)

end OAI.NumberTheory.ABC.Effective.Line.Gauss
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_GenericSpan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Identity over the generic base (statement)

Instead of passing to a ratio first, use all base coordinates as coefficient
variables. We will apply with two Witt variables.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Span
open ABC.Witt MvPolynomial

/-- Polynomial algebra in the base coordinates only. -/
def base (σ : Type*) (s : ℕ) [NeZero s] (K : Type*) [CommSemiring K] :
    Subalgebra K (MvPolynomial (σ × Fin s) K) :=
  (rename (fun i => (i, 0))).range

/-- Over the generic base the products of generators span 1; even products with
lengths packed in a short window beginning at a Frobenius power. Stated after
clearing denominators (span over the base polynomial algebra). -/
def Identity (σ : Type) (s T p : ℕ) [NeZero s] : Prop :=
  ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    (y : σ) (G : Set (WP σ s K))
    {f : WP σ s K} (_ : f ≠ 0) (_ : Deg (wt p) (T * (p : ℝ) ^ (s-1)) f)
    (_ : ∀ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s-1) → ∀ j : σ × Fin s, ∃ n : ℕ,
      X (y, 0) ^ n * X j ^ (p ^ (s-1-j.2.val)) * invDeriv p m f ∈ G)
    (S : ℕ),
    ∃ (n : ℕ) (h : WP σ s K), h ≠ 0 ∧ h ∈ base σ s K ∧
      h ∈ Submodule.span (base σ s K) {g | ∃ l : List (WP σ s K),
        (∀ a ∈ l, a ∈ G) ∧ p ^ n ≤ l.length ∧ S * l.length ≤ (S+1) * p ^ n ∧ g = l.prod}

end OAI.NumberTheory.ABC.Effective.Line.Span
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_TangentSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {a f : WP σ s K} {k : Fin s}

variable (p) in
/-- Lower element at level `k`. -/
@[expose] def Lower (k : Fin s) (a : WP σ s K) : Prop :=
  ∀ i, D p i k a = 0

variable (p) in
/-- Compose tangent derivatives at a fixed level. -/
def word (k : Fin s) : List σ → (WP σ s K →ₗ[K] WP σ s K)
  | [] => LinearMap.id
  | i :: w => (D p i k).toLinearMap.comp (word k w)

variable (p) in
/-- Support bound for tangent derivatives at a fixed level. -/
@[expose] def Supported (k : Fin s) (T : Finset (List σ)) (f : WP σ s K) : Prop :=
  ∀ w ∉ T, word p k w f = 0

variable {d : ℝ}

/-- Standard support bound at degree `L * p^k`. -/
def words (σ : Type) [Finite σ] (L : ℕ) : Finset (List σ) :=
  (List.finite_length_le σ L).toFinset

end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_ValuationBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

open Filter

/-- Minimal data and properties of the log norms used by the argument.

In `recover`, if increasing the radii raised the norm of the (low degree)
polynomial, we can witness the increase only on a monomial using a level-`k`
slot. Thus one level-`k` tangent derivative retains full norm. -/
structure Data (σ : Type) (s M p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] where
  t : WithBot Γ
  nonneg : 0 ≤ t
  μ : ℕ → LogValuation (WP σ s K) Γ
  faithful (n : ℕ) : (μ n).Faithful
  enlarge (k : Fin s) : μ s ≤ μ k.val
  slot (n : ℕ) (x : σ × Fin s) : μ n (MvPolynomial.X x) ≤ (p ^ x.2.val) • t
  tangent (i : σ) (k : Fin s) (f) : μ s (D p i k f) ≤ μ s f + (M * p ^ k.val) • t
  free (i : σ) (k : Fin s) (f) : μ k.val (D p i k f) ≤ μ k.val f
  base {f} {L : ℕ} (hL : L < p) (hf : f ≠ 0) (hd : Deg (wt p) L f) :
    0 ≤ μ s f ∧ μ 0 f ≤ 0
  recover (k : Fin s) {f} {L : ℕ} (hL : L < p)
      (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f) (h : μ s f < μ k.val f) :
    ∃ i, μ k.val f ≤ μ k.val (D p i k f)

/-- Valued estimate: lower bound and comparison, uniformly for large primes. -/
def Estimate : Prop :=
  ∀ (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] (M L : ℕ) (k : Fin s),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K} [Field K] [CharP K p] [PerfectRing K p]
      {Γ} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
      (g : Data σ s M p K Γ) {f}, f ≠ 0 → Deg (wt p) (L * (p : ℝ) ^ k.val) f →
        max 0 (g.μ k.val f) ≤ g.μ s f + (p ^ k.val) • g.t

end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_Saturation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Saturation and a determinant step

Here and in the upper-level argument let:

* `j`, `k` be two levels; eventually `k = j + 1`;
* `δ` be a fixed tangent derivative at level `j`;
* `v = μ s` be the ordinary log norm;
* `v⁺ = μ j` be the enlarged log norm at level `j`, so `δ` is
  non-expansive in `v⁺`;
* "lower" mean killed by all tangent derivatives at level `k`.

Make explicit a saturation under `δ` and certain linear operations;
we'll prove that it preserves a `v` bound up to a small error. This is
important because using the crude `v` estimate on each differentiation
separately would cost too much in total.

Key algebraic step: if `L` is a word at `k` and `Lf` nonzero lower, and
`h` is in the saturation of `f`, then

`(Lf) h - (Lh) f`

is in the saturation of

`(Lf) (δf) - δ(Lf) f`.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s} {i : σ}
variable {f h : WP σ s K}

attribute [local instance] Data.faithful
local notation "v⁺" => g.μ j.val
local notation "δ" => D p i j

variable (g j k i f) in
/-- Syntactic saturation under the derivative and linear combinations with lower
coefficients (quotients with common denominator allowed
provided the result is polynomial) that have `v⁺ ≤ 0`. -/
inductive Sat : WP σ s K → Prop
  | self : Sat f
  | tangent {x} : Sat x → Sat (δ x)
  | combine {u b c x y z} :
      Sat x → Sat y →
      Lower p k u → Lower p k b → Lower p k c →
      u ≠ 0 → v⁺ b ≤ v⁺ u → v⁺ c ≤ v⁺ u → u * z = b * x + c * y →
      Sat z

end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_Statement
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt ABC.Vanishing Filter

def Nonvanishing : Prop :=
  ∀ {ε : ℝ} {s T : ℕ} [NeZero s], 0 < ε → ε ≤ 1/100 →
    40 ≤ ε * Real.log s → 2 ≤ s → s^6 + 2 ≤ T →
    ∀ᶠ p : ℕ in atTop,
      ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : Fin 3 → Matrix (Fin 2) (Fin 2) (Witt.W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (Witt.W p s K), c i * d = 1) →
        ∀ x y : Witt.W p s K, W.base y ≠ 0 →
        (∀ i, W.base (c i 0 1) - W.base x / W.base y * W.base (c i 1 1) ≠ 0) →
        ∃ f, TargetGood ε (T * (p:ℝ)^(s-1)) c f ∧ waeval ![x,y] f ≠ 0

end OAI.NumberTheory.ABC.Effective.Line
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_Specialization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Specialize

open ABC.Witt ABC.Vanishing ABC.Count MvPolynomial Filter

variable {K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
  {c : Fin 3 → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
  {ε : ℝ} {T : ℕ}

local notation "R" => WP (Fin 2) s K

variable (c ε) in
/-- Space at weight B, with directional vanishing at nominal scale D less loss L. -/
def forms (B D L : ℕ) : Submodule K R where
  carrier := {f | Homog (wt p) B f ∧ Loss p ε D L c f}
  zero_mem' := ⟨Homog.zero, Loss.zero⟩
  add_mem' h g := ⟨h.1.add g.1, Loss.add h.2 g.2⟩
  smul_mem' a _ h := ⟨h.1.smul a, by rw [← C_mul']; exact Loss.mul_left h.2 _⟩

variable {B D L : ℕ} {f : WP (Fin 2) s K}

def slot (p : ℕ) (i : Fin 2 × Fin s) := p ^ i.2.val

end OAI.NumberTheory.ABC.Effective.Line.Specialize
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_ValuationInduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The upper-level induction step

Assuming the log norm estimates for lower polynomials at suitable scale,
show saturation has small cost even in the ordinary log norm, by induction
on the number of words. Since iterating `δ` advances to level `k`, this
controls every level-`k` tangent derivative.

A final application to terminal words achieves both log norm estimates at level `k`.
-/

section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s} {i : σ}
variable {a f h : WP σ s K}

attribute [local instance] Data.faithful
local notation "v" => g.μ s
local notation "v⁺" => g.μ j.val

variable {c : WithBot Γ} {d : ℝ}

variable (g j k) in
/-- Estimates needed on lower elements, up to degree `d`, with error `c` at
least the cost of differentiation `δ`. -/
structure Stable (d : ℝ) (c : WithBot Γ) : Prop where
  cheap : (M * p ^ j.val) • g.t ≤ c
  lower {a : WP σ s K} (ha : Lower p k a) (hd : Deg (wt p) d a) (hne : a ≠ 0) :
    max 0 (v⁺ a) ≤ v a + c

end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_ValuedZeroEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Fintype σ] [Field K]
variable {s p : ℕ} [NeZero s] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s}

attribute [local instance] Data.faithful
local notation "v" => g.μ s
local notation "v⁺" => g.μ j.val

variable (g j) in
/-- The desired bound at one level, for a given degree parameter. -/
def Bound (L : ℕ) : Prop :=
  ∀ ⦃f⦄, f ≠ 0 → Deg (wt p) (L * (p : ℝ) ^ j.val) f →
    max 0 (v⁺ f) ≤ v f + (p ^ j.val) • g.t

open Filter

end OAI.NumberTheory.ABC.Effective.Line.Valued
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Price_Obstruction
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC

/-- Incompatibility of decoding, saving at one target and a supply
of cheaper congruent replacements. -/
def Obstruction : Prop :=
  ∀ (p : Params) {K : Type} [Field K] [NumberField K] (d : Cost.Data K p.σ p.Label),
    Controlled p d.toLooseProbeData →
    Real.log (Fintype.card d.D) ≤ p.H ^ 3 →
    (∀ ℓ : p.primes, ∀ j, Transport.red ℓ (d.R (some ℓ) j) = Transport.red ℓ (d.R none j)) →
    (∀ f : Fin p.σ.N → p.Label, (d.restrict f).Decodable) →
    False

end OAI.NumberTheory.ABC.Effective.Price
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_Base
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The inputs at the rational end of the proof

This file fixes notation for classical abc triples and for a minimal set of
parameters used in the finite list argument (§4). -/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

/-- A primitive abc triple, with the smaller summand first. -/
structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  apos : 0 < a
  ab : a ≤ b
  add : a + b = c
  cop : a.Coprime b

namespace Triple
variable (t : Triple)

/-- Enumerate the entries from 0. -/
def val : Fin 3 → ℕ := ![t.a, t.b, t.c]

/-- Logarithmic height -/
def H : ℝ := Real.log t.c

/-- Log of the radical of the triple -/
def R : ℝ := Real.log (radical (t.a * t.b * t.c))

end Triple

/-- Shared §4 scales. `eps` denotes ε in the auxiliary estimates, i.e.
η / 100 where η is the assumed defect in the radical.
`s` is the Witt length and `k` controls the number of digits. -/
structure Param where
  eps : ℝ
  s : ℕ
  k : ℕ
  epos : 0 < eps
  ele : eps ≤ 1 / 100
  sbig : 40 ≤ eps * Real.log s
  klim : (s : ℝ) ^ 10 ≤ k

namespace Param
variable (P : Param)

/-- Fractional agreement radius -/
def rho : ℝ := 1 / (P.s : ℝ) ^ 3

/-- Cutoff used in grouping prime powers -/
def E : ℕ := ⌈3 / P.eps⌉₊

/-- An exceptional triple above the initial height threshold -/
def Bad (t : Triple) : Prop :=
  (P.k : ℝ) ^ 3 ≤ t.H ∧ t.R ≤ (1 - 100 * P.eps) * t.H

end Param

end OAI.NumberTheory.ABC.Rational
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Rational_Case
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Target case

Package a hypothetical violation of the strong inequality at large height,
together with parameters for the rational digit forms (`Param`) and the
one-target criterion (`Params`).
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Rational

open ABC.Rational

/-- One target, scales chosen. -/
structure Case extends Params where
  ε : ℝ
  t : Triple
  εpos : 0 < ε
  εle : ε ≤ 1 / 100
  init : 40 ≤ ε * Real.log s
  H_target : H = t.H
  deficit : t.R ≤ (1 - 100 * ε) * t.H

namespace Case
variable (C : Case)

def param : Param where
  eps := C.ε
  s := C.s
  k := C.k
  epos := C.εpos
  ele := C.εle
  sbig := C.init
  klim := by exact (pow_le_pow_right₀ C.one_le_s (by decide : 10 ≤ 300)).trans C.s_pow

end Case
end OAI.NumberTheory.ABC.Effective.Rational
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_PolyAction_Defs
attribute [-simp] _root_.Finsupp.degree_sumElim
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

/-- Index of monomials in `σ` of degree at most `d`. -/
@[ext]
structure Mon (σ : Type*) (d : ℕ) where
  val : σ →₀ ℕ
  le : val.degree ≤ d

variable {σ τ : Type*} {d : ℕ}

namespace Mon

instance instZero : Zero (Mon σ d) := ⟨⟨0, by simp⟩⟩

@[simp] lemma val_zero : (0 : Mon σ d).val = 0 := rfl

theorem val_injective : Function.Injective (@val σ d) := fun _ _ => Mon.ext

def equivSubtype : Mon σ d ≃ {v : σ →₀ ℕ | v.degree ≤ d} where
  toFun m := ⟨m.val, m.le⟩
  invFun v := ⟨v.val, v.property⟩

instance instFintypeOfFinite [Finite σ] : Fintype (Mon σ d) :=
  letI := (Finsupp.finite_of_degree_le (σ := σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm

instance instDecidableEq [DecidableEq σ] : DecidableEq (Mon σ d) :=
  val_injective.decidableEq

end Mon

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_MvPolynomial_Hasse
attribute [-simp] _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hasse derivatives of multivariate polynomials

General-purpose API for Taylor expansion in several variables over an
arbitrary commutative semiring. Includes the multi-index binomial coefficients
`Finsupp.choose`.

* `MvPolynomial.hasseSeries`: universal expansion `p ↦ p(X + Y)`.
* `MvPolynomial.hasse k`: the `Y^k` coefficient, as a linear map. Explicit
  formulas `hasse_monomial`, `coeff_hasse`, `hasse_mul`, `hasse_hasse`.
* `MvPolynomial.eval₂Hom_add_vars`: Taylor expansion at arbitrary values in
  a commutative semiring.
* `MvPolynomial.translate`: translation of variables by a constant vector;
  coefficients via Hasse derivatives.
-/

section
noncomputable section

variable {σ : Type*}

namespace Finsupp

/-- Induct on multi-indices one coordinate increment at a time. -/
@[elab_as_elim] theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm

/-- The product of the coordinatewise binomial coefficients.
In particular, zero unless `k ≤ n`. -/
def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose

variable (n k : σ →₀ ℕ)

@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]

end Finsupp

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

/-- `hasseSeries p` is `p(X + Y)` as a polynomial in `Y` with coefficients
polynomials in `X`. -/
def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i

@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..

@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..

/-- The multivariate Hasse derivative indexed by `k`. -/
def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap

@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl

@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff

section Translate

/-- Translate the variables by a constant vector. -/
def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i

variable (a b : σ → R)

@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..

@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..

@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp

end Translate

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_Form
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.Transcendence.PolyAction MvPolynomial

variable {σ : Type} {E : ℕ}

/-- Exponent indexed by `x`, ranging from 1 through E. -/
def powIdx (x : Fin E) : ℕ := x.val + 1

/-- Factorized expressions for three entries. -/
structure Form (σ : Type) (E : ℕ) where
  /-- Factors, indexed by entry and exponent respectively. -/
  g : Fin 3 → Fin E → MvPolynomial σ ℤ
  /-- Outgoing degree budgets, bounding total degree for each factor. -/
  n : Fin 3 → Fin E → ℕ
  /-- Global degree budget, bounding the sum over factors for each entry. -/
  K : ℕ
  deg : ∀ ℓ x, (g ℓ x).totalDegree ≤ n ℓ x
  bound : ∀ ℓ, ∑ x, powIdx x * n ℓ x ≤ K

/-- Multiplicity budget from Witt vanishing. -/
def quota (ε : ℝ) (T : ℕ) (x : Fin E) : ℕ :=
  ⌊T * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x)⌋₊

/-- Reduced multiplicity after reserving copies for separating Taylor coordinates. -/
def quota' (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota ε T x - 2 * J

namespace Form

variable (F : Form σ E) (ε : ℝ) (T J : ℕ)

/-- Polynomial for entry `ℓ`. -/
def a (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ powIdx x

/-- Degree budget per entry. -/
def k (ℓ : Fin 3) : ℕ :=
  ∑ x, powIdx x * F.n ℓ x

/-- Substitution budget; reduced for the first entry. -/
def mu (ε : ℝ) (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.K - ((F.K : ℝ) - F.k 0) * (1/2 - ε)
  else F.K

/-- Product furnishing divisibility savings for one probe block. -/
def h (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ quota' ε T J x

/-- Degree budget for `h`; accounts full budget of each factor even if oversized. -/
def degH (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ∑ x, quota' ε T J x * F.n ℓ x

/-- Degree budget for multiples of `h` (degree in the complementary factor).
Allows slack for normalization at a target. -/
def L (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ⌈F.mu ε ℓ * T - F.degH ε T J ℓ⌉₊ + T

/-- Probe row index, with a block for each entry. -/
abbrev Row (ε : ℝ) (T J : ℕ) : Type := Σ ℓ : Fin 3, Mon σ (F.L ε T J ℓ)

/-- Integral probe at a label point, supported in the row block `ℓ`.
Columns are Taylor coefficients through order J. -/
def S (ε : ℝ) (T J : ℕ) (z : σ → ℤ) (ℓ : Fin 3) :
    Matrix (F.Row ε T J) (Mon σ J) ℤ :=
  .of fun r j =>
    if r.1 = ℓ then
      (translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
    else 0

end Form

end OAI.NumberTheory.ABC.Rational
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_Saving
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic input on a triple of integer probes

`Saving s` exhibits divisibility savings: each of the three matrices has
a common positive integer divisor; the three divisors can be chosen
pairwise coprime, and their product exceeds (or matches) the archimedean
cost of the first matrix by a factor of at least `exp s`.

We use this *elementary* input in §4 ("Integral probes and the balance
of norms"). The transfer to the places of a number field happens later,
in the proof of `IntegerObstruction`.
-/

section

namespace OAI.NumberTheory.ABC.Rational

variable {Row Col : Type*}

def Saving (s : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d : Fin 3 → ℕ, (∀ i, 0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c, (d i : ℤ) ∣ M i r c) ∧
    (∀ r c, |(M 0 r c : ℝ)| ≤ Real.exp ((∑ i, Real.log (d i : ℝ)) - s))

/-- Also requiring a crude size bound for each matrix, and row support
disjointness for the first vs each of the other probes. -/
def GoodProbe (saving height : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c : ℝ)| ≤ Real.exp (3 * height)) ∧
  Saving saving M ∧
  (∀ i ≠ 0, ∀ r c c', M 0 r c * M i r c' = 0)

end OAI.NumberTheory.ABC.Rational
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_Probe
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Statement for the arithmetic of the probes (§§4.2–3)

This interface packages the arithmetic estimates for a *single* bad
triple, with only a finite range of choices for its form. To use it on
a list, take a sublist with constant code (digit counts).

The certificate condition for the obstruction isn't included here:
it will be proved separately for the explicit Taylor-coefficient
matrices `Form.S`, assuming evaluations give the triple as specified
below, plus a suitable target.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

namespace Param
variable (P : Param)

/-- Records digit counts minus one for each factor. -/
abbrev Code : Type := Fin 3 → Fin P.E → Fin (P.k + 1)

/-- Variables: base and digits for each factor.
We pad to fixed length independently of the code. -/
abbrev Axis : Type := Option (Fin 3 × Fin P.E × Fin (P.k + 1))

/-- Ordinary Taylor order for probe columns. -/
def J (T : ℕ) : ℕ := ⌊P.rho * T⌋₊

/-- Row/column dimension and aspect bounds, for any code. -/
structure Fits (F : Form P.Axis P.E) (T : ℕ) : Prop where
  row : Fintype.card (F.Row P.eps T (P.J T)) ≤ T ^ (P.k ^ 5)
  col : Fintype.card (Mon P.Axis (P.J T)) ≤ T ^ (P.k ^ 5)
  aspect : Real.log (Fintype.card (F.Row P.eps T (P.J T))) ≤
    (P.k : ℝ)^5 + Real.log (Fintype.card (Mon P.Axis (P.J T)))

end Param

end OAI.NumberTheory.ABC.Rational
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_ProbesDigits
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit polynomials

A nonnegative integer below exp(n h) can be recovered by an integer
polynomial of degree budget n on inputs of size at most exp(h) + 1,
using distinct coordinates for the base and digits respectively,
with base ⌈exp h⌉ and n digits. The same polynomial works for all h
and all such integers, and its coefficient 1-norm is at most n.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

namespace Digits

open MvPolynomial Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type*} {n : ℕ}

/-- Read a number from base and digit coordinates, units digit first. -/
def poly (b : σ) (d : Fin n → σ) : MvPolynomial σ ℤ :=
  ∑ j, X (d j) * X b ^ j.val

lemma degree (b : σ) (d : Fin n → σ) :
    (poly b d).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul ..).trans
    ((add_le_add le_rfl (totalDegree_pow ..)).trans ?_)
  rw [totalDegree_X, totalDegree_X, mul_one, add_comm]
  exact j.isLt

def base (h : ℝ) : ℕ := ⌈exp h⌉₊

end Digits

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_ProbesCodes
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial forms determined by the codes

The code specifies the number of digits for each factor. This alone
determines our polynomials. For the coarse degree bound we don't even
need that the code actually comes from some triple.

Here we also collect a few numerical facts about the parameters.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

variable (P : Param)

variable {P} (c : P.Code)

/-- Number of digits assigned to a factor. -/
def len (ℓ : Fin 3) (x : Fin P.E) : ℕ :=
  (c ℓ x).val + 1

lemma len_le (ℓ) (x) : len c ℓ x ≤ P.k + 1 := (c ℓ x).isLt

/-- Coordinate for each of its digits (`none` is used for the base). -/
def coord (ℓ) (x) (j : Fin (len c ℓ x)) : P.Axis :=
  some (ℓ, x, Fin.castLE (len_le c ℓ x) j)

/-- The form for this code. -/
def digitForm : Form P.Axis P.E where
  g ℓ x := Digits.poly none (coord c ℓ x)
  n := len c
  K := Finset.univ.sup' Finset.univ_nonempty (fun ℓ => ∑ x, powIdx x * len c ℓ x)
  deg _ _ := Digits.degree _ _
  bound ℓ := Finset.le_sup' (fun i => ∑ x, powIdx x * len c i x) (Finset.mem_univ ℓ)

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_ProbesGrouping
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grouping factors by exponent

For an integer entry we need a factorization whose exponents are
between 1 and E, with the sum of logs of the bases paid for roughly
by log rad(entry). We first prove the multiplicative lemma in a form
that can equally be applied e.g. to ideals.

See §4.2 of the manuscript.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open Finset

variable {E : ℕ}

open Real (log)

/-- Bounded-exponent factorization with controlled cost. -/
structure Factors (E n : ℕ) where
  g : Fin E → ℕ
  pos : ∀ x, 0 < g x
  prod_pow : ∏ x, g x ^ powIdx x = n
  overhead : ∑ x, log (g x) ≤ log (radical n) + log n / E

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_ProbesRecord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding an abc triple

Factor the three entries; choose digit counts from the logs of the
resulting factors (at most one overhead digit past the real-valued
target for each); then recover the entries by evaluating at base and
digit coordinates.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open MvPolynomial Real

variable (P : Param) (t : Triple)

/-- Height budget per digit, before small additive losses. -/
def step : ℝ := t.H / P.k

/-- Data of factors and a code-point pair encoding them cost-efficiently. -/
structure Record where
  c : P.Code
  z : P.Axis → ℤ
  factor : ∀ ℓ, Factors P.E (t.val ℓ)
  eval_g : ∀ ℓ x, eval z ((digitForm c).g ℓ x) = (factor ℓ).g x
  z_bound : ∀ i, |(z i : ℝ)| ≤ exp (step P t) + 1
  cost : ∀ ℓ x,
    (digitForm c).n ℓ x * step P t ≤ log ((factor ℓ).g x) + step P t

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Rational_Replacement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Rational

open ABC.Rational Probes MvPolynomial Real

/-- The integer assignment gives an exact sum with three nonzero entries. -/
@[expose] def IsLabel {σ : Type} {E : ℕ} (F : Form σ E) (y : σ → ℤ) : Prop :=
  (eval y (F.a 0) + eval y (F.a 1) = eval y (F.a 2)) ∧
    ∀ i, eval y (F.a i) ≠ 0

/-! ### Restoring the relation by small multipliers -/

/-! ### Scaling one block of digits -/

/-! ### Building the replacement -/

end OAI.NumberTheory.ABC.Effective.Rational
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Statement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective abc and the optimal multiplier

The constants are those of Theorem A of OpenAI, *Effective abc and exceptional
hypersurfaces for higher sums*. The strict logarithmic inequality is the
positive integer case of Theorem B in dimension two.

For any positive numerator and denominator, the theorem gives a finite search for
the optimal multiplier and every triple attaining it. The search returns
the exact rational q-th power of the multiplier, where q is the input
denominator. Integer roots then give dyadic approximations at any precision.

The explicit cutoff is extremely large. Keep it symbolic during elaboration.
-/

section

namespace OAI.NumberTheory.ABC.Effective

/-! ## Constants -/

/-- The d = 2 case of Theorem B with exceptional polynomial 1,
specialized to positive integers as needed for Theorem A. -/
def LogRadicalBound : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c))

/-! ## The optimum -/

/-! ## Algorithm -/

/-- Compute the cutoff for δ = p/q. -/
def threshold (p q : ℕ) : ℕ :=
  let e := (64000 * (q + 2 * p) + p - 1) / p
  let s0 := 2 ^ e
  let k0 := 2 ^ (s0 ^ 50)
  let h0 := 2 ^ (k0 ^ 3)
  3 ^ h0

/-- Admissible triples up to a strict cutoff on c. -/
def candidates (n : ℕ) : List RawTriple :=
  let r := List.range n
  let ts := r.flatMap (fun a => r.map (fun b => (a, b, a + b)))
  ts.filter (fun t => decide (Admissible t ∧ t.2.2 < n))

/-- Integer powers to represent the q-th power of a ratio. -/
def powerCode (p q : ℕ) (t : RawTriple) : ℕ × ℕ :=
  (t.2.2 ^ q, radical (t.1 * t.2.1 * t.2.2) ^ (p + q))

/-- Test if the ratio for t is at most that for u. -/
def compareLE (p q : ℕ) (t u : RawTriple) : Bool :=
  let x := powerCode p q t
  let y := powerCode p q u
  decide (x.1 * y.2 ≤ y.1 * x.2)

/-- Enumerate all maximizing triples. -/
def winners (p q : ℕ) : List RawTriple :=
  let cs := candidates (threshold p q)
  cs.filter (fun t => cs.all (fun u => compareLE p q u t))

/-- A fraction representing the q-th power of the optimum. -/
def maximumPower (p q : ℕ) : ℕ × ℕ :=
  powerCode p q ((winners p q).headD (1, 1, 2))

/-- Dyadic approximation numerator at precision n. -/
def dyadic (q : ℕ) (v : ℕ × ℕ) (n : ℕ) : ℕ :=
  Nat.nthRoot q (v.1 * (2 ^ n) ^ q / v.2)

/-- Theorem A with the strict comparison and the effective optimal multiplier. -/
structure EffectiveBound : Prop where
  /-- The explicit bound. -/
  bound : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ, 0 < a → 0 < b →
      a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)
  /-- Beyond or at the threshold. -/
  strict : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ, Admissible (a, b, c) →
      cutoff δ ≤ c → ratio δ (a, b, c) < ratio δ (1, 1, 2)
  /-- The least multiplier is the finite maximum. -/
  optimal : ∀ δ : ℝ, 0 < δ →
      (cut δ).Finite ∧ 0 < optimum δ ∧
      IsLeast (multipliers δ) (optimum δ) ∧
      IsGreatest (ratio δ '' cut δ) (optimum δ)
  /-- Input convention covers all positive rationals. -/
  inputs : ∀ δ : ℚ, 0 < δ →
      0 < δ.num.natAbs ∧ 0 < δ.den ∧
      (δ : ℝ) = (δ.num.natAbs : ℝ) / δ.den
  /-- The algorithm computes the cutoff exactly. -/
  threshold_eq : ∀ p q : ℕ, 0 < p → 0 < q →
      threshold p q = cutoff ((p : ℝ) / q)
  /-- The comparison is exact for any two admissible triples. -/
  comparison : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      ∀ t u : RawTriple, Admissible t → Admissible u →
        (compareLE p q t u = true ↔ ratio δ t ≤ ratio δ u)
  /-- The nonempty list gives precisely the maximizing triples. -/
  enumeration : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      winners p q ≠ [] ∧
      ∀ t, t ∈ winners p q ↔ Admissible t ∧ ratio δ t = optimum δ
  /-- The code determines the exact optimum and each dyadic approximation. -/
  value : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      let v := maximumPower p q
      0 < v.2 ∧
      optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
      optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
      ∀ n : ℕ, dyadic q v n = ⌊optimum δ * 2 ^ n⌋₊
  /-- Uniform computability. -/
  effective :
      Primrec₂ threshold ∧
      Primrec₂ winners ∧
      Primrec₂ maximumPower ∧
      Primrec (fun x : ℕ × (ℕ × ℕ) × ℕ => dyadic x.1 x.2.1 x.2.2)

/-! ## Maximizing pairs -/

end OAI.NumberTheory.ABC.Effective
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Arch
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euclidean magnitude at infinity

Basic API, in particular multiplicativity under tensor products.
Compare the corresponding complex Euclidean lemmas in OpenAI's
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence Tensor
open NumberField

variable {K X Y I : Type} [Field K]

section

variable (v : InfinitePlace K)

@[simp] lemma archEu_zero : archEu v (0 : X → K) = 0 := by simp [archEu]

@[simp] lemma archEu_neg (T : X → K) : archEu v (-T) = archEu v T := by
  simp [archEu, InfinitePlace.coe_apply]

lemma archEu_unit [Unique X] : archEu v (1 : X → K) = 1 := by
  simp [archEu, finsum_eq_sum_of_fintype]

lemma archEu_pos [Finite X] {T : X → K} (h : T ≠ 0) : 0 < archEu v T := by
  let := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  rw [archEu, finsum_eq_sum_of_fintype, Real.sqrt_pos]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_univ _, pow_pos (InfinitePlace.pos_iff.mpr hx) _⟩

lemma archEu_tmul [Finite X] [Finite Y] (T : X → K) (U : Y → K) :
    archEu v (tmul T U) = archEu v T * archEu v U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [archEu, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    tmul, map_mul, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.sqrt_mul (by positivity)]

end

variable [NumberField K]

lemma arch_unit [Unique X] : arch (1 : X → K) = 0 := by simp [arch, archEu_unit]

lemma arch_tmul [Finite X] [Finite Y] {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    arch (tmul T U) = arch T + arch U := by
  unfold arch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [archEu_tmul, Real.log_mul (archEu_pos v hT).ne' (archEu_pos v hU).ne', mul_add]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Place_Approx
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace FinPlace

variable (v : FinPlace K)

/-- Round down a log-radius, in steps. -/
def floorLog (r : ℝ) : ℤ := ⌊r / Real.log v.step⌋

@[simp] lemma floorLog_zero : v.floorLog 0 = 0 := by simp [floorLog]

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place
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

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Height_Amp
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplifying a two-term expansion

Suppose our tensor is `E + Z` where `E` is small and `Z` cheap.
Split its `n`th power according to the number of factors Z:
the low part remains small, the high part remains cheap.

Binary expansion with price and local size estimates: compare
`OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Expansion`.
We use natural logarithms, consider all finite places and split by a threshold.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Real

/-- Price cost of a binary sum. -/
@[expose] def toll (s : Finset Plane) : ℝ := Flat.width s * log 2

variable {K X : Type} [Field K] {n : ℕ}

def count (f : Fin n → Bool) : ℝ := ∑ i, cond (f i) (1 : ℝ) 0

section

variable (E Z : X → K)

def part (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    (Fin n → X) → K :=
  ∑ f, if P f then tpi (fun i => cond (f i) Z E) else 0

/-- Words with at least `n * θ` factors Z. -/
def high (n : ℕ) (θ : ℝ) : (Fin n → X) → K :=
  part E Z (fun f => ¬ count f < n * θ)

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_HeightPrice_Offers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

@[expose] def Bound (v : Place K) (T : X → K) (a : ℝ) : Prop :=
  match v with
  | .inf w => archEu w T ≤ exp a
  | .fin w => ∀ x, w.abv (T x) ≤ exp a

variable {v : Place K} {T U : X → K} {a b : ℝ}

variable [Finite X]

variable {H : ColdPrice K} {s : Finset Plane} {L : Layout Plane X}
variable {h g θ : ℝ}

/-- The cheaper-price part in a power, from the two-piece split T = (T−U) + U.
This part includes words with at least θ*n copies of U. -/
noncomputable def cut (T U : X → K) (n : ℕ) (θ : ℝ) : (Fin n → X) → K :=
  high (T - U) U n θ

/-- New rate for the remainder outside the cut. Two nats per factor at infinity
cover summation and the potential factor two when deducing an upper bound for U. -/
@[expose] noncomputable def blend (v : Place K) (θ a b : ℝ) : ℝ :=
  (1 - θ) * a + θ * b + Gauge.arch v 2

end OAI.NumberTheory.ABC.HeightPrice
end
end

section
-- module Solutions.OAIQ842AE.ABC_HeightPrice_Patched
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

variable [Finite X]

/-- T has price h, and cheaper tensors F and A save g.
At finite places subtract F, at infinity subtract A; the result
obeys the norm bounds. -/
structure Patched (H : ColdPrice K) (L : Layout Plane X)
    (T : X → K) (h g : ℝ) (a : Place K → ℝ) (F A : X → K) : Prop where
  fee : H.val L T = ↑h
  fcheap : H.val L F ≤ ↑(h - g)
  acheap : H.val L A ≤ ↑(h - g)
  fin (v : FinPlace K) : Bound (.fin v) (T - F) (a (.fin v))
  inf (w : InfinitePlace K) : Bound (.inf w) (T - A) (a (.inf w))

open Filter Topology

end OAI.NumberTheory.ABC.HeightPrice
end

section
-- module Solutions.OAIQ842AE.ABC_HeightPrice_Glue
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

variable [Finite X] {T : X → K}

variable {s : Finset Plane} {H : ColdPrice K} {L : Layout Plane X}

noncomputable def overhead (s : Finset Plane) (S : Finset (FinPlace K)) : ℝ :=
  max (Flat.width s * log (Fintype.card S))
      (Flat.width s * log (Fintype.card (InfinitePlace K)))

end OAI.NumberTheory.ABC.HeightPrice
end

section
-- module Solutions.OAIQ842AE.ABC_Homogeneous
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Additional API for weighted homogeneous polynomials. -/

section

namespace OAI.NumberTheory.ABC.Homogeneous

open MvPolynomial

variable {R S M σ τ : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
variable {w : σ → M} {v : τ → M} {m : M} {f : MvPolynomial σ R}

/-- Graded version of `MvPolynomial.induction_on` (needs a separate zero case). -/
@[elab_as_elim]
lemma induction_on_C_add_X
    {motive : (m : M) → (p : MvPolynomial σ R) → IsWeightedHomogeneous w p m → Prop}
    (hf : IsWeightedHomogeneous w f m)
    (zero : ∀ n, motive n 0 (isWeightedHomogeneous_zero R w n))
    (C : ∀ a : R, motive 0 (C a) (isWeightedHomogeneous_C w a))
    (add : ∀ n p q hp hq, motive n p hp → motive n q hq → motive n (p + q) (hp.add hq))
    (mul_X : ∀ n p i hp, motive n p hp →
      motive (n + w i) (p * X i) (hp.mul (isWeightedHomogeneous_X R w i))) :
    motive m f hf := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact zero _
  | add p q hp hq ihp ihq => exact add _ _ _ _ _ ihp ihq
  | monomial d r hr =>
    have hm := isWeightedHomogeneous_monomial w d r hr
    obtain ⟨n, hn, ih⟩ : ∃ n hn, motive n (monomial d r) hn := by
      refine induction_on_monomial (motive := fun p => ∃ n hn, motive n p hn) ?_ ?_ d r
      · exact fun a => ⟨_, _, C a⟩
      · rintro p i ⟨n, hp, H⟩
        exact ⟨_, _, mul_X n p i hp H⟩
    change motive _ _ hm
    generalize monomial d r = p at *
    by_cases hp : p = 0
    · subst p; exact zero _
    obtain rfl := IsWeightedHomogeneous.inj_right hp hm hn
    exact ih

end OAI.NumberTheory.ABC.Homogeneous
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_DualPairing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Duality on a truncated range

A couple of elementary conveniences for working in an ambient polynomial ring
when our duality is perfect only on a fixed restricted-support subspace.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open MvPolynomial

variable {K V σ : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A perfect pairing on a subspace of the ambient space. -/
@[expose] def PerfectOn (b : V →ₗ[K] V →ₗ[K] K) (S : Submodule K V) : Prop :=
  (b.compl₁₂ S.subtype S.subtype).IsPerfPair

namespace PerfectOn

variable {b : V →ₗ[K] V →ₗ[K] K} {S : Submodule K V}

lemma flip (h : PerfectOn b S) : PerfectOn b.flip S :=
  LinearMap.IsPerfPair.flip h

lemma of_right [FiniteDimensional K S]
    (h : ∀ x ∈ S, (∀ y ∈ S, b y x = 0) → x = 0) : PerfectOn b S := by
  let f := (b.compl₁₂ S.subtype S.subtype).flip
  suffices f.IsPerfPair from this.flip
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => Subtype.ext ?_
    exact h x x.property fun y hy => LinearMap.congr_fun hx ⟨y, hy⟩
  exact LinearMap.IsPerfPair.of_bijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi⟩

/-- Solves `b y x = l y` on `S` for `x ∈ S`. -/
def response (h : PerfectOn b S) : Module.Dual K V →ₗ[K] V :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI : f.IsPerfPair := h
  S.subtype.comp (f.flip.toPerfPair.symm.toLinearMap.comp S.dualRestrict)

end PerfectOn

variable {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
variable {M : Type*} [AddCommMonoid M]

/-- A pairing respecting the grading on the monomial basis. -/
@[expose] def GradedPair (b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K)
    (w : σ → M) : Prop :=
  ∀ ⦃m n : σ →₀ ℕ⦄, b (monomial m 1) (monomial n 1) ≠ 0 →
    Finsupp.weight w m = Finsupp.weight w n

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_DualAction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lowering operators

An action here means a commuting family of operators on a polynomial space
indexed by the same variables, packaged via substitution. We pair a polynomial
in the operators with a polynomial in the variables by applying the operator
and taking constant term. We prove a short criterion for perfectness on a
truncated range when there are finitely many variables with weights at
least one. If each operator lowers degree by the weight of the corresponding
variable, and only constants are killed by all the operators (in that range),
we have a perfect pairing in the range.

Here the polynomial on the operator side is formal/symbolic too — perfectness
both implies it has no relations (in the range) and identifies it with all the
distributions (in the range), in the application to Witt vectors.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- A family of commuting operators on polynomial space. -/
abbrev Action (σ K : Type*) [Field K] :=
  MvPolynomial σ K →ₐ[K] Module.End K (MvPolynomial σ K)

namespace Action

variable {σ K : Type*} [Field K]

open scoped IsMulCommutative in
lemma exists_of_commute (op : σ → Module.End K (MvPolynomial σ K))
    (h : ∀ i j, Commute (op i) (op j)) : ∃ a : Action σ K, ∀ i, a (X i) = op i := by
  let S := Algebra.adjoin K (Set.range op)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  let f : σ → S := fun i => ⟨op i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨S.val.comp (aeval f), fun i => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl

variable (a : Action σ K)

theorem C_apply (r : K) (x : MvPolynomial σ K) : a (C r) x = r • x := by
  rw [← algebraMap_eq, a.commutes]; rfl

/-- Pair an operator with a polynomial by constant term of its action. -/
def pair : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K :=
  a.toLinearMap.compr₂ (lcoeff K 0)

lemma pair_apply (u x : MvPolynomial σ K) : a.pair u x = constantCoeff (a u x) := by rfl

lemma pair_mul (u v x : MvPolynomial σ K) : a.pair (u * v) x = a.pair u (a v x) := by
  rw [pair_apply, map_mul]; rfl

lemma pair_one (x : MvPolynomial σ K) : a.pair 1 x = constantCoeff x := by
  rw [pair_apply, map_one]; rfl

/-- Each operator lowers weights as expected (checked on generators). -/
@[expose] def Lowers (w : σ → ℝ) : Prop :=
  ∀ (i : σ) {g : MvPolynomial σ K} {d : ℝ}, Homog w d g → Homog w (d - w i) (a (X i) g)

namespace Lowers
variable {a} {w : σ → ℝ}

lemma homog (ha : a.Lowers w) {u g : MvPolynomial σ K} {e d : ℝ}
    (hu : Homog w e u) (hg : Homog w d g) : Homog w (d - e) (a u g) := by
  have hu' : IsWeightedHomogeneous w u e := fun _ h => hu _ (mem_support_iff.mpr h)
  clear hu
  induction hu' using Homogeneous.induction_on_C_add_X generalizing g d with
  | zero => simp
  | C => rw [C_apply, sub_zero]; exact hg.smul _
  | add _ _ _ _ _ hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact (hp hg).add (hq hg)
  | mul_X _ _ i _ ih =>
    rw [mul_comm, map_mul, ← sub_sub]
    exact ha i (ih hg)

lemma deg (ha : a.Lowers w) {u g : MvPolynomial σ K} {e d : ℝ}
    (hu : Low w e u) (hg : Deg w d g) : Deg w (d - e) (a u g) := by
  rw [u.as_sum, map_sum, LinearMap.sum_apply]
  refine Deg.sum fun m hm => ?_
  rw [g.as_sum, map_sum]
  exact Deg.sum fun n hn =>
    (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).deg.mono
      (sub_le_sub (hg n hn) (hu m hm))

end Lowers
end Action

/-- The induction we use on real bounds, descending by at least one. -/
@[elab_as_elim] lemma weight_induction {P : ℝ → Prop} (d : ℝ)
    (neg : ∀ e, e < 0 → P e)
    (step : ∀ e, 0 ≤ e → (∀ t, t ≤ e - 1 → P t) → P e) : P d := by
  obtain ⟨n, hn⟩ := exists_nat_gt d
  induction n generalizing d with
  | zero => exact neg d (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge d 0 with h | h
    · exact neg d h
    rw [Nat.cast_succ, ← sub_lt_iff_lt_add] at hn
    exact step d h fun t ht => ih t (ht.trans_lt hn)

variable {σ K : Type*} [Field K]

/-- Subspace of polynomials of bounded degree (`Deg`). -/
abbrev through (K : Type*) [Field K] (w : σ → ℝ) (d : ℝ) :=
  restrictSupport K {m | Finsupp.weight w m ≤ d}

/-- Perfect pairing criterion. -/
lemma Action.Lowers.perfect [Finite σ] {a : Action σ K} {w : σ → ℝ}
    (ha : a.Lowers w) (hw : ∀ i, 1 ≤ w i) {d : ℝ}
    (kernel : ∀ g, Deg w d g → constantCoeff g = 0 → (∀ i, a (X i) g = 0) → g = 0) :
    PerfectOn a.pair (through K w d) := by
  have hw' (i : σ) := lt_of_lt_of_le zero_lt_one (hw i)
  have : Finite ↥({m | Finsupp.weight w m ≤ d} : Set _) := finite_weight_le hw' d
  have : FiniteDimensional K (through K w d) := Module.Finite.of_basis (basisRestrictSupport ..)
  suffices ∀ e ≤ d, ∀ g, Deg w e g → (∀ u, Deg w e u → a.pair u g = 0) → g = 0 from
    PerfectOn.of_right (this d le_rfl)
  intro e
  induction e using weight_induction with
  | neg e he =>
    exact fun _ _ hg _ => ((Low.any fun i => (hw' i).le).high he).eq_zero hg
  | step e he ih =>
    intro hed g hg h
    apply kernel _ (hg.mono hed)
    · rw [← a.pair_one]
      exact h _ (Deg.one he)
    intro i
    refine ih (e - w i) (sub_le_sub_left (hw i) _)
      ((sub_le_self _ (hw' i).le).trans hed) _ (ha.deg (Low.X le_rfl) hg) ?_
    intro u hu
    rw [← a.pair_mul]
    exact h _ (by simpa using hu.mul (Deg.X (le_refl (w i))))

/-! ## Intertwining -/

/-- An intertwining property on the generators suffices. -/
lemma intertwine {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (a : MvPolynomial σ K →ₐ[K] Module.End K V) (b : MvPolynomial σ K →ₐ[K] Module.End K W)
    (f : V →ₗ[K] W) (hf : ∀ i v, f (a (X i) v) = b (X i) (f v)) (u) (v) :
    f (a u v) = b u (f v) := by
  induction u using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [← algebraMap_eq, a.commutes, b.commutes]
    exact map_smul f r v
  | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, Module.End.mul_apply, ih, hf]
    rfl

lemma Action.commutes_with (a : Action σ K) (f : Module.End K (MvPolynomial σ K))
    (h : ∀ i x, f (a (X i) x) = a (X i) (f x)) (u x : MvPolynomial σ K) :
    f (a u x) = a u (f x) :=
  intertwine a a f h u x

/-! ## Further graded pairing lemmas -/

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ842AE.AdditivePolynomial
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Additive polynomials

`IsAdditivePolynomial p f` says the univariate polynomial has only terms
of p-power degree. Over any commutative ring of prime characteristic p, these are additive;
the converse is proved here for infinite domains (on pointwise evaluation there).
-/

section

namespace OAI.RingTheory

open Polynomial

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] {f g : R[X]} {h : S[X]}

/-- Additive polynomials in characteristic p, by p-power exponent support. -/
def IsAdditivePolynomial (p : ℕ) (f : R[X]) : Prop :=
  ∀ i, f.coeff i ≠ 0 → ∃ n : ℕ, i = p ^ n

/-- Induction on additive polynomials reduced to one Frobenius-power monomial. -/
@[elab_as_elim]
theorem IsAdditivePolynomial.induction {P : R[X] → Prop} (hf : IsAdditivePolynomial p f)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (monomial : ∀ a (n : ℕ), P (C a * Polynomial.X ^ p ^ n)) : P f := by
  rw [f.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ _ add zero fun i hi => ?_
  obtain ⟨_, rfl⟩ := hf i (mem_support_iff.mp hi)
  exact monomial ..

variable [Fact p.Prime]

variable [CharP R p] [IsDomain R] [Infinite R]

theorem IsAdditivePolynomial.of_eval_add
    (h : ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y) :
    IsAdditivePolynomial p f := by
  have ht (x : R) : taylor x f = f + C (f.eval x) := by
    apply Polynomial.funext
    intro y
    rw [taylor_apply, eval_comp, Polynomial.eval_add, eval_X, eval_C,
      Polynomial.eval_add, eval_C, h]
  -- Positive-order Hasse derivatives are constant.
  have hd (i : ℕ) (hi : i ≠ 0) : hasseDeriv i f = C (f.coeff i) := by
    apply Polynomial.funext
    intro x
    rw [← taylor_coeff, ht, eval_C, coeff_add, coeff_C, ite_eq_right hi, add_zero]
  intro n hn
  have hpos : n ≠ 0 := by
    rintro rfl
    exact hn ((coeff_zero_eq_eval_zero _).trans (by simpa using (h 0 0).symm))
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat
    (Nat.pos_of_ne_zero hpos) ?_⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hcoeff := hasseDeriv_coeff i f (n - i)
  rw [hd i (by omega), coeff_C, ite_eq_right (by omega),
      Nat.sub_add_cancel (by omega)] at hcoeff
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R p _).mp
    ((mul_eq_zero.mp hcoeff.symm).resolve_right hn))

end OAI.RingTheory
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_DualPrimitives
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Additive polynomial test

Over an infinite field of characteristic `p` prime, suppose values of a
polynomial in finitely many variables add whenever the points add on some
specified coordinate subset. Then the polynomial is a linear combination
of `p`-power monomials in those coordinates.

Used for primitives of the Witt coalgebra in the proof of equivariant polarization.
Relies on the univariate additive polynomial theorem from LogResolution.
-/

namespace OAI.NumberTheory.ABC.Polar

open MvPolynomial OAI.RingTheory

variable {K σ : Type*} [Field K] [Infinite K] [Finite σ]

/-- Each monomial in a polynomial satisfying the indicated additivity test
has support a singleton in the base and exponent a power of `p`. -/
lemma single_of_eval_add (p : ℕ) [Fact p.Prime] [CharP K p]
    {base : Set σ} {f : MvPolynomial σ K}
    (h : ∀ x y z : σ → K, (∀ i ∈ base, z i = x i + y i) → eval z f = eval x f + eval y f)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i ∈ base, ∃ e : ℕ, m = Finsupp.single i (p ^ e) := by
  classical
  let := Fintype.ofFinite σ
  let F : (σ → K) →+ K := .mk' (fun x => eval x f) fun x y => h _ _ _ (fun _ _ => rfl)
  let g (i : σ) : Polynomial K := aeval (Pi.single i Polynomial.X) f
  have axis i t : Polynomial.aeval t (g i) = F (Pi.single i t) := by
    unfold g; rw [← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    refine congrArg (fun x => eval x f) (_root_.funext fun j => ?_)
    by_cases hj : j = i <;> simp [hj]
  have add (i) : IsAdditivePolynomial p (g i) := by
    refine .of_eval_add fun x y => ?_
    change Polynomial.aeval (x + y) (g i) = Polynomial.aeval x (g i) + Polynomial.aeval y (g i)
    rw [axis, axis, axis, Pi.single_add, map_add]
  have repr : f = ∑ i ∈ base.toFinset, Polynomial.aeval (X i) (g i) := by
    apply MvPolynomial.funext
    intro x
    simp_rw [map_sum, ← aeval_eq_eval x, ← Polynomial.aeval_algHom_apply, aeval_X, axis]
    rw [← map_sum, ← add_zero (F _), ← map_zero F]
    exact h _ _ _ fun i hi => by simp [Pi.single_apply, hi]
  rw [repr, mem_support_iff, coeff_sum] at hm
  obtain ⟨i, hi, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Polynomial.aeval_eq_sum_range, coeff_sum] at hm
  obtain ⟨n, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_smul, smul_eq_mul, coeff_X_pow] at hm
  obtain ⟨e, rfl⟩ := add i n (left_ne_zero_of_mul hm)
  exact ⟨i, Set.mem_toFinset.mp hi, e, by symm; simpa using right_ne_zero_of_mul hm⟩

end OAI.NumberTheory.ABC.Polar
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_DualPull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear maps on Witt variables

This file gives the change-of-variables formula for Taylor coefficients
under pullback by an integral matrix.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I J : Type*} [Fintype J] {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]

/-- Encode by an integer matrix. -/
def encode (A : I → J → ℤ) : (J → K) →+ (I → K) where
  toFun x i := ∑ j, (A i j : K) * x j
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp [mul_add, Finset.sum_add_distrib]

variable (A : I → J → ℤ)

variable (p) in
/-- Pullback by the encoding. -/
def pull : WP I s K →ₐ[K] WP J s K :=
  waeval (encode A (wx (p := p)))

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_DualWittAction
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A polynomial presentation of Witt distributions in low weights

Work over a field of characteristic `p`, on finitely many Witt variables of
length `s ≥ 1`. We build an action on scalar polynomials in these variables
by the operators for extracting slot-zero increments of exponent `p ^ h` for
`h < s`. If they all kill a polynomial of degree below `p ^ s`,
lower-weight induction and commutation show that each of its (positive)
Taylor coefficients is constant as a function of the base point. Thus it is,
up to a constant, additive. A formally additive polynomial on Witt vectors can
involve only the base slots: such a function kills pW, which is exactly
the kernel of the base over perfect fields. Additive polynomial classification
then shows that our extractions would have detected any nonconstant term.

Consequently our action exhibits a perfect pairing on each truncated range of
weights below `p ^ s`. This uses that we're on genuine Witt vectors, before the
first specialization of §5.3. For the specialized group law, the description
of the additive polynomials and thus of dual generators can be different.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

variable (p) in
/-- Multi-index for the test distribution indexed by a slot. -/
@[expose] def tests (i : I × Fin s) : I × Fin s →₀ ℕ :=
  Finsupp.single (i.1, 0) (p ^ i.2.val)

/-! ## Additive polynomials -/

/-- An additive polynomial in Witt coordinates has only base p-power monomials. -/
lemma additive_monomials [Finite I] [CharP K p] (f : WP I s K)
    (h : ∀ x y : I → W p s (AlgebraicClosure K),
      waeval (x + y) f = waeval x f + waeval y f)
    {m : I × Fin s →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i : I, ∃ e : ℕ, m = Finsupp.single (i, 0) (p ^ e) := by
  -- Work on points over an infinite perfect field.
  let L := AlgebraicClosure K
  let F : (I → W p s L) →+ L := AddMonoidHom.mk' (fun x => waeval x f) h
  have hF (x y : I → W p s L) (hx : ∀ i, W.base (x i) = W.base (y i)) : F x = F y := by
    have hex (i) : (p : W p s L) ∣ (x - y) i :=
      (W.p_dvd_iff _).mpr (by simp [hx])
    choose z hz using hex
    have : x - y = p • z := funext fun i => by rw [hz, Pi.smul_apply, nsmul_eq_mul]
    rw [← sub_eq_zero, ← map_sub, this, map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let g := map (algebraMap K L) f
  let pack (x : I × Fin s → L) (i : I) : W p s L := W.mk fun j => x (i, j)
  have he x : eval x g = F (pack x) := by unfold g; rw [eval_map]; rfl
  have h' (x y z : I × Fin s → L) (hz : ∀ i ∈ {i | i.2 = 0}, z i = x i + y i) :
      eval z g = eval x g + eval y g := by
    rw [he, he, he, ← map_add]
    exact hF _ _ fun i => by rw [Pi.add_apply, map_add]; exact hz (i, 0) rfl
  have hm' : m ∈ g.support := by
    rw [mem_support_iff, coeff_map]
    exact (map_ne_zero _).mpr (mem_support_iff.mp hm)
  obtain ⟨⟨i, j⟩, hj, e, he⟩ := single_of_eval_add p h' hm'
  exact ⟨i, e, (show j = 0 from hj) ▸ he⟩

omit [NeZero s] in
/-- When all positive Taylor operators are constant,
the polynomial minus its constant term is additive. -/
lemma additive_of_invDeriv_constant (f : WP I s K)
    (h : ∀ m ≠ 0, invDeriv p m f = C (f.coeff m))
    {L : Type} [Field L] [Algebra K L] (x y : I → W p s L) :
    let g := f - C (constantCoeff f)
    waeval (x + y) g = waeval x g + waeval y g := by
  suffices waeval (x + y) f - waeval (x + 0) f =
      waeval (0 + y) f - waeval (0 + 0 : I → W p s L) f by
    rw [add_zero, zero_add, zero_add, waeval_zero] at this
    simp only [map_sub, waeval_C]
    rw [sub_eq_iff_eq_add.mp this, add_comm]
    abel
  simp only [waeval_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m = 0
  · subst m
    simp
  · rw [h m hm, waeval_C, waeval_C]

/-! ## The lowering action -/

lemma exists_wlower :
    ∃ a : Action (I × Fin s) K, ∀ i, a (X i) = invDeriv p (tests p i) := by
  refine Action.exists_of_commute _ fun i j => LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, invDeriv_comm]

variable (p) in
/-- Operators generated by the test distributions. -/
def wlower : Action (I × Fin s) K := (exists_wlower (p := p)).choose

variable (p) in
lemma wlower_X (i : I × Fin s) :
    wlower (K := K) p (X i) = invDeriv p (tests p i) :=
  (exists_wlower (p := p)).choose_spec i

variable (p) in
lemma invDeriv_wlower (m : I × Fin s →₀ ℕ) (u f : WP I s K) :
    invDeriv p m (wlower p u f) = wlower p u (invDeriv p m f) := by
  apply Action.commutes_with
  intro i g; rw [wlower_X]; exact invDeriv_comm ..

variable (p)

omit [NeZero s] in
lemma slot_weight_ge_one {m : I × Fin s →₀ ℕ} (hm : m ≠ 0) :
    1 ≤ Finsupp.weight (wt p) m := by
  refine le_trans (b := Finsupp.weight (1 : I × Fin s → ℝ) m) ?_
    (Witt.weight_mono (one_le_wt p) m)
  rw [Witt.weight_one]
  have : 1 ≤ m.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hm)
  exact_mod_cast this

/-! ## Perfectness in low weights -/

lemma wlower_scaled (v : I → ℝ) :
    (wlower (s := s) (K := K) p).Lowers (scaledWt p v) := by
  intro i g d hg
  rw [wlower_X]
  simpa [tests, Finsupp.weight_single, scaledWt, wt, mul_comm] using
    Homog.invDeriv_scaled hg (tests p i)

lemma wlower_lowers :
    (wlower (I := I) (s := s) (K := K) p).Lowers (wt p) := by
  have e : scaledWt p (1 : I → ℝ) (s := s) = wt p := funext fun i => one_mul _
  rw [← e]
  exact wlower_scaled p 1

variable [CharP K p]

/-- Kernel test for the distribution generators. -/
lemma wlower_kernel [Finite I] {d : ℝ} (hd : d < (p : ℝ) ^ s)
    (g : WP I s K) (hg : Deg (wt p) d g)
    (h : ∀ i, wlower p (X i) g = 0) : g = C (constantCoeff g) := by
  classical
  induction d using weight_induction generalizing g with
  | neg e he =>
    rw [((Low.any (wt_nonneg p)).high he).eq_zero hg]
    simp
  | step e _ ih =>
    have hi (m : I × Fin s →₀ ℕ) (hm : m ≠ 0) : invDeriv p m g = C (g.coeff m) := by
      rw [← constantCoeff_invDeriv p]
      refine ih (e - Finsupp.weight (wt p) m) (sub_le_sub_left (slot_weight_ge_one p hm) e)
        ((sub_le_self e (Witt.weight_nonneg (wt_nonneg p) m)).trans_lt hd) _
        (Deg.invDeriv hg m) (fun i => ?_)
      rw [← invDeriv_wlower, h i, map_zero]
    ext m
    by_cases hm : m = 0
    · simp [hm, ← constantCoeff_eq]
    rw [coeff_C, ite_eq_right (Ne.symm hm)]
    by_contra h0
    have hm' : m ∈ (g - C (constantCoeff g)).support := by
      simpa [mem_support_iff, coeff_C, Ne.symm hm] using h0
    obtain ⟨i, n, rfl⟩ := additive_monomials (p := p) _ (additive_of_invDeriv_constant g hi) hm'
    have hn : n < s := (pow_lt_pow_iff_right₀ (show 1 < (p : ℝ) from by
      exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).mp (by
        simpa [wt, Finsupp.weight_single] using (hg _ (mem_support_iff.mpr h0)).trans_lt hd)
    apply h0
    change g.coeff (tests p (i, ⟨n, hn⟩)) = _
    rw [← constantCoeff_invDeriv p, ← wlower_X, h, map_zero]

/-- Polynomial algebra presentation through weights strictly below `p ^ s`. -/
lemma wlower_perfect [Finite I] {d : ℝ} (hd : d < (p : ℝ) ^ s) :
    PerfectOn (wlower (I := I) (s := s) (K := K) p).pair (through K (wt p) d) :=
  (wlower_lowers p).perfect (one_le_wt p) fun g hg h0 h => by
    rw [wlower_kernel p hd g hg h, h0, map_zero]

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_DualPush
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushing distributions along the encoding

The transpose of pullback acts on test distributions. We compute it
on the low-weight generators and prove the linear-part formula; see
`image_coeff`, `pair_pull`. Its linear part can be tested directly
on the corresponding primitive elements of the coalgebra (= additive
polynomials).
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I J : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

variable (p)

/-! ## Linear coefficient extraction by primitives -/

/-- The additive polynomial dual to a generator. -/
@[expose] def additive (i : I × Fin s) : WP I s K :=
  X (i.1, 0) ^ (p ^ i.2.val)

variable [CharP K p]

variable [Fintype I] [Fintype J]

/-! ## Pushforward as polynomial substitution -/

variable (A : I → J → ℤ)

/-- Pushforward on a distribution generator. -/
def image (j : J × Fin s) : WP I s K :=
  have h : wt p j < (p : ℝ) ^ s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  (wlower_perfect p h).flip.response ((lcoeff K (tests p j)).comp (pull p A).toLinearMap)

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_Retraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polarization: triangular retraction interface (§5)

We use the module retraction formulation of §5.2 of the ABC manuscript and
a variant of the simultaneous linear forms lemma of §5.5. We simplify §§5.3–5.4
by working directly in presentations of the distribution algebras through
the degrees considered, as positively graded polynomial rings over the prime
field. The action is then by polynomial substitution, a triangular perturbation
of the linear action.
-/

section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar

/--
Data of a module retraction through degree D, respecting variable caps.

`I` indexes the channel-space generators, `J` the source-space generators.
Each `X j` acts by multiplication by the polynomial `E j`, which will always
be homogeneous of weight `wJ j`. To keep low-weight pieces easy to access in
Lean, we work in full polynomial rings, not truncated rings.
-/
structure Retraction {I J K : Type*} [CommSemiring K]
    (wI : I → ℕ) (wJ : J → ℕ) (E : J → MvPolynomial I K) (D : ℕ) (cap : I → ℕ) where
  L : MvPolynomial I K →ₗ[K] MvPolynomial J K
  one : L 1 = 1
  homog {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d) :
    IsWeightedHomogeneous wJ (L g) d
  intertwines (j : J) {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d)
      (hD : wJ j + d ≤ D) :
    L (E j * g) = X j * L g
  kill (i : I) (g : MvPolynomial I K) : L (X i ^ cap i * g) = 0

/-- Source generators acting by linear forms. -/
def linForm {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (j : J) : MvPolynomial I K :=
  ∑ i, A i j • X i

/-- Input to the triangular retraction theorem. -/
abbrev LineRetraction {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (d q : ℕ) :=
  Retraction (fun _ => 1) (fun _ => 1) (linForm A) d (fun _ => q)

/-- Generator weights for the Witt distribution presentation. -/
def genWeight {I : Type*} {s : ℕ} (p : ℕ) (x : I × Fin s) : ℕ := p ^ x.2.val

/-- Cap each generator at weighted degree qP. -/
def genCap {I : Type*} {s : ℕ} (p q : ℕ) (x : I × Fin s) : ℕ :=
  q * p ^ (s - 1 - x.2.val)

/-- Output of the triangular retraction theorem. -/
abbrev TriRetraction {I J : Type*} {p s : ℕ}
    (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)) (D q : ℕ) :=
  Retraction (genWeight p) (genWeight p) E D (genCap p q)

/--
A retraction for the linear forms through degree d gives one for the
triangular system through any degree below (d+1)P.

`A` will be the encoding matrix mod p, `b` a left inverse. Homogeneity and
the linear coefficient condition ensure `E (j,h)` = the linear form at
level h plus a polynomial in the generators at levels strictly below h.
-/
def TriRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {p s d q D : ℕ} [Fact p.Prime]
    {A : I → J → ZMod p} {b : J → I → ZMod p}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)},
  (∀ j l, ∑ i, b j i * A i l = if j = l then 1 else 0) →
  (∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x)) →
  (∀ i j h, (E (j, h)).coeff (Finsupp.single (i, h) 1) = A i j) →
  LineRetraction A d q →
  D / (p ^ (s - 1)) ≤ d →
  Nonempty (TriRetraction E D q)

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_DualTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transposing the retraction

We obtain the desired extension of Witt polynomials by transposing a module
retraction (cf. §5.2). Here our module retraction is supplied directly on
the polynomial presentation in the truncated range.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {I J : Type}

/-! ## Crossing from real weights (Witt degree) to natural weights (retraction system) -/

variable [Fintype I] [Fintype J] [Fact p.Prime] [NeZero s]

/-! ## Construction and degree bounds -/

variable {A : I → J → ℤ} {D q : ℕ}
    (r : TriRetraction (s := s) (image (K := ZMod p) (s := s) p A) D q)
    (hD : (D : ℝ) < (p : ℝ) ^ s)

/-- Witt polynomial polarization via duality. -/
def transfer : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p) :=
  (wlower_perfect p hD).response.comp
    (r.L.dualMap.comp (wlower p).pair.flip)

/-! ## Equivariance -/

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_LinearCube
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lowering and raising operators on the Boolean cube

Basic operator calculus for our variant of the final step of §5.
A point of the cube is a finite set `s`. We think of a function on
the cube as a square-free array of coefficients. For each variable
we have lowering and raising operators. They commute across different
variables; within one variable the commutator is diagonal, acting
by a sign. We'll form linear combinations `down A j`, `up A j` of
these operators using the columns of the sign matrix `A`.
-/

section
namespace OAI.NumberTheory.ABC.Polar.Cube

variable {I J M : Type*}

/-- Supported in one layer of the cube. -/
def Pure [Zero M] (d : ℕ) (v : Finset I → M) : Prop :=
  ∀ s, s.card ≠ d → v s = 0

variable [DecidableEq I] [AddCommGroup M]

/-- Lowering in coordinate `i`. -/
def lower (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then 0 else v (insert i s)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp

/-- Raising in coordinate `i`. -/
def raise (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then v (s.erase i) else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp

variable [Fintype I]

/-- Column-weighted lowering operator. -/
def down (A : I → J → ℤ) (j : J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i, A i j • lower i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]

/-- Column-weighted raising operator. -/
def up (A : I → J → ℤ) (j : J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i, A i j • raise i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]

end OAI.NumberTheory.ABC.Polar.Cube
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_LinearRecurrence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Square-free retraction recurrence over ℚ

Construct the images of square-free monomials, layer by layer. If
`w(s)` is the image of the monomial for `s`, we need
(Dⱼ w)(s) = Xⱼ w(s) by the square-zero relations on the channel
generators. Knowing this through the previous layer means the desired
right sides on the next layer form a closed 1-form. Integrate.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

open MvPolynomial

variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- Square-free retraction recurrence. -/
structure Solves {K : Type*} [CommRing K] (A : I → J → ℤ) (D : ℕ)
    (w : Finset I → MvPolynomial J K) : Prop where
  homog (s : Finset I) : (w s).IsHomogeneous s.card
  equation (j : J) (s : Finset I) (hs : s.card < D) : down A j w s = X j * w s

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_LinearStatement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polarization: linear retraction interface (§5)

Replacement for `polar:linear`. See also the triangular retraction
interface for mathematical background.
-/

section
namespace OAI.NumberTheory.ABC.Polar

open Fintype Filter

/-- Basic simultaneous retraction for linear forms modulo all large
primes. Also records that the columns of `A` are independent mod `p`. -/
def LineRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq J]
    {A : I → J → ℤ}, Moments A →
    ∀ {q : ℕ}, 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∃ b : J → I → ZMod p, ∀ j l,
        ∑ i, b j i * (A i l : ZMod p) = if j = l then 1 else 0) ∧
      Nonempty (LineRetraction (fun i j ↦ (A i j : ZMod p)) (card I * q / 10000) q)

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_RetractionDigit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splicing two operators on polynomials, by digits

For positive t write a monomial uniquely as a low monomial (all exponents
<t) times a t-expanded monomial (all exponents divisible by t); think of
writing each exponent as low + t * high. Apply different rules on these
two factors, e.g. a substitution on the low part and a linear map on the
high part. We give the resulting linear map and investigate what is needed
for it to intertwine multiplication by a particular variable.

This is used in the triangular retraction proof in place of the digit
degeneration in §5 of the manuscript.
-/

section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar.Digit

variable {I J K : Type*} [CommSemiring K]

def lo (t : ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· % t) (Nat.zero_mod t)

def hi (t : ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· / t) (Nat.zero_div t)

variable (t : ℕ) (u : I → MvPolynomial J K)
  (L : MvPolynomial I K →ₗ[K] MvPolynomial J K)

/-- Splice a substitution and a linear map. See `splice_mul_expand`. -/
def splice : MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K fun d =>
    aeval u (monomial (lo t d) (1 : K)) * expand t (L (monomial (hi t d) 1))

end OAI.NumberTheory.ABC.Polar.Digit
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_RetractionDilate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dilating a linear-form retraction

If L retracts the system of linear forms Aᵗx (mod p), with cap q, we
construct a retraction with caps and intertwining range scaled by t,
any power of p. Roughly, after a coordinate change to make these forms
coordinate variables, apply L on the t-th power subring; extend by a
simple substitution rule on the low-exponent part. `Digit.splice` and
`Digit.splice_X_mul` take care of the low digits and the carries.

Instead of completing the linearly independent forms to a basis, we use
the split embedding ψ(x)=x+Bᵗ(y−Aᵗx) into the ring on x,y (where BA=1).
This sends Aᵗx to y. The splitting π substitutes y→Aᵗx.

We keep weights as parameters in the downstream use but work in ordinary
degree here.
-/

noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar

variable {I J K : Type*} [Fintype I] [CommRing K]

namespace Split
open Sum

variable (A : I → J → K)

def π : MvPolynomial (I ⊕ J) K →ₐ[K] MvPolynomial I K :=
  aeval (Sum.elim X (linForm A))

def error (j : J) : MvPolynomial (I ⊕ J) K :=
  X (inr j) - rename inl (linForm A j)

variable [Fintype J] (b : J → I → K)

def ψ : MvPolynomial I K →ₐ[K] MvPolynomial (I ⊕ J) K :=
  aeval (fun i => X (inl i) + ∑ j, b j i • error A j)

end Split

open _root_.OAI.NumberTheory.ABC.Polar.Split Sum

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_RetractionExtend
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extending a linear map to a larger variable set

Given an injection of index sets ι : I → Ω and a linear map
L : K[I] → K[Ω], let `extend ι L` apply L to each polynomial
coefficient in the outside variables, multiplying each result by
the corresponding outside monomial. We include lemmas about how
this interacts with gradings (including a scale factor between the
small and large variable sets).
-/

section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar.OpExtension
variable {I Ω K : Type*} [CommSemiring K]
local notation "S" => MvPolynomial I K
local notation "R" => MvPolynomial Ω K

open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight tmul_mul_tmul)
variable (ι : I → Ω) (L : MvPolynomial I K →ₗ[K] MvPolynomial Ω K)

/-- Send slot variables to the left tensor factor, other variables to the right. -/
def separate : R →ₐ[K] S ⊗[K] R :=
  aeval (Function.extend ι (fun i => includeLeft («S» := K) (X i)) (fun j => includeRight (X j)))

/-- Apply L coefficientwise. See `extend_rename_mul`. -/
def extend (ι : I → Ω) (L : S →ₗ[K] R) : R →ₗ[K] R :=
  TensorProduct.lift ((LinearMap.mul K R).comp L) ∘ₗ (separate ι).toLinearMap

end OAI.NumberTheory.ABC.Polar.OpExtension
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_RetractionSlot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing the perturbation at one generator weight

Suppose we have variables of various positive weights. Fix a slot of
variables all of the same weight s, and suppose M_j are linear forms
on that slot equipped with a retraction as in `LineRetraction`.
We also have polynomials E_j, perturbations of M_j by errors e_j
using variables outside the slot.

We get a linear **endomorphism** on the full polynomial ring that

* intertwines E_j with M_j,
* kills the slot powers targeted by the original retraction,
* commutes with multiplication by outside polynomials.

To build it, we apply the retraction to that slot, obtaining auxiliary
variables y_j, then substitute y_j → M_j − e_j.
-/

section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar

variable {I J Ω K : Type*} [CommRing K]

variable [Fintype I]

/-- Endomorphism removing a perturbation, acting in a single slot.
`ι` identifies the slot variables; `s` is their weight. -/
structure SlotOp (ι : I → Ω) (w : Ω → ℕ) (s : ℕ)
    (A : I → J → K) (E : J → MvPolynomial Ω K) (D c : ℕ) where
  F : MvPolynomial Ω K →ₗ[K] MvPolynomial Ω K
  one : F 1 = 1
  homog {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n) :
    IsWeightedHomogeneous w (F g) n
  intertwines (j : J) {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n)
      (hD : s + n ≤ D) :
    F (E j * g) = rename ι (linForm A j) * F g
  kill (i : I) (g : MvPolynomial Ω K) : F (X (ι i) ^ c * g) = 0
  outside {h : MvPolynomial Ω K} (hh : h ∈ supported K (Set.range ι)ᶜ)
      (g : MvPolynomial Ω K) :
    F (h * g) = h * F g

open OpExtension

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_RetractionTriangular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar
namespace Triangular

variable {I J : Type} [Fintype I] {p s : ℕ}

local notation "PI" => MvPolynomial (I × Fin s) (ZMod p)
local notation "PJ" => MvPolynomial (J × Fin s) (ZMod p)

/-- Injection indexing the variables of slot h. -/
def slot (h : Fin s) (i : I) : I × Fin s := (i, h)

variable (A : I → J → ZMod p)

/-- The linear forms at slot h. -/
def linear (x : J × Fin s) : PI :=
  rename (slot x.2) (linForm A x.1)

variable (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p))

/-- Hybrid system. -/
def system (m : ℕ) (x : J × Fin s) : PI :=
  if x.2.val < m then E x else linear A x

/-- Retraction at an intermediate step. -/
structure PartialRetraction (D q m : ℕ) where
  L : PI →ₗ[ZMod p] PJ
  one : L 1 = 1
  homog {g : PI} {n : ℕ} (hg : IsWeightedHomogeneous (genWeight p) g n) :
    IsWeightedHomogeneous (genWeight p) (L g) n
  intertwines (x : J × Fin s) {g : PI} {n : ℕ}
      (hg : IsWeightedHomogeneous (genWeight p) g n)
      (hD : genWeight p x + n ≤ D) :
    L (system A E m x * g) = X x * L g
  kill (x : I × Fin s) (hx : x.2.val < m) (g : PI) :
    L (X x ^ genCap p q x * g) = 0

end Triangular

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_Directions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The three coordinate systems (§4.5)

In direction `ℓ = 0, 1, 2`, the first coordinate of a pair `(x,y)` is
`x`, `y`, or `x+y`, respectively, and the second coordinate is `y`, `x`, or `y`.
Here `fromDir ℓ` recovers `(x,y)` from those coordinates. This is the matrix
used in the direction hypotheses for the auxiliary polynomial of §3, so
that pulling the polynomial back along it gives a polynomial vanishing
appropriately in the first variable.
-/

section

namespace OAI.NumberTheory.ABC.Rational

variable {R : Type*} [Ring R]

/-- Inverse coordinate change: takes the chosen coordinates and returns
the standard coordinates. -/
def fromDir : Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, -1; 0, 1]]

/-- Index of the complementary coordinate in direction `ℓ`. -/
def complementCoord : Fin 3 → Fin 3 := ![1, 0, 1]

/-- Given three ring elements that don't necessarily satisfy the addition
relation, this is the correction that must be added to the `ℓ`th element
to get the correct first coordinate of the pair in direction `ℓ`. -/
def discrepancy (a : Fin 3 → R) (ℓ : Fin 3) : R :=
  if ℓ = 2 then (a 0 + a 1) - a 2 else 0

end OAI.NumberTheory.ABC.Rational
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_ProbesDivisor
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer divisors by block

In each probe block the entries are Taylor coefficients up to order J
of products with given powers of each factor. Taking coefficients costs
at most J copies of each factor for divisibility, leaving an explicit
common integer divisor. We estimate this divisor in terms of the multiplicity
budgets and the radical, as in §4.3.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open MvPolynomial Real

variable {E : ℕ}

/-- Undifferentiated copies left for one exponent. -/
def remain (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota' ε T J x - J

variable {ε : ℝ} {T J : ℕ}

namespace Factors
variable {n : ℕ} (G : Factors E n)

/-- Common divisor for the probe block built on these factors. -/
def divisor (ε : ℝ) (T J : ℕ) : ℕ :=
  ∏ x, G.g x ^ remain ε T J x

end Factors

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_ResidualCondition
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt

/-- Evaluate an integer polynomial at `U = Z₀^P`, with
`Z₀` the tuple of base slots of the Witt variables. -/
def evalU (p s : ℕ) [NeZero s] {σ : Type} :
    MvPolynomial σ ℤ →+* WP σ s (ZMod p) :=
  eval₂Hom (Int.castRingHom _) fun j => X (j, 0) ^ (p ^ (s - 1))

/-- There is a common polynomial nonvanishing at the target, and,
for each direction `ℓ`, a polynomial representative
`Φ_ℓ = (∏ e, g_{ℓe}(U)^b_e) * R`
of its jets, with controlled degrees on the residual `R`.

Here `z` is the list of integer digit points, indexing the jets.
`p^(s-1)` is called `P` and `T * P` is `D`.
-/
def HasResidual (p s : ℕ) [Fact p.Prime] [NeZero s] {σ ι : Type} {E : ℕ}
    (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (z : ι → σ → ℤ) (iStar : ι) : Prop :=
  let P := (p : ℝ) ^ (s - 1)
  let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
  ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
    ∀ ℓ : Fin 3, ∃ R : WP σ s (ZMod p),
      Deg (wt p) ((F.mu ε ℓ * T - ∑ e, (quota ε T e : ℝ) * F.n ℓ e) * P) R ∧
      Deg (energy p) (((s : ℝ) - 1) * (T * P)) R ∧
      ∀ i, Jet (zw i) (ρ * (T * P))
        Φ ((∏ e, evalU p s (F.g ℓ e) ^ quota ε T e) * R)

end OAI.NumberTheory.ABC.Rational
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_ResidualLemma
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Three polynomial representatives of one jet

The transfer step (§4.5) from an auxiliary polynomial as in §3
to `HasResidual`. We don't need positivity or smallness of ε here,
only that the jet length lost in translation is sufficiently small
relative to the allowance for reducing the multiplicity budget:
`s * ρ ≤ ε / 2`.
-/

section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt Vanishing

/-- Given an auxiliary polynomial nonzero at the pair of values
at the target, produce the residuals `HasResidual`.
The three polynomials need only satisfy the addition relation at
the label points. The matrices `fromDir` are the three coordinate
changes used to pose the vanishing conditions on the auxiliary
polynomial in §3. -/
def ResidualLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {ε ρ : ℝ}, (s : ℝ) * ρ ≤ ε / 2 →
    ∀ {σ ι : Type} {E T : ℕ} (F : Form σ E), E < p →
    ∀ {z : ι → σ → ℤ} {iStar : ι},
      (∀ i, eval (z i) (F.a 0) + eval (z i) (F.a 1) = eval (z i) (F.a 2)) →
    ∀ {f : WP (Fin 2) s (ZMod p)},
      TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f →
      waeval (p := p) (A := ZMod p)
        ![eval (z iStar) (F.a 0), eval (z iStar) (F.a 1)] f ≠ 0 →
      HasResidual p s F ε ρ T z iStar

end OAI.NumberTheory.ABC.Rational
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_AxisPowers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dividing by powers of several variables

Helper lemmas for §4.5, on extracting a factor `∏ i, X (v i) ^ b i`.
If a polynomial has the divisibility by each separate power, witnessed on
the monomials individually, we can divide out the product. We save degree
for any weight, by the weighted degree of the product.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

variable {ι : Type*} [Fintype ι]

/-- Divide out powers on several variables. Like `divMonomial`, discards
indivisible terms. -/
def divAxes (f : MvPolynomial σ R) (v : ι → σ) (b : ι → ℕ) : MvPolynomial σ R :=
  divMonomial f (∑ i, Finsupp.single (v i) (b i))

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Residual_Formal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing the powers on independent variables

We will represent the jets in §4.5 by first expanding on a family
of independent Witt variables, truncating in an increment, and removing
a common monomial, all before substituting digits. This ordering
also occurs in the proof of `branch:result` in §15 of the manuscript,
where it is useful to control weights across root manipulations.

Here are the definitions of the expansion `formal` and the remainder
`residual` after truncating and dividing.

In detail:

* `formal p e f` evaluates the auxiliary polynomial (written in the
  coordinates for one direction) at `((∏ᵢ Gᵢ ^ eᵢ) + Δ, Y)` with
  independent variables for `Gᵢ`, `Δ`, `Y`.
* We keep terms up to weight `r = ρD` in `Δ`. When substituting,
  higher terms will make no contribution to the desired jets.
  In two of the directions we plug in `Δ = 0` anyway.
* By stability and the direction hypotheses, each kept term contains
  `∏ᵢ (Gᵢ)₀ ^ (b i)`, with `b` here the full order to be removed,
  `b_e * P` in the manuscript. It's crucial to divide by this
  monomial before substituting; this controls degrees for the residual
  with no primality or exact-degree requirement on the substituted
  polynomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- Variable indices for the expansion. -/
inductive Var (ι : Type*)
  | factor (i : ι)
  | inc
  | other

variable {s : ℕ} {ι R : Type*}

namespace Var

/-- Specify the variables. -/
def assign (g : ι → R) (inc other : R) : Var ι → R
  | .factor i => g i
  | .inc => inc
  | .other => other

/-- Slot-zero index of a factor. -/
def base [NeZero s] (i : ι) : Var ι × Fin s := (.factor i, 0)

end Var

/-- Weight in the increment. -/
def incWt (p : ℕ) : Var ι × Fin s → ℝ :=
  scaledWt p (Var.assign 0 1 0)

variable (p : ℕ) [Fact p.Prime] [Fintype ι] [CommRing R]

/-- Formal expansion on independent variables. -/
def formal (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  waeval (p := p)
    ![(∏ i, wx (.factor i) ^ e i) + wx .inc, wx .other] f

/-- The kept part of that expansion. -/
def kept (r : ℝ) (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  keep (fun m => Finsupp.weight (incWt p) m ≤ r) (formal p e f)

/-- Residual in the independent variables. -/
def residual [NeZero s] (r : ℝ) (e b : ι → ℕ) (f : WP (Fin 2) s R) :
    WP (Var ι) s R :=
  divAxes (kept p r e f) Var.base b

end OAI.NumberTheory.ABC.Residual
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_Representatives
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witnesses for `HasResidual`

In each direction, take the formal residual and substitute according to
the digit polynomials. This is the construction used in proving
`ResidualLemma`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Residual MvPolynomial

variable {σ : Type} {E : ℕ}

/-- Slot expansion of a digit polynomial. -/
def digitW (p s : ℕ) [Fact p.Prime] :
    MvPolynomial σ ℤ →+* W p s (WP σ s (ZMod p)) :=
  expandW.comp (map (Int.castRingHom _))

/-- Powers removed formally in the factor variables. -/
def powers (p s : ℕ) (ε : ℝ) (T : ℕ) (i : Fin E) : ℕ :=
  p ^ (s - 1) * quota ε T i

variable (p s : ℕ) [Fact p.Prime]

/-- Polynomials to substitute into the formal expansion in direction `ℓ`. -/
def inputs (F : Form σ E) (ℓ : Fin 3) : Var (Fin E) → W p s (WP σ s (ZMod p)) :=
  Var.assign (fun i => digitW p s (F.g ℓ i))
    (digitW p s (discrepancy F.a ℓ)) (digitW p s (F.a (complementCoord ℓ)))

variable {p s}

/-- Common polynomial `Φ` whose jets we want to match. -/
def common (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) : WP σ s (ZMod p) :=
  waeval ![digitW p s (F.a 0), digitW p s (F.a 1)] f

/-- Witness for the residual in direction `ℓ`. -/
def rep [NeZero s] (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    WP σ s (ZMod p) :=
  waeval (inputs p s F ℓ)
    (residual p (ρ * (T * (p : ℝ) ^ (s - 1))) powIdx (powers p s ε T)
      (pull (p := p) (fromDir ℓ) f))

end OAI.NumberTheory.ABC.Rational.Representatives
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_Splitting
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From residuals to polynomial certificates

Interface for the arguments ending Section 4. Assume for each of the
three entries the existence of a representative for a common Witt
jet with prescribed factors, and residual degree/energy bounds. We
separate the ordinary Taylor coordinates, obtaining agreement on
product jets. Coefficient pairing then gives a polynomial certificate
for the integral probes upon reduction, as required in the finite
obstruction.

The bound on the degree of the certificate is relaxed here
to a factor `s^2` instead of `s+4`. The variable count can be as
large as `T`. Everything is over the prime field.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.ABC.Witt

def SplitLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {σ ι : Type}
    [Fintype σ] [DecidableEq σ] {E : ℕ}
    {F : Form σ E} {ε ρ : ℝ} {T : ℕ} {z : ι → σ → ℤ} {iStar : ι},
    HasResidual p s F ε ρ T z iStar →
    3 ≤ s → 0 ≤ ρ → ρ ≤ 1 → Fintype.card σ ≤ T →
    let J := ⌊ρ * T⌋₊
    let D := T * (p : ℝ) ^ (s - 1)
    HasCert
      (fun i j => (z i j : W p s (ZMod p)))
      (fun i ℓ => (F.S ε T J (z i) ℓ).map Int.cast)
      0 iStar ((s : ℝ)^2 * D) (ρ * D)

end OAI.NumberTheory.ABC.Rational
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Split_Core
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two sets of variables

Throughout the last constructions of Section 4 we use one Witt variable
`Z` and one ordinary variable `t` per input coordinate. We arrange these
as polynomials in `t` with coefficients depending on `Z`. We bound the two
degrees separately, and use two truncations of coefficients of expansions
at points, or product jets.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- Polynomials in ordinary variables with coefficients scalar polynomials
on Witt vectors. -/
abbrev Mixed (σ : Type*) (s : ℕ) (K : Type*) [CommRing K] :=
  MvPolynomial σ (WP σ s K)

variable {p s : ℕ} {σ K : Type*} [CommRing K]

/-- Regard an ordinary polynomial as independent of the Witt variables. -/
def ordinary : MvPolynomial σ K →+* Mixed σ s K := map C

/-- Translate the ordinary variables. -/
def ordShift (x : σ → K) : Mixed σ s K →ₐ[WP σ s K] Mixed σ s K :=
  translate (C ∘ x)

/-- Degree bound in the Witt variables. -/
def WittDeg (p : ℕ) (D : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m, Deg (wt p) D (f.coeff m)

/-- Rectangular truncation: product jets on the Witt side at `z`, on
the ordinary side around zero. -/
def Rect [Fact p.Prime] (z : σ → W p s K) (d : ℝ) (J : ℕ)
    (f g : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, m.degree ≤ J → Jet z d (f.coeff m) (g.coeff m)

end OAI.NumberTheory.ABC.Split
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_JetBasic
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.W.base_teich _root_.OAI.NumberTheory.ABC.Witt.W.single_zero _root_.OAI.NumberTheory.ABC.Witt.W.slot_single _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary Witt jets

Equality of jets (`Jet`) is defined using a lower bound on weights,
after translation. Here are the basic consequences: coefficient
interpretation, compatibility with degree cutoffs and point evaluation,
and ring congruence rules.
-/

section

namespace OAI.NumberTheory.ABC.Witt.Jet

open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R]
variable {z : σ → W p s R} {d e : ℝ} {f g u v : WP σ s R}

@[simp, refl] theorem refl (f : WP σ s R) : Jet z d f f := by
  simp [Jet]

end OAI.NumberTheory.ABC.Witt.Jet
end
end

section
-- module Solutions.OAIQ842AE.ABC_Split_Rect
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds in Witt variables and product jets

For our mixed polynomials we use `totalDegree` (in ordinary variables)
and `WittDeg` in Witt variables. And we express equality on product
jets by `Rect`. We need to add and multiply, respecting those bounds
and congruences.
-/

section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K ι : Type*} {p s : ℕ} [CommRing K]
variable {f g u v : Mixed σ s K} {d e : ℝ} {a b : WP σ s K}

variable [Fact p.Prime] {z : σ → W p s K} {J : ℕ}

@[refl] theorem Rect.refl (f : Mixed σ s K) : Rect z d J f f :=
  fun _ _ => .refl _

end OAI.NumberTheory.ABC.Split
end
end

section
-- module Solutions.OAIQ842AE.ABC_Split_Taylor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separating ordinary variables: Taylor identities

Here `t` denotes our ordinary variables. A polynomial in `t` evaluated
at a tuple `U` of Witt polynomials equals its Taylor expansion around
`t` using displacement `U-t`. And we track total degree in `t` in
terms involving divisibility of low Taylor coefficients.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} {s : ℕ} [CommRing K]

/-- Powers of the displacement `U-t`. -/
def disp (U : σ → WP σ s K) (k : σ →₀ ℕ) : Mixed σ s K :=
  k.prod fun i n => (C (U i) - X i) ^ n

end OAI.NumberTheory.ABC.Split
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Split_Displacement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {K σ : Type*} [CommRing K]

def P (p s : ℕ) : ℝ := (p : ℝ) ^ (s-1)

def basePow (p s : ℕ) [NeZero s] (i : σ) : WP σ s K :=
  X (i, 0) ^ (p ^ (s-1))

def displacement (p s : ℕ) [NeZero s] (k : σ →₀ ℕ) : Mixed σ s K :=
  disp (basePow p s) k

variable [Fact p.Prime]

/-- Lower bound for joint weight (in terms after Witt shift). -/
def JointLow (z : σ → W p s K) (r : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, Low (wt p) (r - P p s * m.degree) (shift z (f.coeff m))

variable {z : σ → W p s K} {r r' : ℝ} {f g : Mixed σ s K}

variable [NeZero s]

/-- Center for ordinary variables corresponding to a Witt point. -/
def center (z : σ → W p s K) (i : σ) : K :=
  W.base (z i) ^ (p ^ (s-1))

end OAI.NumberTheory.ABC.Split
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Split_Encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [Field K] {s : ℕ} [NeZero s]

/-- A low-degree representative for `Φ` on all product jets,
with prescribed divisor. The bounds are for the complementary
factor `B`. -/
def Encoded (p : ℕ) [Fact p.Prime] (d : ℝ) (J : ℕ)
    (h : MvPolynomial σ K) (wd : ℝ) (td : ℕ) (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ B.totalDegree ≤ td ∧
    ∀ z : σ → W p s K, Rect z d J
      (ordShift (center z) (ordinary h * B)) (ordShift (center z) Φ)

end OAI.NumberTheory.ABC.Split
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_PolyAction_Coords
attribute [-simp] _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

lemma degree_opt (m : Option σ →₀ ℕ) : m.degree = m none + m.some.degree :=
  m.sum_option_index (fun _ x => x) (by intros; rfl) (by intros; rfl)

/-- Homogenize a monomial by including one extra variable. -/
def Mon.homogEquiv : Mon σ d ≃ {m : Option σ →₀ ℕ // m.degree = d} where
  toFun m := ⟨m.val.optionElim (d - m.val.degree), by
    rw [degree_opt, Finsupp.some_optionElim, Finsupp.optionElim_apply_none,
      Nat.sub_add_cancel m.le]⟩
  invFun m := ⟨m.val.some, by
    exact le_trans (Nat.le_add_left _ (m.val none))
      ((degree_opt m.val).symm.trans m.property).le⟩
  left_inv m := Mon.ext (Finsupp.some_optionElim _ _)
  right_inv m := Subtype.ext <| by
    change m.val.some.optionElim (d - m.val.some.degree) = m.val
    rw [show d - m.val.some.degree = m.val none by
          have := (degree_opt m.val).symm.trans m.property
          omega, Finsupp.optionElim_some]

@[simp] lemma Mon.homogEquiv_apply (m : Mon σ d) :
    (Mon.homogEquiv m).val = m.val.optionElim (d - m.val.degree) :=
  rfl

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Split_Pairing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The coefficient pairing identity

See Section 4.4. Pair an ordinary polynomial, via its coefficients, with
probe rows; the result consists of coefficients after translation and
multiplication. We include simultaneous families for convenience.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {J : ℕ} {d : ℝ}

/-- We can normalize to any monomial of degree ≤ J on the target
product jet by multiplying by a polynomial of bidegree ≤ (d, J). -/
def Normalizes (z : σ → W p s K) (d : ℝ) (J : ℕ) (x : σ → K) (Ω : Mixed σ s K) : Prop :=
  ∀ m : Mon σ J, ∃ V : Mixed σ s K,
    WittDeg p d V ∧ V.totalDegree ≤ J ∧
    Rect z d J (Ω * ordShift x V) (monomial m.val 1)

end OAI.NumberTheory.ABC.Split
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_ExpansionPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the transport path (§7.4)

For one step of the geometric grid, a word of simple-root moves reaches
each mask in the larger box. We index simultaneously by smaller and larger
box masks `g` and `u`, with an extra index for Hermite samples.

To follow the word to `u`, always start from `g`. By choice of the word,
the distribution at any prefix is insensitive (up to small matching
loss) to appending a short simple-root move. Thus, at each letter we may
temporarily append the node offsets required by the Hermite ride.

Finally, match the endpoints (`g * u`) to the larger box itself,
insensitive to left multiplication by `g`.

Iteration uses the budgets from `Schedule`. The word argument applies
to any routing, including the folded transports in effective abc.
-/

namespace OAI.NumberTheory.ABC.Transport.Expansion

open Decoder Filter
open Real (exp log)

section Word

variable {C : Type} [AddCommMonoid C] [Preorder C]

variable (boxes : BoxTheorems)
variable {s : ℕ} {R : Routing (G s ℤ) C}
variable {J : Type} [Fintype J]

/-- Common Hermite moves at this scale with node index `J`. -/
structure Lines (R : Routing (G s ℤ) C) (node : J → ℤ) (X : ℝ)
    (h : C) (ℓ : ℝ) : Prop where
  small (j : J) : |(node j : ℝ)| ≤ exp (X/4)
  ride (i : Fin s) (x : G s ℤ) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * X)) :
    R.ride (fun j => x * simple i (node j))
      (fun j => x * simple i t * simple i (node j)) h ℓ

end Word

end OAI.NumberTheory.ABC.Transport.Expansion
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_IRes
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions with entries in a fixed subring

Analogous to `Layout.Res`, requiring local matrices to have entries
in the subring (in particular we can limit the scalars to integral
elements at a finite place).
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

/-- Integral restriction, i.e. restriction via a pure kernel over the subring.
As for `Res`, intended for use under finiteness hypotheses. -/
def IRes {K S X Y : Type} [CommRing K] (R : Subring K)
    (L : Layout S X) (T : X → K) (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → R, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x, y)

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_BlockRestrictions
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharing versus blocks: integral versions

A shared control label permits us to combine restrictions by multiplexing.
In the other direction, if disjoint blocks can yield a common resource,
we can restrict their sum to obtain it tensored with a shared label.

Modified ports from
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` (`res_sum_shared`)
and `OAI.NumberTheory.Transcendence.Tensor.Flat.Profile` (`Block.extract`);
see those sources for further credits.
Main modification: keep the restricting kernels over a coefficient subring.
-/

noncomputable section

variable {X Y I S K : Type} [CommRing K] {R : Subring K}
  [Finite X] [Fintype I]

open OAI.NumberTheory.Transcendence.Tensor

variable {s : Finset S} {L : Layout S X} {M : Layout S Y}

/-- Given integral restrictions of a fixed tensor, tensoring it
with a control label lets us integrally restrict to the sum. -/
lemma OAI.NumberTheory.Transcendence.Tensor.Layout.IRes.sum_shared
    {T : X → K} {U : I → Y → K} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    (h : ∀ i, L.IRes R T M (U i)) :
    (L.prod (Layout.shared (Subtype.val : s → S) I)).IRes R
      (tmul T (OAI.NumberTheory.Transcendence.Tensor.shared s I K)) M (∑ i, U i) := by
  classical
  let := Fintype.ofFinite X
  have : Nonempty (↥s) := hs.to_subtype
  simp only [Layout.IRes, finsum_eq_sum_of_fintype] at h ⊢
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice fun i =>
    (hf i).1.factor_nonempty s hs
      ((L.supp_prod M).trans (Set.union_subset hL hM))
  -- Each site uses its shared input to choose the local kernel.
  let k (a : s) (p : (X × (s → I)) × Y) :=
    g (p.1.2 a) a (p.1.1, p.2)
  refine ⟨fun p => ∏ a, k a p,
    Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q e
    dsimp only [k]
    rw [e.1.2 a rfl]
    exact (hg _).1 _ _ _ ⟨e.1.1, e.2⟩
  intro y
  simp only [Finset.sum_apply, Fintype.sum_prod_type, tmul_apply,
    fun i => (hf i).2, mul_assoc, ← Finset.mul_sum, Layout.sum_shared_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hg i).2, ← Finset.prod_attach]
  rfl
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_View_Defs
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- A system of site-local views, specified by the equivalence relation
of having the same local data. -/
structure View (S X : Type) where
  /-- At each site, agreement of the available information. -/
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}

namespace View

variable {S S' X Y : Type} {A : Type*}

@[ext]
theorem ext {V W : View S X} (h : ∀ s x y, V.rel s x y ↔ W.rel s x y) : V = W := by
  have e : V.rel = W.rel := by funext s x y; exact propext (h ..)
  cases V; cases W; cases e; rfl

/-- Sites with some information. -/
def supp (V : View S X) : Set S := {s | ∃ x y, ¬ V.rel s x y}

@[refl, simp]
theorem refl (V : View S X) (s : S) (x : X) : V.rel s x x :=
  (V.equivalence s).refl x

@[symm]
theorem symm (V : View S X) {s : S} {x y : X} (h : V.rel s x y) : V.rel s y x :=
  (V.equivalence s).symm h

theorem trans (V : View S X) {s : S} {x y z : X}
    (h : V.rel s x y) (k : V.rel s y z) : V.rel s x z :=
  (V.equivalence s).trans h k

/-- Weak to strong information order. -/
instance instPartialOrder : PartialOrder (View S X) where
  le V W := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ l := h (k l)
  le_antisymm _ _ h k := ext fun _ _ _ => ⟨fun l => k l, fun l => h l⟩

/-- Bottom: no information. -/
instance instOrderBot : OrderBot (View S X) where
  bot :=
    { rel := fun _ _ _ => True
      equivalence := fun _ => ⟨fun _ => ⟨⟩, fun _ => ⟨⟩, fun _ _ => ⟨⟩⟩
      fin := by simp }
  bot_le _ _ _ _ _ := trivial

@[simp]
theorem rel_bot (s : S) (x y : X) : (⊥ : View S X).rel s x y := trivial

/-- Supremum: combined information. -/
instance instSemilatticeSup : SemilatticeSup (View S X) where
  sup V W :=
    { rel := fun s x y => V.rel s x y ∧ W.rel s x y
      equivalence := fun _ =>
        ⟨fun x => ⟨V.refl _ x, W.refl _ x⟩,
         fun h => ⟨V.symm h.1, W.symm h.2⟩,
         fun h k => ⟨V.trans h.1 k.1, W.trans h.2 k.2⟩⟩
      fin := (V.fin.union W.fin).subset (by
        rintro s ⟨x, y, h⟩
        rcases not_and_or.mp h with h | h
        · exact Or.inl ⟨x, y, h⟩
        · exact Or.inr ⟨x, y, h⟩) }
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h k _ _ _ l := ⟨h l, k l⟩

@[simp]
theorem rel_sup (V W : View S X) (s : S) (x y : X) :
    (V ⊔ W).rel s x y ↔ V.rel s x y ∧ W.rel s x y := Iff.rfl

/-- Relabel the data via a function. -/
def comap (V : View S X) (f : Y → X) : View S Y where
  rel s x y := V.rel s (f x) (f y)
  equivalence _ :=
    ⟨fun _ => V.refl .., fun h => V.symm h, fun h k => V.trans h k⟩
  fin := V.fin.subset (by
    rintro s ⟨x, y, h⟩
    exact ⟨_, _, h⟩)

@[simp]
theorem rel_comap (V : View S X) (f : Y → X) (s : S) (x y : Y) :
    (V.comap f).rel s x y ↔ V.rel s (f x) (f y) := Iff.rfl

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S X : Type}

/-- Every finite layout gives a view. -/
def view [Finite X] (L : Layout S X) : OAI.NumberTheory.ExtendedRiemannHypothesis.View S X where
  rel := L.rel
  equivalence := L.equivalence
  fin := L.finite_supp

@[simp]
theorem rel_view [Finite X] (L : Layout S X) (s : S) (x y : X) :
    L.view.rel s x y ↔ L.rel s x y := Iff.rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_IResAPI
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral restrictions

Analogous to unrestricted `Layout.Res`. Adapting in particular
the transitivity proof of `OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions`.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S X Y Z K : Type} [CommRing K] {R : Subring K}
  {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {T : X → K} {U : Y → K} {V : Z → K}

theorem ires_iff [Fintype X] :
    L.IRes R T M U ↔ ∃ f : X × Y → R,
      (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x, y) := by
  simp only [IRes, finsum_eq_sum_of_fintype]

theorem IRes.pull [Finite X] (R : Subring K) (T : X → K)
    {f : Y → X} (hf : M.Local L f) : L.IRes R T M (fun y => T (f y)) := by
  classical
  let := Fintype.ofFinite X
  refine ires_iff.mpr ⟨_, pure_eq (L.local_fst M) (hf.comp (L.local_snd M)), fun y => ?_⟩
  simp [apply_ite (fun x : R => (x : K))]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

@[simp]
theorem rel_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (s : S) (x y : X) :
    (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t _ ih => simp [ih]

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

/-! ## Label changes and site changes -/

@[gcongr]
theorem comap_mono (h : V ≤ W) (r : Y → X) : V.comap r ≤ W.comap r :=
  fun _ _ _ k => h k

@[simp]
theorem comap_id (V : View S X) : V.comap id = V := rfl

@[simp]
theorem comap_bot (r : Y → X) : (⊥ : View S X).comap r = ⊥ := rfl

/-! ## Products -/

/-! ## Centering -/

/-! ## Separation -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Support -/

variable {S S' X Y : Type} {A : Type*}

@[simp]
theorem supp_bot : (⊥ : View S X).supp = ∅ := by
  simp [supp]

@[gcongr]
theorem supp_mono {V W : View S X} (h : V ≤ W) : V.supp ⊆ W.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨x, y, fun k => hn (h k)⟩

@[simp]
theorem supp_sup (V W : View S X) : (V ⊔ W).supp = V.supp ∪ W.supp := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (supp_mono le_sup_left) (supp_mono le_sup_right))
  rintro s ⟨x, y, hn⟩
  rcases not_and_or.mp hn with hn | hn
  · exact Or.inl ⟨x, y, hn⟩
  · exact Or.inr ⟨x, y, hn⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]

@[simp]
theorem supp_view (L : Layout S X) : L.view.supp = L.supp := rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_View_API
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pricing views

Restriction, reindexing, products, expansion, and basic values.

The restrictions here use kernels pure over a subring.
For a mixed classical/tensor system one may append outputs of a
pure kernel into layout-indexed labels; see `Price.cost_append`,
`Price.cost_kernel`. One may group arbitrarily many assignments
via a local function and add their coefficients; see
`Price.cost_push`. The case of perfect local coding in both
directions becomes simply `Price.cost_comap`. These operations
combine to avoid explicit manipulations with layouts and local
linear maps.

For converting to/from the bare `Price` API:
* Represent a layout-based tensor as a view: `Price.cost_view`.
* Represent a view on any layout via padding: `Price.cost_realize`.
* Collapse or change sites and pad at once: `Price.cost_map`.
* The latter also gives a fixed tensor to vary with site placement.

All apply directly to thermal or cold prices; many also work
for prices on abstract sites.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S X Y Z K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace FlexPrice

theorem val_le_of_ires (p : FlexPrice S v) [Finite X] [Finite Y]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    (h : L.IRes R T M U) :
    p.val M U ≤ p.val L T := by
  let := Fintype.ofFinite X
  obtain ⟨k, hk, he⟩ := Layout.ires_iff.mp h
  exact p.mono_kernel (hk.hom R.subtype) (fun i => hR _ (k i).property) he

theorem integral_bot (p : FlexPrice S v) : ∀ a ∈ (⊥ : Subring K), v a ≤ 1 := by
  intro a ha
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp ha
  exact p.ultra.apply_intCast_le_one

end FlexPrice

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]

theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]

/-! ## Wires -/

/-! ## Exact supply -/

/-! ## Short sums -/

/-! ## Tensor price upper bounds -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Price_Sums
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

variable {s : Finset Plane}

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

/-! ### Selector scaling -/

/-! ### Sharp sum bounds -/

lemma le_of_slow (I : Type) [Finite I] {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * 2 ^ (c * bits (I → Fin (n + 1)))) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ => y * (2:ℝ) ^ (c * ε)) (𝓝[>] 0)
      (𝓝 (y * (2:ℝ) ^ (c * (0:ℝ)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.rpow
      (tendsto_const_nhds.mul nhdsWithin_le_nhds) (.inl (by norm_num)))
  rw [mul_zero, Real.rpow_zero, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
    (eventually_bits_types I (show 0 < ε from hε))).exists
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ((h n).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  gcongr
  norm_num

/-! ### Direct sum -/

end Profile

/-! ### Dropping labels -/

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Direct
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : FlexPrice S v)

/-- A crude sum bound (on tensors placed on sites in `s`):
there exists `c` such that a sum costs at most the maximum price plus
`c` times log of the number of terms. -/
@[expose] def Crude (s : Finset S) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
      L.supp ⊆ s →
      ∀ (T : I → X → K) {b : WithBot ℝ}, (∀ i, p.val L (T i) ≤ b) →
        p.val L (∑ i, T i) ≤ b + ↑(c * Real.log (Fintype.card I))

/-- Soft sum inequality, on a finite set of sites, at a given width. -/
@[expose] def Fold (s : Finset S) (w : ℝ) : Prop :=
  ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
    L.supp ⊆ s →
    ∀ T : I → X → K, p.val L (∑ i, T i) ≤ soft w (fun i => p.val L (T i))

lemma Fold.crude {p : FlexPrice S v} {s : Finset S} {w : ℝ}
    (h : p.Fold s w) (hw : 0 ≤ w) : p.Crude s :=
  ⟨w, hw, fun hL T _ hub => (h hL T).trans (soft_le_add_log_card hw hub)⟩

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

abbrev word (T : I → X → K) (f : Fin n → I) := tpi (fun j => T (f j))

omit [Finite X] in
lemma pow_expand (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f, word T f := by
  funext x
  simp [word, Fintype.prod_sum]

omit [Fintype I] in
lemma word_ires (R : Subring K) (L : Layout S X) (T : I → X → K)
    {f g : Fin n → I} (h : wordType f = wordType g) :
    (L.pow n).IRes R (word T f) (L.pow n) (word T g) := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq h
  have hf : (L.pow n).Local (L.pow n) (fun x j => x (e j)) :=
    fun _ _ _ h j => h _
  have eq : (fun x => word T f (fun j => x (e j))) = word T g := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.IRes.pull _ _ hf

abbrev Fiber (a : I → Fin (n + 1)) := {f // wordType f = a}

-- Total soft budget for words of type a.
def pot (w : ℝ) (L : Layout S X) (T : I → X → K) (a : I → Fin (n + 1)) :=
  soft w fun f : Fiber a => p.val (L.pow n) (word T f.val)

open scoped Classical in
lemma soft_expand (w : ℝ) (L : Layout S X) (T : I → X → K) (n : ℕ) :
    n • soft w (fun i => p.val L (T i)) =
      soft w (fun a : I → Fin (n + 1) => pot p w L T a) := by
  rw [nsmul_soft]
  simp only [pot, word, Layout.pow, p.val_tpi]
  exact soft_fiberwise w wordType _

lemma pot_eq (w : ℝ) (L : Layout S X) (T : I → X → K)
    {a : I → Fin (n + 1)} (f : Fiber a) :
    pot p w L T a = p.val (L.pow n) (word T f.val) +
      ↑(w * Real.log (Fintype.card (Fiber a))) := by
  have : Nonempty (Fiber a) := ⟨f⟩
  rw [pot, ← soft_const]
  refine congrArg _ (funext fun g => ?_)
  have h := f.property.trans g.property.symm
  exact le_antisymm (p.val_le_of_ires p.integral_bot (word_ires _ L T h))
    (p.val_le_of_ires p.integral_bot (word_ires _ L T h.symm))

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

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Envelope_Cost
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The cost

For a cold price H and nonarchimedean absolute value v,
the raw cost of a tensor is H plus the log max v-norm.
It is a flexible price for v.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor

variable {K S X Y : Type} [Field K] (v : AbsoluteValue K ℝ)

/-- Logarithm of supremal absolute value among entries (finite format). -/
def logSup (T : X → K) : WithBot ℝ := ⨆ x, logBot (v (T x))

variable [Finite X] [Finite Y]

lemma entry_le_logSup (T : X → K) (x : X) :
    logBot (v (T x)) ≤ logSup v T :=
  Finite.le_ciSup (fun x => logBot (v (T x))) x

omit [Finite X] in
lemma logSup_le {T : X → K} {a : WithBot ℝ}
    (h : ∀ x, logBot (v (T x)) ≤ a) : logSup v T ≤ a :=
  ciSup_le' h

omit [Finite X] in
lemma logSup_nonpos {T : X → K} (h : ∀ x, v (T x) ≤ 1) :
    logSup v T ≤ 0 :=
  logSup_le v fun x => (logBot_mono (v.nonneg _) (h x)).trans_eq logBot_one

lemma logSup_eq_bot (T : X → K) : logSup v T = ⊥ ↔ T = 0 := by
  constructor
  · intro h
    funext x
    have := entry_le_logSup v T x
    rwa [h, le_bot_iff, logBot_eq_bot, v.eq_zero] at this
  · rintro rfl
    exact le_bot_iff.mp <| logSup_le v (by simp)

lemma add_logSup_le {a b : WithBot ℝ} {T : X → K}
    (h : ∀ x, a + logBot (v (T x)) ≤ b) : a + logSup v T ≤ b := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [(logSup_eq_bot v T).mpr (Subsingleton.elim ..)]
    simp
  obtain ⟨x, hx⟩ := Finite.exists_max (fun x => logBot (v (T x)))
  exact (add_le_add le_rfl (logSup_le v hx)).trans (h x)

lemma logSup_tmul (T : X → K) (U : Y → K) :
    logSup v (tmul T U) = logSup v T + logSup v U := by
  apply le_antisymm
  · refine logSup_le v fun i => ?_
    rw [tmul_apply, map_mul, logBot_mul]
    exact add_le_add (entry_le_logSup ..) (entry_le_logSup ..)
  · refine add_logSup_le v fun y => ?_
    rw [add_comm]
    refine add_logSup_le v fun x => ?_
    rw [add_comm, ← logBot_mul, ← map_mul]
    exact entry_le_logSup v (tmul T U) (x, y)

lemma logSup_smul (c : K) (T : X → K) :
    logSup v (c • T) = logBot (v c) + logSup v T := by
  apply le_antisymm
  · refine logSup_le v fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, logBot_mul]
    exact add_le_add le_rfl (entry_le_logSup ..)
  · refine add_logSup_le v fun x => ?_
    rw [← logBot_mul, ← map_mul]
    exact entry_le_logSup v (c • T) x

variable {v} (hv : IsNonarchimedean v)
include hv

lemma logBot_sum_le {I : Type*} [Fintype I] {t : I → K} {a : WithBot ℝ}
    (h : ∀ i, logBot (v (t i)) ≤ a) : logBot (v (∑ i, t i)) ≤ a := by
  rcases isEmpty_or_nonempty I with he | hn
  · simp
  obtain ⟨i, -, hi⟩ := hv.finset_image_add_of_nonempty t Finset.univ_nonempty
  exact (logBot_mono (v.nonneg _) hi).trans (h i)

lemma logSup_sum_le {I : Type*} [Fintype I] {T : I → X → K} {a : WithBot ℝ}
    (h : ∀ i, logSup v (T i) ≤ a) : logSup v (∑ i, T i) ≤ a := by
  refine logSup_le v fun x => ?_
  rw [Finset.sum_apply]
  exact logBot_sum_le hv fun i => (entry_le_logSup ..).trans (h i)

/-- The raw cost. -/
def cost (H : FlexPrice S (trivAV K)) : FlexPrice S v where
  ultra := hv
  val L T := H.val L T + logSup v T
  val_eq_bot := by simp [H.val_eq_bot, logSup_eq_bot]
  val_tmul L M T U := by
    rw [H.val_tmul, logSup_tmul, add_add_add_comm]
  val_smul L c T := by
    rw [H.val_smul, logSup_smul]
    by_cases hc : c = 0
    · simp [hc]
    · rw [trivAV_eq_one hc, logBot_one, zero_add, add_left_comm]
  mono_kernel hk hi h := by
    refine add_le_add (H.mono_kernel hk (fun _ => trivAV_le_one _) h) ?_
    refine logSup_le v fun y => ?_
    rw [h]
    refine logBot_sum_le hv fun x => ?_
    rw [map_mul]
    exact (logBot_mono (mul_nonneg (v.nonneg _) (v.nonneg _))
      (mul_le_of_le_one_right (v.nonneg _) (hi _))).trans (entry_le_logSup ..)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_ThermalPrice_Eigenvector
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Common eigenvector lemma

An elementary multiplicative extraction technique in the spirit of
Perron–Frobenius. Applies to a cone with compact normalized slice,
closed under a family of shifts, orbit coordinates uniformly bounded
by multiples of the normalizing coordinate.

The trick used here: impose the closed tests “shift by x is ≥ scalar
b throughout, or is ≤ throughout”. To add such a test, pass to
Cesàro sums of iterates (shifted and divided by b), and normalize.
Commutation preserves older tests. If normalizers before division
tend to infinity, compactness gives the ≥ side; otherwise we get ≤.

Requesting ≥ for a single target shift at all growth rates seen
infinitely often from a given input, then adding the tests for all
shifts, gives a common eigenvector realizing (at least) those rates.

We state this in a form suited to tensor applications where
commutations and unit laws are only literal at the level of the
evaluations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Filter Topology

structure Extract (X : Type*) where
  ok : (X → ℝ) → Prop
  e : X
  act : X → X → X
  nonneg {p} : ok p → ∀ y, 0 ≤ p y
  smul {p} : ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)
  add {p q} : ok p → ok q → ok (p + q)
  shift {p} : ok p → ∀ x, ok (p ∘ act x)
  unit {p} : ok p → ∀ x, p (act x e) = p x
  commute {p} : ok p → ∀ x y z, p (act x (act y z)) = p (act y (act x z))
  bound (x) : ∃ C, ∀ p, ok p → p x ≤ C * p e
  closed : IsClosed {p | ok p}

namespace Extract

variable {X : Type*} (E : Extract X)

def slice : Set (X → ℝ) := {p | E.ok p ∧ p E.e = 1}

lemma compact : IsCompact E.slice := by
  choose C h using E.bound
  have K := isCompact_univ_pi (fun x => isCompact_Icc (a := (0:ℝ)) (b := C x))
  refine K.of_isClosed_subset (E.closed.inter (isClosed_eq (continuous_apply E.e) continuous_const)) ?_
  intro p hp x _
  exact ⟨E.nonneg hp.1 x, by simpa [hp.2] using h x p hp.1⟩

/-- A closed half-test. -/
def half (x : X) (a b : ℝ) : Set (X → ℝ) :=
  {p | ∀ z, a * p z ≤ b * p (E.act x z)}

def split (x : X) (a : ℝ) := E.half x a 1 ∪ E.half x (-a) (-1)

lemma closed_half (x : X) (a b : ℝ) : IsClosed (E.half x a b) := by
  unfold half; rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_le (by fun_prop) (by fun_prop)

lemma closed_split (x : X) (a : ℝ) : IsClosed (E.split x a) :=
  (E.closed_half ..).union (E.closed_half ..)

def keeps (p q : X → ℝ) : Prop := ∀ x a b, p ∈ E.half x a b → q ∈ E.half x a b

lemma keeps_smul {p q : X → ℝ} (h : E.keeps p q) (c : ℝ) (hc : 0 ≤ c) : E.keeps p (c • q) := by
  intro x a b hp z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h x a b hp z) hc

lemma keeps_add {p q r : X → ℝ} (h : E.keeps p q) (g : E.keeps p r) : E.keeps p (q + r) := by
  intro x a b hp z
  rw [Pi.add_apply, Pi.add_apply, mul_add, mul_add]
  exact add_le_add (h x a b hp z) (g x a b hp z)

lemma keeps_shift {p q : X → ℝ} (hq : E.ok q) (h : E.keeps p q) (y : X) :
    E.keeps p (q ∘ E.act y) := by
  intro x a b hp z
  rw [Function.comp_apply, Function.comp_apply, E.commute hq y x]
  exact h x a b hp _

def growth (p : X → ℝ) (x : X) (b : ℝ) : Prop :=
  ∃ᶠ n in atTop, b ^ n ≤ p ((E.act x)^[n] E.e)

lemma step {p} (hp : p ∈ E.slice) (x : X) {b : ℝ} (hb : 0 < b) :
    ∃ q ∈ E.slice, E.keeps p q ∧ q ∈ E.split x b ∧
      (E.growth p x b → q ∈ E.half x b 1) := by
  let f (n : ℕ) (y : X) := p ((E.act x)^[n] y) / b ^ n
  have f0 : f 0 = p := by ext; simp [f]
  have fs (n) : f (n+1) = b⁻¹ • (f n ∘ E.act x) := by
    ext; simp only [f, Function.iterate_succ_apply, pow_succ, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, div_mul_eq_div_div, ← div_eq_inv_mul]
  have fo (n) : E.ok (f n) ∧ E.keeps p (f n) := by
    induction n with
    | zero => rw [f0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [fs]
      exact ⟨E.smul (E.shift ih.1 x) _ (by positivity),
        E.keeps_smul (E.keeps_shift ih.1 ih.2 x) _ (by positivity)⟩
  have fn n := E.nonneg (fo n).1

  let t (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i
  have t0 : t 0 = p := by simp [t, f0]
  have ts (n) : t (n+1) = t n + f (n+1) := Finset.sum_range_succ _ _
  have t1 (n) : 1 ≤ t n E.e := by
    induction n with
    | zero => rw [t0, hp.2]
    | succ n ih => rw [ts, Pi.add_apply]; exact ih.trans (le_add_of_nonneg_right (fn _ _))
  have toK (n) : E.ok (t n) ∧ E.keeps p (t n) := by
    induction n with
    | zero => rw [t0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [ts]
      exact ⟨E.add ih.1 (fo _).1, E.keeps_add ih.2 (fo _).2⟩
  have tel (n) (y) : t n (E.act x y) = b * (t n y + f (n+1) y - p y) := by
    have fact (m) : f m (E.act x y) = b * f (m+1) y := by
      simp [fs, mul_inv_cancel_left₀ hb.ne']
    induction n with
    | zero => simpa [t0, f0] using fact 0
    | succ n ih =>
      rw [ts, Pi.add_apply, Pi.add_apply, ih, fact]
      ring

  let g (n) := (t n E.e)⁻¹ • t n
  have tp (n) := zero_lt_one.trans_le (t1 n)
  have gm n : g n ∈ E.slice :=
    ⟨E.smul (toK n).1 _ (inv_pos.mpr (tp n)).le, inv_mul_cancel₀ (tp n).ne'⟩
  have gk n := E.keeps_smul (toK n).2 _ (inv_pos.mpr (tp n)).le

  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ul : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨q,hq,hq'⟩ := E.compact.ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ n : ℕ in u, g n ∈ E.slice from .of_forall gm))
  have tend : Tendsto g u (𝓝 q) := hq'
  have tq := tendsto_pi_nhds.mp tend
  refine ⟨q, hq, fun x a c h => (E.closed_half ..).mem_of_tendsto tend
    (.of_forall fun n => gk n x a c h), ?_⟩

  by_cases hs : Summable (fun n => f n E.e)
  · have hng : ¬E.growth p x b := by
      intro hg
      obtain ⟨n,hl,hr⟩ := (hg.and_eventually
        (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
      exact (not_lt_of_ge ((le_div_iff₀ (pow_pos hb n)).mpr (by simpa using hl))) hr
    refine ⟨Or.inr ?_, fun h => (hng h).elim⟩
    intro y
    rw [neg_mul, neg_mul, one_mul, neg_le_neg_iff, ← add_zero (q y)]
    obtain ⟨C,hC⟩ := E.bound y
    have fz : Tendsto (fun n => f (n+1) y) u (𝓝 0) := by
      refine squeeze_zero (fun n => fn _ _) (fun n => hC _ (fo _).1) ?_
      simpa using (hs.tendsto_atTop_zero.comp ((tendsto_add_atTop_nat 1).mono_left ul)).const_mul C
    refine le_of_tendsto_of_tendsto (tq _) (((tq y).add fz).const_mul b) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul]
    rw [tel, mul_left_comm]
    gcongr
    rw [mul_sub, mul_add]
    exact (sub_le_self _ (mul_nonneg (inv_pos.mpr (tp n)).le (E.nonneg hp.1 y))).trans
      (add_le_add le_rfl (mul_le_of_le_one_left (fn _ _) (inv_le_one_of_one_le₀ (t1 n))))
  · suffices h : q ∈ E.half x b 1 from ⟨Or.inl h, fun _ => h⟩
    have ts' : Tendsto (fun n => t n E.e) u atTop := by
      simp only [t, Finset.sum_apply]
      exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => fn n E.e)).mp hs).comp
        ((tendsto_add_atTop_nat 1).mono_left ul)
    intro y
    rw [one_mul, ← sub_zero (q y), ← zero_mul (p y)]
    refine le_of_tendsto_of_tendsto (((tq y).sub
      (ts'.inv_tendsto_atTop.mul_const (p y))).const_mul b) (tq _) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    rw [tel, ← mul_sub, mul_left_comm b]
    gcongr
    · exact (inv_pos.mpr (tp n)).le
    · exact le_add_of_nonneg_right (fn _ _)

lemma split_to_mul {q} (hq : q ∈ E.slice)
    (h : ∀ x b, 0 < b → q ∈ E.split x b) (x y : X) : q (E.act x y) = q x * q y := by
  have qn := E.nonneg hq.1
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi (q x)))).mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : q x < b)
    rcases h x b ((qn _).trans_lt hb) with inc|dec
    · have := inc E.e
      rw [E.unit hq.1, hq.2, one_mul, mul_one] at this
      exact (hb.not_ge this).elim
    · simpa using dec y
  · rcases (qn x).eq_or_lt with hx | hx
    · simpa [← hx] using qn (E.act x y)
    refine le_of_tendsto_of_tendsto
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Iio (q x)))).mul_const _) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with b hb
    rcases h x b hb.1 with inc|dec
    · simpa using inc y
    · have := dec E.e
      rw [E.unit hq.1, hq.2, neg_one_mul, mul_one, neg_le_neg_iff] at this
      exact (hb.2.not_ge this).elim

/-- Multiplicative extraction, preserving orbit growth. -/
theorem find {p} (hp : p ∈ E.slice) (x : X) :
    ∃ q ∈ E.slice, (∀ y z, q (E.act y z) = q y * q z) ∧
      ∀ b, q x < b → ∀ᶠ n in atTop, p ((E.act x)^[n] E.e) < b ^ n := by
  classical
  let B := {r : ℝ // 0 < r ∧ E.growth p x r}
  let target := ⋂ b : B, E.half x b.1 1
  have nt : (E.slice ∩ target).Nonempty := by
    refine E.compact.inter_iInter_nonempty _ (fun _ => E.closed_half ..) (fun s => ?_)
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨p,hp,by simp⟩
    let b := s.max' hne
    obtain ⟨q,hq,_,_,h⟩ := E.step hp x b.property.1
    refine ⟨q,hq,Set.mem_iInter₂.mpr fun a ha z => ?_⟩
    exact (mul_le_mul_of_nonneg_right (show a.1 ≤ b.1 from s.le_max' a ha)
      (E.nonneg hq.1 _)).trans (h b.property.2 z)
  have ct : IsCompact (E.slice ∩ target) :=
    E.compact.inter_right (isClosed_iInter fun _ => E.closed_half ..)
  refine Exists.elim (ct.inter_iInter_nonempty
    (fun a : X × {r : ℝ // 0 < r} => E.split a.1 a.2.1) (fun _ => E.closed_split ..) ?_) ?_
  swap
  · rintro q ⟨⟨hq,ht⟩,hs⟩
    refine ⟨q,hq,E.split_to_mul hq (fun y a ha => Set.mem_iInter.mp hs ⟨y,a,ha⟩), ?_⟩
    intro b hb
    by_contra! hg
    have := Set.mem_iInter.mp ht ⟨b,(E.nonneg hq.1 x).trans_lt hb,hg⟩ E.e
    change b * _ ≤ _ at this
    rw [hq.2, E.unit hq.1, mul_one, one_mul] at this
    exact hb.not_ge this
  · intro s
    induction s using Finset.induction with
    | empty => simpa using nt
    | @insert a s _ ih =>
      obtain ⟨q', ⟨hq',ht'⟩, hs'⟩ := ih
      obtain ⟨q,hq,hk,hs,_⟩ := E.step hq' a.1 a.2.2
      refine ⟨q, ⟨hq, Set.mem_iInter.mpr fun b => hk _ _ _ (Set.mem_iInter.mp ht' b)⟩,
        Set.mem_iInter₂.mpr fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hs
      · exact Or.imp (hk _ _ _) (hk _ _ _) (Set.mem_iInter₂.mp hs' z hz)

end Extract

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Envelope_Extract
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open Filter OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

variable {M : Type*} [CommMonoid M] {p q : M → ℝ}

/-- `q` satisfies all homogeneous linear inequalities satisfied by
all shifts of `p`. -/
def OrbitCone (p q : M → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (a : ℝ) (b : I → ℝ) (x : M) (y : I → M),
    (∀ t, a * p (x * t) ≤ ∑ i, b i * p (y i * t)) →
      a * q x ≤ ∑ i, b i * q (y i)

namespace OrbitCone

lemma coeff_le (h : OrbitCone p q) {a b : ℝ} {x y : M}
    (hh : ∀ t, a * p (x * t) ≤ b * p (y * t)) :
    a * q x ≤ b * q y := by
  simpa using h a (fun _ : Unit => b) x (fun _ => y) (by simpa using hh)

lemma le_mul (h : OrbitCone p q) {b : ℝ} {x y : M}
    (hh : ∀ t, p (x * t) ≤ b * p (y * t)) :
    q x ≤ b * q y := by
  rw [← one_mul (q x)]
  apply h.coeff_le
  simpa using hh

lemma le (h : OrbitCone p q) {x y : M}
    (hh : ∀ t, p (x * t) ≤ p (y * t)) : q x ≤ q y := by
  rw [← one_mul (q y)]
  apply h.le_mul
  simpa using hh

lemma bound (h : OrbitCone p q) (hq : q 1 = 1) {x : M} {b : ℝ}
    (hh : ∀ t, p (x * t) ≤ b * p t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  apply h.le_mul
  simpa using hh

lemma le_sum (h : OrbitCone p q) {I : Type} [Fintype I] {x : M} {y : I → M}
    (hh : ∀ t, p (x * t) ≤ ∑ i, p (y i * t)) :
    q x ≤ ∑ i, q (y i) := by
  simpa using h 1 (fun _ => 1) x y (by simpa using hh)

lemma nonneg (h : OrbitCone p q) (hp : ∀ x, 0 ≤ p x) (x : M) : 0 ≤ q x := by
  rw [← one_mul (q x), ← zero_mul (q x)]
  exact h.coeff_le fun _ => by rw [zero_mul, one_mul]; apply hp

lemma refl (p : M → ℝ) : OrbitCone p p := by
  intro I _ a b x y h
  simpa using h 1

/-- Multiplicative extraction from a function via its orbit cone,
preserving growth at one target. -/
theorem extract (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M) :
    ∃ q : M →* ℝ, OrbitCone p q ∧
      ∀ b, q x < b → ∀ᶠ n : ℕ in atTop, p (x ^ n) < b ^ n := by
  let E : Extract M := {
    ok := OrbitCone p
    e := 1
    act := (· * ·)
    nonneg h := h.nonneg hn
    smul h c hc I _ a b x y hh := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h a b x y hh) hc
    add h h' I _ a b x y hh := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact add_le_add (h a b x y hh) (h' a b x y hh)
    shift h z I _ a b x y hh :=
      h a b (z * x) (fun i => z * y i) fun t => by
        simpa only [mul_assoc, mul_left_comm z] using hh (z * t)
    unit _ _ := congrArg _ (mul_one _)
    commute _ _ _ _ := congrArg _ (mul_left_comm ..)
    bound z := by
      obtain ⟨C, h⟩ := hb z
      exact ⟨C, fun q hq => hq.le_mul (by simpa using h)⟩
    closed := by
      simp only [OrbitCone, Set.ofPred_forall]
      repeat' refine isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
  }
  obtain ⟨q, ⟨hq, h1⟩, hm, hg⟩ := E.find (p := p) ⟨refl p, hu⟩ x
  refine ⟨⟨⟨q, h1⟩, hm⟩, hq, fun b h => ?_⟩
  simpa [E] using hg b h

end OrbitCone
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Envelope_Hull
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]

/-- Prices from all decompositions. -/
def offers (f : A → ℝ) (x : A) : Set ℝ :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → A), ∑ i, y i = x ∧
    r = ∑ i, f (y i)}

/-- Greatest subadditive minorant of a nonnegative function,
with value zero at zero. -/
def hull (f : A → ℝ) (x : A) := sInf (offers f x)

lemma single_mem_offers (f : A → ℝ) (x : A) : f x ∈ offers f x :=
  ⟨Unit, inferInstance, fun _ => x, by rw [Fintype.sum_unique], by rw [Fintype.sum_unique]⟩

lemma offers_nonempty (f : A → ℝ) (x : A) : (offers f x).Nonempty :=
  ⟨_, single_mem_offers ..⟩

variable {f : A → ℝ} {g : B → ℝ} (hf : ∀ x, 0 ≤ f x)
include hf

lemma offers_lower (x : A) : 0 ∈ lowerBounds (offers f x) := by
  rintro _ ⟨I, _, y, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => hf _

lemma hull_glb (x : A) : IsGLB (offers f x) (hull f x) :=
  isGLB_csInf (offers_nonempty ..) ⟨_, offers_lower hf _⟩

lemma hull_nonneg (x : A) : 0 ≤ hull f x := (hull_glb hf _).2 (offers_lower hf _)

lemma hull_le (x : A) : hull f x ≤ f x := (hull_glb hf _).1 (single_mem_offers ..)

lemma hull_zero : hull f 0 = 0 := by
  refine le_antisymm ((hull_glb hf _).1 ?_) (hull_nonneg hf _)
  exact ⟨Empty, inferInstance, 0, by simp, by simp⟩

lemma hull_add_le (x y : A) :
    hull f (x + y) ≤ hull f x + hull f y := by
  apply ((hull_glb hf _).add (hull_glb hf _)).2
  rintro _ ⟨_, ⟨I, _, z, rfl, rfl⟩, _, ⟨J, _, u, rfl, rfl⟩, rfl⟩
  exact (hull_glb hf _).1 ⟨I ⊕ J, inferInstance, Sum.elim z u, by simp, by simp⟩

lemma hull_sum_le {I : Type*} (s : Finset I) (x : I → A) :
    hull f (∑ i ∈ s, x i) ≤ ∑ i ∈ s, hull f (x i) :=
  Finset.apply_prod_le_sum_apply (α := Multiplicative A) (f := fun i => .ofAdd (x i)) s
    (fun x => hull f x.toAdd) (hull_zero hf).le (fun _ _ => hull_add_le hf ..)

lemma hull_map_le_mul (hg : ∀ y, 0 ≤ g y) (e : A →+ B) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x, g (e x) ≤ r * f x) (x : A) :
    hull g (e x) ≤ r * hull f x := by
  apply ((hull_glb hf _).mul_left hr).2
  rintro _ ⟨_, ⟨I, _, y, rfl, rfl⟩, rfl⟩
  dsimp only
  rw [map_sum, Finset.mul_sum]
  exact (hull_sum_le hg ..).trans <| Finset.sum_le_sum fun _ _ =>
    (hull_le hg _).trans (h _)

lemma hull_map_le (hg : ∀ y, 0 ≤ g y) (e : A →+ B)
    (h : ∀ x, g (e x) ≤ f x) (x : A) :
    hull g (e x) ≤ hull f x := by
  rw [← one_mul (hull f x)]
  exact hull_map_le_mul hf hg e zero_le_one (by simpa) x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_TensorPrice_Tensor
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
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

/-- A raw tensor. -/
structure Raw (K S : Type) [Field K] where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → K

attribute [instance] Raw.finite

variable {r s t : Raw K S}

namespace Raw

abbrev of [Finite X] (L : Layout S X) (T : X → K) : Raw K S := ⟨X, L, T⟩

def Iso (r s : Raw K S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)

lemma Iso.refl (r : Raw K S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩

lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩

lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩

lemma Iso.zero (h : Iso r s) (z : s.val = 0) : r.val = 0 :=
  let ⟨_, _, hv⟩ := h
  funext fun x => by rw [hv, z]; rfl

def Rel (r s : Raw K S) := Iso r s ∨ (r.val = 0 ∧ s.val = 0)

lemma Rel.zero (h : Rel r s) (z : s.val = 0) : r.val = 0 :=
  h.elim (fun i => i.zero z) And.left

lemma Rel.refl (r : Raw K S) : Rel r r := .inl (.refl r)
lemma Rel.symm (h : Rel r s) : Rel s r := h.imp Iso.symm And.symm
lemma Rel.trans (h : Rel r s) (g : Rel s t) : Rel r t := by
  rcases g with g|⟨z,z'⟩
  · exact h.imp (fun i => i.trans g) (fun zz => ⟨zz.1,g.symm.zero zz.2⟩)
  · exact .inr ⟨h.zero z,z'⟩

def isoSetoid (K S : Type) [Field K] : Setoid (Raw K S) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩

end Raw

/-- Object (modulo local permutations, or both zero). -/
def Obj (K S : Type) [Field K] := Quotient (Raw.isoSetoid K S)

def Raw.obj (r : Raw K S) : Obj K S := Quotient.mk _ r

lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Rel r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid K S) r s⟩

@[elab_as_elim]
lemma Obj.induct {motive : Obj K S → Prop} (o : Obj K S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk

lemma Obj.exists_rep (o : Obj K S) : ∃ r : Raw K S, r.obj = o :=
  Quotient.mk_surjective o

/-! ### Commutative monoid -/

abbrev Raw.one (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) (fun _ => 1)

abbrev Raw.prod (r s : Raw K S) : Raw K S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val)

lemma Raw.prod_zero_left (z : r.val = 0) : (r.prod s).val = 0 := by
  funext x
  change r.val x.1 * _ = 0
  rw [z]
  exact zero_mul _

lemma Raw.prod_zero_right (z : s.val = 0) : (r.prod s).val = 0 := by
  funext x
  change _ * s.val x.2 = 0
  rw [z]
  exact mul_zero _

instance instOneObj : One (Obj K S) := ⟨(Raw.one K S).obj⟩

instance instMulObj : Mul (Obj K S) where
  mul := Quotient.lift₂ (fun r s : Raw K S => (r.prod s).obj) (by
    intro r s r' s' h g
    rw [Raw.obj_eq]
    rcases (show Raw.Rel r r' from h) with ⟨e,he,hv⟩ | ⟨a,b⟩
    · rcases (show Raw.Rel s s' from g) with ⟨f,hf,hw⟩ | ⟨a,b⟩
      · exact .inl ⟨e.prodCongr f, fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
          fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩
      · exact .inr ⟨Raw.prod_zero_right a, Raw.prod_zero_right b⟩
    · exact .inr ⟨Raw.prod_zero_left a, Raw.prod_zero_left b⟩)

@[simp] lemma Raw.one_obj : (Raw.one K S).obj = 1 := rfl

@[simp] lemma Raw.prod_obj (r s : Raw K S) : (r.prod s).obj = r.obj * s.obj := rfl

instance instCommMonoidObj : CommMonoid (Obj K S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩

namespace Raw

abbrev pi [Fintype I] (R : I → Raw K S) : Raw K S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val)

@[simp] lemma pi_obj [Fintype I] (R : I → Raw K S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact .inl ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact .inl ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩

abbrev power (r : Raw K S) (n : ℕ) := pi (fun _ : Fin n => r)

@[simp] lemma power_obj (r : Raw K S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Mapping sites -/

abbrev map (f : S → S') (r : Raw K S) : Raw K S' :=
  .of (r.lay.map f) r.val

lemma map_prod (f : S → S') (r s : Raw K S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L (r.prod s).val) (Layout.map_prod ..)

lemma map_one (f : S → S') : map f (one K S) = one K S' := by
  refine congrArg (fun L => of L (one K S).val)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  ext
  simp

lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩

end Raw

abbrev Raw.zero (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) 0

instance instZeroObj : Zero (Obj K S) := ⟨(Raw.zero K S).obj⟩

@[simp] lemma Raw.zero_obj : (Raw.zero K S).obj = 0 := rfl

lemma Raw.obj_zero : r.obj = 0 ↔ r.val = 0 := by
  rw [← zero_obj, obj_eq]
  exact ⟨fun h => h.zero rfl, fun z => .inr ⟨z,rfl⟩⟩

lemma Raw.obj_ne : r.obj ≠ 0 ↔ r.val ≠ 0 := not_congr Raw.obj_zero

instance instCommMonoidWithZeroObj : CommMonoidWithZero (Obj K S) where
  zero_mul x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ ((Raw.zero K S).prod r)).mpr (Raw.prod_zero_left rfl)
  mul_zero x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ (r.prod (.zero K S))).mpr (Raw.prod_zero_right rfl)

def Obj.map (f : S → S') : Obj K S →*₀ Obj K S' where
  map_zero' := Raw.obj_zero.mpr rfl
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun r s h => Raw.obj_eq.mpr ((show r.Rel s from h).imp (fun i => i.map f) id))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)

@[simp] lemma Raw.map_obj (f : S → S') (r : Raw K S) :
    (r.map f).obj = Obj.map f r.obj := rfl

@[simp] lemma Obj.map_eq_zero (f : S → S') (x : Obj K S) : map f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj, Raw.obj_zero, Raw.obj_zero]

/-! ### Restriction -/

lemma Raw.res_zero (r : Raw K S) (z : s.val = 0) : r.lay.Res r.val s.lay s.val := by
  let := Fintype.ofFinite r.X
  rw [z]
  change r.lay.Res r.val s.lay (fun _ => 0)
  simpa using Layout.res_kernel r.val ((r.lay.prod s.lay).pure_const (0 : K))

lemma Raw.Rel.res (h : Rel r s) : r.lay.Res r.val s.lay s.val := by
  rcases h with i|z
  · obtain ⟨e,a,h⟩ := i.symm
    rw [funext h]
    exact Layout.res_pull _ a
  · exact Raw.res_zero r z.2

namespace Obj

/-- `x.Res y`: x restricts to y, supply to target. -/
def Res : Obj K S → Obj K S → Prop :=
  Quotient.lift₂ (fun r s : Raw K S => r.lay.Res r.val s.lay s.val) (by
    intro a b c d f g
    change a.Rel c at f
    change b.Rel d at g
    exact propext ⟨fun h => (f.symm.res.trans h).trans g.res,
      fun h => (f.res.trans h).trans g.symm.res⟩)

variable {x y z a b : Obj K S}

lemma res_obj : r.obj.Res s.obj ↔ r.lay.Res r.val s.lay s.val := Iff.rfl

@[refl] lemma Res.refl (x : Obj K S) : x.Res x := by
  induction x using Obj.induct
  exact res_obj.mpr (Layout.res_refl _ _)

@[trans] lemma Res.trans (h : x.Res y) (g : y.Res z) : x.Res z := by
  induction x using Obj.induct; induction y using Obj.induct; induction z using Obj.induct
  exact res_obj.mpr ((res_obj.mp h).trans (res_obj.mp g))

/-! ### Supports -/

def supp (x : Obj K S) : Set S := if x = 0 then ∅ else (Quotient.out x).lay.supp

@[simp] lemma supp_zero : (0 : Obj K S).supp = ∅ := ite_eq_left rfl

end Obj

/-! ### Wires and labels -/

namespace Raw

variable (K)

abbrev edge (a b : S) (X : Type) [Finite X] : Raw K S :=
  .of (.wire a b X) (wire X K)

@[simp]
lemma edge_ne (a b : S) (X : Type) [Finite X] [Nonempty X] : (edge K a b X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
  simp [wire] at g

variable (a b : S) [Finite X]

variable [Finite I]

abbrev label (f : I → S) (X : Type) [Finite X] : Raw K S :=
  .of (.shared f X) (shared I X K)

@[simp] lemma label_ne (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    (label K f X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (fun _ => Classical.arbitrary X)
  simp [shared] at g

end Raw

/-! ### Base change -/

variable {L : Type} [Field L]

abbrev Raw.base (f : K →+* L) (r : Raw K S) : Raw L S :=
  .of r.lay (fun i => f (r.val i))

lemma Raw.base_obj_zero (f : K →+* L) : (r.base f).obj = 0 ↔ r.obj = 0 := by
  rw [obj_zero,obj_zero,funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  change f (r.val i) = 0 ↔ r.val i = 0
  constructor
  · exact fun h => of_not_not fun g => ((isUnit_iff_ne_zero.mpr g).map f).ne_zero h
  · rintro h; rw [h,map_zero]

def Obj.base (f : K →+* L) : Obj K S →*₀ Obj L S where
  toFun := Quotient.lift (fun r => (r.base f).obj) (by
    intro r s h
    rcases h with ⟨e,a,h⟩ | ⟨z,z'⟩
    · exact Raw.obj_eq.mpr (.inl ⟨e,a,fun i => congrArg f (h i)⟩)
    · exact ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z)).trans
        ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z')).symm)
  map_zero' := (Raw.base_obj_zero (r := .zero K S) f).mpr rfl
  map_one' := show ((Raw.one K S).base f).obj = (Raw.one L S).obj from
    congrArg (fun t => (Raw.of (.subsingle S Unit) t).obj) (funext fun _ => map_one f)
  map_mul' x y := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    exact congrArg (fun t => (Raw.of (r.lay.prod s.lay) t).obj)
      (funext fun i => map_mul f (r.val i.1) (s.val i.2))

@[simp] lemma Raw.base_obj (f : K →+* L) : (r.base f).obj = Obj.base f r.obj := rfl

@[simp]
lemma Obj.base_eq_zero (f : K →+* L) (x : Obj K S) : base f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact Raw.base_obj_zero f

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Envelope_Minorant
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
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

abbrev chip [Finite X] (L : Layout S X) (T : X → K) :=
  (Raw.of L T).obj

lemma mul_chip [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    (T : X → K) (U : Y → K) :
    chip L T * chip M U = chip (L.prod M) (tmul T U) := rfl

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
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_FlexTopology
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pointwise topology for flexible prices

Here the field and absolute value are fixed. The object `TensorPrice.Raw` is
used just as an index set of placed tensors.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Set Topology

variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}

/-- A flexible price viewed as a function on placed tensors. -/
def pointwise (P : FlexPrice S v) (T : Raw K S) : WithBot ℝ := P.val T.lay T.val

instance instTopologicalSpace : TopologicalSpace (FlexPrice S v) :=
  .induced pointwise inferInstance

lemma isEmbedding_pointwise : IsEmbedding (pointwise (S := S) (v := v)) :=
  ⟨⟨rfl⟩, by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    suffices @f = @g by cases this; rfl
    funext X _ L T
    exact congrFun h (.of L T)⟩

@[fun_prop]
lemma continuous_val [Finite X] (L : Layout S X) (T : X → K) :
    Continuous (fun P : FlexPrice S v => P.val L T) :=
  (continuous_apply (.of L T)).comp isEmbedding_pointwise.continuous

@[fun_prop]
lemma continuous_real [Finite X] (L : Layout S X) (T : X → K) :
    Continuous (fun P : FlexPrice S v => P.real L T) := by
  by_cases h : T = 0
  · exact continuous_const.congr (f := fun _ => (⊥ : WithBot ℝ).unbotD 0)
      (fun P => congrArg (WithBot.unbotD 0) (P.val_eq_bot.2 h).symm)
  exact (WithBot.continuousOn_unbotD 0).comp_continuous
    (continuous_val L T) fun P => mt P.val_eq_bot.1 h

open Filter

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Envelope_Admissible
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem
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

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Height_Spec
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Envelope_Score
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom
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

end Setting
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Envelope_Wire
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

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Restrict
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_eq_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_exp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_expBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_eq_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.soft_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.soft_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.soft_eq_bot _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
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

/-- Restriction along any valuation-preserving field embedding. -/
def Price.restrict (P : Price W v) (i : K →+* A)
    (h : ∀ x, v (i x) = w x) : Price W w where
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  val L T := P.val L (i ∘ T)
  ultra x y := by
    simp only [← h, map_add]
    exact P.ultra _ _
  val_eq_bot := by simp [P.val_eq_bot, funext_iff]
  val_tmul L M T U := by
    rw [show i ∘ tmul T U = tmul (i ∘ T) (i ∘ U) from funext fun _ => map_mul i _ _,
      P.val_tmul]
  val_smul L c T := by
    rw [show i ∘ (c • T) = i c • (i ∘ T) from funext fun _ => map_mul i _ _,
      P.val_smul, h]
  mono_kernel hf hi hTU :=
    P.mono_kernel (hf.hom i) (fun a => (h _).le.trans (hi a)) (by simp [hTU])
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [show i ∘ (∑ j, T j) = ∑ j, i ∘ T j from funext (by simp)]
    apply P.direct hs hL
    intro a ha j k x y e hx hy
    exact hT a ha j k x y e (by simpa using hx) (by simpa using hy)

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
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_GrammarSocket
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace Multiset

variable {I J X Y : Type*}

/-- Tabulate a family as a multiset. Uses `Finite` rather than `Fintype`. -/
def tab [Finite I] (f : I → X) : Multiset X :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f

theorem tab_def [Fintype I] (f : I → X) : tab f = Finset.univ.val.map f := by
  rw [tab]
  congr!

theorem tab_eq_sum [Fintype I] (f : I → X) : tab f = ∑ i, ({f i} : Multiset X) := by
  rw [tab_def, Finset.sum_eq_multiset_sum]
  symm
  convert sum_map_singleton (Finset.univ.val.map f) using 1
  all_goals try with_reducible_and_instances rfl
  rw [map_map]; rfl

@[to_additive]
theorem prod_tab [Fintype I] [CommMonoid X] (f : I → X) : (tab f).prod = ∏ i, f i := by
  rw [tab_def]; rfl

variable [Finite I] [Finite J]

@[simp]
theorem map_tab (f : I → X) (g : X → Y) : (tab f).map g = tab (fun i => g (f i)) :=
  map_map ..

@[simp]
theorem mem_tab {f : I → X} {x : X} : x ∈ tab f ↔ ∃ i, f i = x := by
  simp [tab]

@[simp]
theorem card_tab (f : I → X) : card (tab f) = Nat.card I := by
  let := Fintype.ofFinite I
  simp [tab_def, Nat.card_eq_fintype_card]

theorem nodup_tab {f : I → X} : Nodup (tab f) ↔ Function.Injective f := by
  let := Fintype.ofFinite I
  simp [tab_def, nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]

theorem count_tab [DecidableEq X] (f : I → X) (x : X) :
    count x (tab f) = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm (a := x)]
  rfl

theorem tab_reindex (e : I ≃ J) (g : J → X) : tab (fun i => g (e i)) = tab g := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, tab_eq_sum]
  exact e.sum_comp (fun j => {g j})

theorem tab_eq_iff {f : I → X} {g : J → X} :
    tab f = tab g ↔ ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    classical
    have hall (x : X) : Nat.card {i // f i = x} = Nat.card {j // g j = x} := by
      rw [← count_tab, ← count_tab, h]
    let E (x : X) := Classical.choice (Finite.card_eq.mp (hall x))
    exact ⟨Equiv.ofFiberEquiv E, fun i => (Equiv.ofFiberEquiv_map E i).symm⟩
  · rintro ⟨e, h⟩
    rw [funext h, tab_reindex]

universe u

theorem exists_tab {Z : Type u} (m : Multiset Z) :
    ∃ (I : Type u) (_ : Fintype I) (f : I → Z), tab f = m := by
  classical
  refine ⟨m, inferInstance, (fun a => ↑a), ?_⟩
  rw [tab_def]
  exact m.map_univ_coe

/-- Re-align a lifted multiset to a chosen presentation. -/
theorem exists_tab_of_map_eq {p : Y → X} {m : Multiset Y} {f : I → X}
    (h : m.map p = tab f) :
    ∃ g : I → Y, tab g = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J, _, g, rfl⟩ := exists_tab m
  rw [map_tab] at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  exact ⟨(g <| e ·), tab_reindex .., fun i => (he i).symm⟩

theorem tab_ext {f : I → X} (hf : Function.Injective f) {p : Y → X}
    {g k : I → Y} (hg : ∀ i, p (g i) = f i) (hk : ∀ i, p (k i) = f i)
    (h : tab g = tab k) : g = k := by
  obtain ⟨e,he⟩ := tab_eq_iff.mp h
  funext i
  have : e i = i := hf <| by rw [← hk, ← he, hg]
  rw [he, this]

theorem tab_sigma {K : I → Type*} [∀ i, Finite (K i)] (f : Sigma K → X) :
    tab f = (tab fun i => tab fun j => f ⟨i,j⟩).sum := by
  let := Fintype.ofFinite I
  let (i : I) := Fintype.ofFinite (K i)
  rw [tab_eq_sum, sum_tab, Fintype.sum_sigma]
  simp_rw [tab_eq_sum]

theorem tab_prod (f : I × J → X) :
    tab f = (tab fun i => tab fun j => f (i,j)).sum := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, sum_tab, Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]

theorem filter_tab (p : X → Prop) [DecidablePred p] (f : I → X) :
    (tab f).filter p = tab (fun i : {i // p (f i)} => f i) := by
  let := Fintype.ofFinite I
  rw [tab_def, tab_def, filter_map]
  exact (Finset.univ_val_map_subtype_restrict f (p ∘ f)).symm

/-- A balanced tabulation can be paired involutively. -/
theorem tab_involutive {s : X → X} (hs : Function.Involutive s) {f : I → X}
    (h : tab f = tab (s ∘ f)) :
    ∃ g : I → I, Function.Involutive g ∧ ∀ i, f (g i) = s (f i) := by
  classical
  have hc (x : X) : Nat.card {i // f i = x} = Nat.card {i // f i = s x} := by
    rw [← count_tab f (s x), h, count_tab]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => hs.injective.eq_iff.symm))
  -- rank copies of each key
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun x => Finite.equivFin {i // f i = x})
  have fst (i : I) : (e i).1 = f i := rfl
  let flip (p : (x : X) × Fin (Nat.card {i // f i = x})) :
      (x : X) × Fin (Nat.card {i // f i = x}) := ⟨s p.1, Fin.cast (hc _) p.2⟩
  have flip2 : Function.Involutive flip := by
    intro p
    apply Sigma.ext (hs p.1)
    exact (Fin.heq_ext_iff (congrArg (fun x => Nat.card {i // f i = x}) (hs p.1))).mpr rfl
  refine ⟨(e.symm <| flip <| e ·), ?_, fun i => ?_⟩
  · simp [Function.Involutive, flip2 _]
  · rw [← fst, Equiv.apply_symm_apply]
    rfl

end Multiset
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

namespace Multiset

/-! Convenience lemmas: at most `(Nat.card α+1)^n` multisets of
cardinality ≤ n. -/

variable {α : Type*}

def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [length_toList]; omega),
          List.getElem?_eq_none (by rw [length_toList]; omega)]

end Multiset
end
end
end


