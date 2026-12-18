-- Prove2me | Definitions.hex_45.hex_d1.Def_OAIQ852BL002
-- name    : OAIQ852BL002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T01:40:19.044835+00:00
-- url     : https://prove2.me/theorems/45d1ce32-3fbd-52f1-bf84-4ea8a38253b0
-- title:
--   Definitions bundle OAIQ852BL002 of the split of OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math) at commit d8a83e9, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1084 declarations of OpenAI's Lean: 608 definitions, 67 inductive types or structures, 42 instances, 366 theorems and 1 other declaration. The definitions and types are `OAI.NumberTheory.Beal.Edwards.Search.root`, `OAI.NumberTheory.Beal.Eisenstein`, `OAI.NumberTheory.Beal.Eisenstein.SplitData`, `OAI.NumberTheory.Beal.Eisenstein.quo`, `OAI.NumberTheory.Beal.Eisenstein.sqrtm3`, `OAI.NumberTheory.Beal.Gauss.Arch`, `OAI.NumberTheory.Beal.Gauss.Arena`, `OAI.NumberTheory.Beal.Gauss.Arena.eval`, `OAI.NumberTheory.Beal.Gauss.Arena.num`, `OAI.NumberTheory.Beal.Gauss.Arena.scale`, `OAI.NumberTheory.Beal.Gauss.Arena.x`, `OAI.NumberTheory.Beal.Gauss.Orthogonal`, `OAI.NumberTheory.Beal.Gauss.PolyArch`, `OAI.NumberTheory.Beal.Gauss.SignArch`, `OAI.NumberTheory.Beal.Gauss.Trial.Typical`, `OAI.NumberTheory.Beal.Gauss.anorm`, `OAI.NumberTheory.Beal.Gauss.coeff`, `OAI.NumberTheory.Beal.Gauss.intPoly`, `OAI.NumberTheory.Beal.Gauss.mon`, `OAI.NumberTheory.Beal.Gauss.signed`, `OAI.NumberTheory.Beal.Gauss.wt`, `OAI.NumberTheory.Beal.Jets.Budget`, `OAI.NumberTheory.Beal.Jets.Coeff`, `OAI.NumberTheory.Beal.Jets.Coeff.act`, `OAI.NumberTheory.Beal.Jets.Fontaine`, `OAI.NumberTheory.Beal.Jets.Fontaine.Branch`, `OAI.NumberTheory.Beal.Jets.Fontaine.D`, `OAI.NumberTheory.Beal.Jets.Fontaine.Fraction`, `OAI.NumberTheory.Beal.Jets.Fontaine.Match`, `OAI.NumberTheory.Beal.Jets.Fontaine.R`, `OAI.NumberTheory.Beal.Jets.Fontaine.arithBasis`, `OAI.NumberTheory.Beal.Jets.Fontaine.atShift`, `OAI.NumberTheory.Beal.Jets.Fontaine.basis`, `OAI.NumberTheory.Beal.Jets.Fontaine.br`, `OAI.NumberTheory.Beal.Jets.Fontaine.const`, `OAI.NumberTheory.Beal.Jets.Fontaine.dual`, `OAI.NumberTheory.Beal.Jets.Fontaine.ev`, `OAI.NumberTheory.Beal.Jets.Fontaine.incl`, `OAI.NumberTheory.Beal.Jets.Fontaine.jet`, `OAI.NumberTheory.Beal.Jets.Fontaine.pair` and 635 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory, in whole or in part: `Beal_Bose_Regular`, `Beal_Bose_ResidueLabels`, `Beal_Edwards_Search`, `Beal_Eisenstein_Basic`, `Beal_Eisenstein_TwoCube`, `Beal_Gauss_Arch`, `Beal_Gauss_BatchArch`, `Beal_Gauss_Core`, `Beal_Gauss_Generic`, `Beal_Gauss_Integral`, `Beal_Gauss_Lift`, `Beal_Gauss_LocalModel`, `Beal_Gauss_Monomial`, `Beal_Gauss_Sign`, `Beal_Gauss_System`, `Beal_JetBounds_BoundedProbes`, `Beal_JetBounds_Folding`, `Beal_JetBounds_Frame`, `Beal_JetBounds_FullRank`, `Beal_JetBounds_Strip`, `Beal_JetBounds_Taper`, `Beal_Jets_FontaineBase`, `Beal_Jets_FontaineDual`, `Beal_Jets_FontaineWitt`, `Beal_Jets_Over`, `Beal_Jets_Prism`, `Beal_Jets_PrismLift`, `Beal_Jets_PrismSeparation`, `Beal_Jets_PrismTensor`, `Beal_Jets_Tap`, `Beal_Jets_WittGerm`, `Beal_Klein_Certificate`, `Beal_Klein_Definitions`, `Beal_Klein_Frame`, `Beal_Klein_GeometryChart`, `Beal_Klein_GeometryFibre`, `Beal_Klein_GeometryVal`, `Beal_Klein_HeightExclusion`, `Beal_Klein_InitialGlobal`, `Beal_Klein_InitialLocal`, `Beal_Klein_InitialRun`, `Beal_Klein_InitialScan`, `Beal_Klein_LatticeConditions`, `Beal_Klein_Linear`, `Beal_Klein_Map`, `Beal_Klein_Params`, `Beal_Klein_PhysicalBounds`, `Beal_Klein_PhysicalPackPositive`, `Beal_Klein_PhysicalPackSurd`, `Beal_Klein_PhysicalPackTactic`, `Beal_Klein_SieveBoxes`, `Beal_Klein_SieveCommon`, `Beal_Klein_SieveSyzygy`, `Beal_Klein_Theory`, `Beal_LocalModel_Construction`, `Beal_Mean_Basic`, `Beal_Mean_Refine`, `Beal_Mean_Regular`, `Beal_Mean_Solve`, `Beal_Mordell_Bounds`, `Beal_Mordell_Checker`, `Beal_Mordell_Congruence`, `Beal_Mordell_Cubic`, `Beal_Mordell_Equations`, `Beal_Mordell_Fast`, `Beal_Mordell_Key`, `Beal_Mordell_Tape`, `Beal_NeutralSubstitution_Balance`, `Beal_NeutralSubstitution_Denominators`, `Beal_NeutralSubstitution_Minkowski`, `Beal_NeutralSubstitution_Star`, `Beal_NeutralSubstitution_Tile`, `Beal_Numerics_Exp`, `Beal_Numerics_Interval`, `Beal_Numerics_Raw`, `Beal_Pair_FifthBase`, `Beal_Pair_Ranges`, `Beal_Pair_Rectangles`, `Beal_Pair_Sieve`, `Beal_Pair_SieveProof`, `Beal_Pair_Wheel`, `Beal_PowerPrice_Penalty`, `Beal_PowerPrice_Torus`, `Beal_PowerPrice_Trial`, `Beal_PowerPrice_Zoom`, `Beal_PrimeEstimate_Inversion`, `Beal_PrimeEstimate_Laplace`, `Beal_PrimeEstimate_Main`, `Beal_PrimeEstimate_Right`, `Beal_PrimeEstimate_Strip`, `Beal_Profile_LogHaar`, `Beal_Profile_ProductFrobenius`, `Beal_Profile_ProductLocalize`, `Beal_Profile_ProductTransfer`, `Beal_Profile_ProductUnary`, `Beal_Profile_RasterBasic`, `Beal_Profile_RasterExpression`, `Beal_Profile_Saturation`, `Beal_Rate_Pair`, `Beal_Rate_Upper`, `Beal_Residue_Norm`, `Beal_ScaledModel_Construction`, `Beal_ScaledModel_Padic`, `Beal_SectorTap_SweepDefinitions`, `Beal_SectorTap_SweepRecover`, `Beal_Sensor_Multiplexing`, `Beal_WindowPrice_Test`, `ExtendedRiemannHypothesis_Price_Defs`, `Transcendence_AffineSol`, `Transcendence_Arith_Gauge_Defs`, `Transcendence_Arith_Local_Adic`, `Transcendence_Arith_Local_Basic`, `Transcendence_Arith_Place_Infinity`, `Transcendence_Curves_Cover_BaseChange`, `Transcendence_Curves_Cover_Defs`, `Transcendence_Curves_Cover_IsChange`, `Transcendence_Curves_Cover_Splitting`, `Transcendence_Shared_Smooth`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ852BL005`, `OAIQ852BL006`, `OAIQ852BL007`, `OAIQ852BL008` and `OAIQ852BL009`; the statements `OAI.NumberTheory.Beal.Klein.Initial.candidateGoal_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.M_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.adj_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.cross_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.g3_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.h_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.mat_dot_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.mulVec_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.partials_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.q_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.vec_add_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.vec_scale_q852`, `OAI.NumberTheory.Beal.Klein.Mat.adj_mul_q852`, `OAI.NumberTheory.Beal.Klein.Mat.adj_mul_self_q852`, `OAI.NumberTheory.Beal.Klein.Mat.adj_scale_q852`, `OAI.NumberTheory.Beal.Klein.Mat.adj_transpose_q852`, `OAI.NumberTheory.Beal.Klein.Mat.det_mul_q852`, `OAI.NumberTheory.Beal.Klein.Mat.det_of_vol_q852`, `OAI.NumberTheory.Beal.Klein.Mat.det_scale_q852`, `OAI.NumberTheory.Beal.Klein.Mat.dot_mulVec_q852`, `OAI.NumberTheory.Beal.Klein.Mat.map_transpose_q852`, `OAI.NumberTheory.Beal.Klein.Mat.mulVec_cross_q852`, `OAI.NumberTheory.Beal.Klein.Mat.mul_adj_self_q852`, `OAI.NumberTheory.Beal.Klein.Mat.mul_scale_q852`, `OAI.NumberTheory.Beal.Klein.Mat.scale_mulVec_q852`, `OAI.NumberTheory.Beal.Klein.Mat.scale_mul_q852`, `OAI.NumberTheory.Beal.Klein.Mat.scale_scale_q852`, `OAI.NumberTheory.Beal.Klein.Mat.transpose_scale_q852`, `OAI.NumberTheory.Beal.Klein.Pack.E.equal_q852`, `OAI.NumberTheory.Beal.Klein.Phys.changeModel_q852`, `OAI.NumberTheory.Beal.Klein.Phys.eval_model_q852`, `OAI.NumberTheory.Beal.Klein.Phys.frameQ_q852`, `OAI.NumberTheory.Beal.Klein.Phys.hom_q852`, `OAI.NumberTheory.Beal.Klein.Phys.mainModel_q852`, `OAI.NumberTheory.Beal.Klein.Phys.mainVol_q852`, `OAI.NumberTheory.Beal.Klein.Phys.sideModel_q852`, `OAI.NumberTheory.Beal.Klein.Sieve.boxGoal_q852`, `OAI.NumberTheory.Beal.Klein.Sieve.siftGoal_q852`, `OAI.NumberTheory.Beal.Klein.Vec.cross_scale_q852`, `OAI.NumberTheory.Beal.Klein.Vec.dot_scale_q852`, `OAI.NumberTheory.Beal.Klein.Vec.scale_cross_q852`, `OAI.NumberTheory.Beal.Klein.Vec.scale_dot_q852`, `OAI.NumberTheory.Beal.Klein.Vec.scale_scale_q852`, `OAI_NumberTheory_Beal_Klein_finite347_q852`, `OAI.NumberTheory.Beal.Klein.physicalTheory_q852`, `OAI_NumberTheory_Beal_Mordell_Check_fast_eq`, `OAI_NumberTheory_Beal_Mordell_Check_sound`, `OAI.NumberTheory.Beal.Mordell.Check.sound_q852`, `OAI_NumberTheory_Beal_Mordell_Chunk_all`, `OAI.NumberTheory.Beal.Mordell.Chunk.all_q852`, `OAI_NumberTheory_Beal_Mordell_Chunk_join`, `OAI.NumberTheory.Beal.Mordell.Chunk.join_q852`, `OAI_NumberTheory_Beal_Mordell_exclusion`, `OAI.NumberTheory.Beal.Mordell.exclusion_q852`, `OAI_NumberTheory_Beal_Mordell_piece10`, `OAI_NumberTheory_Beal_Mordell_piece100`, `OAI.NumberTheory.Beal.Mordell.piece100_q852`, `OAI_NumberTheory_Beal_Mordell_piece101`, `OAI.NumberTheory.Beal.Mordell.piece101_q852`, `OAI_NumberTheory_Beal_Mordell_piece102`, `OAI.NumberTheory.Beal.Mordell.piece102_q852`, `OAI_NumberTheory_Beal_Mordell_piece103`, `OAI.NumberTheory.Beal.Mordell.piece103_q852`, `OAI_NumberTheory_Beal_Mordell_piece104`, `OAI.NumberTheory.Beal.Mordell.piece104_q852`, `OAI_NumberTheory_Beal_Mordell_piece105`, `OAI.NumberTheory.Beal.Mordell.piece105_q852`, `OAI_NumberTheory_Beal_Mordell_piece106`, `OAI.NumberTheory.Beal.Mordell.piece106_q852`, `OAI_NumberTheory_Beal_Mordell_piece107`, `OAI.NumberTheory.Beal.Mordell.piece107_q852`, `OAI_NumberTheory_Beal_Mordell_piece108`, `OAI.NumberTheory.Beal.Mordell.piece108_q852`, `OAI_NumberTheory_Beal_Mordell_piece109`, `OAI.NumberTheory.Beal.Mordell.piece109_q852`, `OAI.NumberTheory.Beal.Mordell.piece10_q852`, `OAI_NumberTheory_Beal_Mordell_piece11`, `OAI_NumberTheory_Beal_Mordell_piece110`, `OAI.NumberTheory.Beal.Mordell.piece110_q852`, `OAI_NumberTheory_Beal_Mordell_piece111`, `OAI.NumberTheory.Beal.Mordell.piece111_q852`, `OAI_NumberTheory_Beal_Mordell_piece112`, `OAI.NumberTheory.Beal.Mordell.piece112_q852`, `OAI_NumberTheory_Beal_Mordell_piece113`, `OAI.NumberTheory.Beal.Mordell.piece113_q852`, `OAI_NumberTheory_Beal_Mordell_piece114`, `OAI.NumberTheory.Beal.Mordell.piece114_q852`, `OAI_NumberTheory_Beal_Mordell_piece115`, `OAI.NumberTheory.Beal.Mordell.piece115_q852`, `OAI_NumberTheory_Beal_Mordell_piece116`, `OAI.NumberTheory.Beal.Mordell.piece116_q852`, `OAI_NumberTheory_Beal_Mordell_piece117`, `OAI.NumberTheory.Beal.Mordell.piece117_q852`, `OAI_NumberTheory_Beal_Mordell_piece118`, `OAI.NumberTheory.Beal.Mordell.piece118_q852`, `OAI_NumberTheory_Beal_Mordell_piece119`, `OAI.NumberTheory.Beal.Mordell.piece119_q852`, `OAI.NumberTheory.Beal.Mordell.piece11_q852`, `OAI_NumberTheory_Beal_Mordell_piece12`, `OAI_NumberTheory_Beal_Mordell_piece120`, `OAI.NumberTheory.Beal.Mordell.piece120_q852`, `OAI_NumberTheory_Beal_Mordell_piece121`, `OAI.NumberTheory.Beal.Mordell.piece121_q852`, `OAI_NumberTheory_Beal_Mordell_piece122`, `OAI.NumberTheory.Beal.Mordell.piece122_q852`, `OAI_NumberTheory_Beal_Mordell_piece123`, `OAI.NumberTheory.Beal.Mordell.piece123_q852`, `OAI_NumberTheory_Beal_Mordell_piece124`, `OAI.NumberTheory.Beal.Mordell.piece124_q852`, `OAI_NumberTheory_Beal_Mordell_piece125`, `OAI.NumberTheory.Beal.Mordell.piece125_q852`, `OAI_NumberTheory_Beal_Mordell_piece126`, `OAI.NumberTheory.Beal.Mordell.piece126_q852`, `OAI_NumberTheory_Beal_Mordell_piece127`, `OAI.NumberTheory.Beal.Mordell.piece127_q852`, `OAI_NumberTheory_Beal_Mordell_piece128`, `OAI.NumberTheory.Beal.Mordell.piece128_q852`, `OAI_NumberTheory_Beal_Mordell_piece129`, `OAI.NumberTheory.Beal.Mordell.piece129_q852`, `OAI.NumberTheory.Beal.Mordell.piece12_q852`, `OAI_NumberTheory_Beal_Mordell_piece13`, `OAI_NumberTheory_Beal_Mordell_piece130`, `OAI.NumberTheory.Beal.Mordell.piece130_q852`, `OAI_NumberTheory_Beal_Mordell_piece131`, `OAI.NumberTheory.Beal.Mordell.piece131_q852`, `OAI_NumberTheory_Beal_Mordell_piece132`, `OAI.NumberTheory.Beal.Mordell.piece132_q852`, `OAI_NumberTheory_Beal_Mordell_piece133`, `OAI.NumberTheory.Beal.Mordell.piece133_q852`, `OAI_NumberTheory_Beal_Mordell_piece134`, `OAI.NumberTheory.Beal.Mordell.piece134_q852`, `OAI_NumberTheory_Beal_Mordell_piece135`, `OAI.NumberTheory.Beal.Mordell.piece135_q852`, `OAI_NumberTheory_Beal_Mordell_piece136`, `OAI.NumberTheory.Beal.Mordell.piece136_q852`, `OAI_NumberTheory_Beal_Mordell_piece137`, `OAI.NumberTheory.Beal.Mordell.piece137_q852`, `OAI_NumberTheory_Beal_Mordell_piece138`, `OAI.NumberTheory.Beal.Mordell.piece138_q852`, `OAI_NumberTheory_Beal_Mordell_piece139`, `OAI.NumberTheory.Beal.Mordell.piece139_q852`, `OAI.NumberTheory.Beal.Mordell.piece13_q852`, `OAI_NumberTheory_Beal_Mordell_piece14`, `OAI_NumberTheory_Beal_Mordell_piece140`, `OAI.NumberTheory.Beal.Mordell.piece140_q852`, `OAI_NumberTheory_Beal_Mordell_piece141`, `OAI.NumberTheory.Beal.Mordell.piece141_q852`, `OAI_NumberTheory_Beal_Mordell_piece142`, `OAI.NumberTheory.Beal.Mordell.piece142_q852`, `OAI_NumberTheory_Beal_Mordell_piece143`, `OAI.NumberTheory.Beal.Mordell.piece143_q852`, `OAI_NumberTheory_Beal_Mordell_piece144`, `OAI.NumberTheory.Beal.Mordell.piece144_q852`, `OAI_NumberTheory_Beal_Mordell_piece145`, `OAI.NumberTheory.Beal.Mordell.piece145_q852`, `OAI_NumberTheory_Beal_Mordell_piece146`, `OAI.NumberTheory.Beal.Mordell.piece146_q852`, `OAI_NumberTheory_Beal_Mordell_piece147`, `OAI.NumberTheory.Beal.Mordell.piece147_q852`, `OAI_NumberTheory_Beal_Mordell_piece148`, `OAI.NumberTheory.Beal.Mordell.piece148_q852`, `OAI_NumberTheory_Beal_Mordell_piece149`, `OAI.NumberTheory.Beal.Mordell.piece149_q852`, `OAI.NumberTheory.Beal.Mordell.piece14_q852`, `OAI_NumberTheory_Beal_Mordell_piece15`, `OAI_NumberTheory_Beal_Mordell_piece150`, `OAI.NumberTheory.Beal.Mordell.piece150_q852`, `OAI_NumberTheory_Beal_Mordell_piece151`, `OAI.NumberTheory.Beal.Mordell.piece151_q852`, `OAI_NumberTheory_Beal_Mordell_piece152`, `OAI.NumberTheory.Beal.Mordell.piece152_q852`, `OAI_NumberTheory_Beal_Mordell_piece153`, `OAI.NumberTheory.Beal.Mordell.piece153_q852`, `OAI_NumberTheory_Beal_Mordell_piece154`, `OAI.NumberTheory.Beal.Mordell.piece154_q852`, `OAI_NumberTheory_Beal_Mordell_piece155`, `OAI.NumberTheory.Beal.Mordell.piece155_q852`, `OAI_NumberTheory_Beal_Mordell_piece156`, `OAI.NumberTheory.Beal.Mordell.piece156_q852`, `OAI_NumberTheory_Beal_Mordell_piece157`, `OAI.NumberTheory.Beal.Mordell.piece157_q852`, `OAI_NumberTheory_Beal_Mordell_piece158`, `OAI.NumberTheory.Beal.Mordell.piece158_q852`, `OAI_NumberTheory_Beal_Mordell_piece159`, `OAI.NumberTheory.Beal.Mordell.piece159_q852`, `OAI.NumberTheory.Beal.Mordell.piece15_q852`, `OAI_NumberTheory_Beal_Mordell_piece160`, `OAI.NumberTheory.Beal.Mordell.piece160_q852`, `OAI_NumberTheory_Beal_Mordell_piece161`, `OAI.NumberTheory.Beal.Mordell.piece161_q852`, `OAI_NumberTheory_Beal_Mordell_piece162`, `OAI.NumberTheory.Beal.Mordell.piece162_q852`, `OAI_NumberTheory_Beal_Mordell_piece163`, `OAI.NumberTheory.Beal.Mordell.piece163_q852`, `OAI_NumberTheory_Beal_Mordell_piece164`, `OAI.NumberTheory.Beal.Mordell.piece164_q852`, `OAI_NumberTheory_Beal_Mordell_piece165`, `OAI.NumberTheory.Beal.Mordell.piece165_q852`, `OAI_NumberTheory_Beal_Mordell_piece167`, `OAI.NumberTheory.Beal.Mordell.piece167_q852`, `OAI_NumberTheory_Beal_Mordell_piece168`, `OAI.NumberTheory.Beal.Mordell.piece168_q852`, `OAI_NumberTheory_Beal_Mordell_piece169`, `OAI.NumberTheory.Beal.Mordell.piece169_q852`, `OAI.NumberTheory.Beal.Mordell.piece16_q852`, `OAI_NumberTheory_Beal_Mordell_piece17`, `OAI_NumberTheory_Beal_Mordell_piece170`, `OAI.NumberTheory.Beal.Mordell.piece170_q852`, `OAI_NumberTheory_Beal_Mordell_piece171`, `OAI.NumberTheory.Beal.Mordell.piece171_q852`, `OAI_NumberTheory_Beal_Mordell_piece172`, `OAI.NumberTheory.Beal.Mordell.piece172_q852`, `OAI_NumberTheory_Beal_Mordell_piece173`, `OAI.NumberTheory.Beal.Mordell.piece173_q852`, `OAI_NumberTheory_Beal_Mordell_piece174`, `OAI.NumberTheory.Beal.Mordell.piece174_q852`, `OAI_NumberTheory_Beal_Mordell_piece175`, `OAI.NumberTheory.Beal.Mordell.piece175_q852`, `OAI_NumberTheory_Beal_Mordell_piece176`, `OAI.NumberTheory.Beal.Mordell.piece176_q852`, `OAI_NumberTheory_Beal_Mordell_piece177`, `OAI.NumberTheory.Beal.Mordell.piece177_q852`, `OAI_NumberTheory_Beal_Mordell_piece178`, `OAI.NumberTheory.Beal.Mordell.piece178_q852`, `OAI_NumberTheory_Beal_Mordell_piece179`, `OAI.NumberTheory.Beal.Mordell.piece179_q852`, `OAI.NumberTheory.Beal.Mordell.piece17_q852`, `OAI_NumberTheory_Beal_Mordell_piece180`, `OAI.NumberTheory.Beal.Mordell.piece180_q852`, `OAI_NumberTheory_Beal_Mordell_piece181`, `OAI.NumberTheory.Beal.Mordell.piece181_q852`, `OAI_NumberTheory_Beal_Mordell_piece182`, `OAI.NumberTheory.Beal.Mordell.piece182_q852`, `OAI_NumberTheory_Beal_Mordell_piece183`, `OAI.NumberTheory.Beal.Mordell.piece183_q852`, `OAI_NumberTheory_Beal_Mordell_piece184`, `OAI.NumberTheory.Beal.Mordell.piece184_q852`, `OAI_NumberTheory_Beal_Mordell_piece185`, `OAI.NumberTheory.Beal.Mordell.piece185_q852`, `OAI_NumberTheory_Beal_Mordell_piece186`, `OAI.NumberTheory.Beal.Mordell.piece186_q852`, `OAI_NumberTheory_Beal_Mordell_piece187`, `OAI.NumberTheory.Beal.Mordell.piece187_q852`, `OAI_NumberTheory_Beal_Mordell_piece188`, `OAI.NumberTheory.Beal.Mordell.piece188_q852`, `OAI_NumberTheory_Beal_Mordell_piece189`, `OAI.NumberTheory.Beal.Mordell.piece189_q852`, `OAI_NumberTheory_Beal_Mordell_piece19`, `OAI_NumberTheory_Beal_Mordell_piece190`, `OAI.NumberTheory.Beal.Mordell.piece190_q852`, `OAI_NumberTheory_Beal_Mordell_piece191`, `OAI.NumberTheory.Beal.Mordell.piece191_q852`, `OAI_NumberTheory_Beal_Mordell_piece192`, `OAI.NumberTheory.Beal.Mordell.piece192_q852`, `OAI_NumberTheory_Beal_Mordell_piece193`, `OAI.NumberTheory.Beal.Mordell.piece193_q852`, `OAI_NumberTheory_Beal_Mordell_piece194`, `OAI.NumberTheory.Beal.Mordell.piece194_q852`, `OAI_NumberTheory_Beal_Mordell_piece195`, `OAI.NumberTheory.Beal.Mordell.piece195_q852`, `OAI_NumberTheory_Beal_Mordell_piece196`, `OAI.NumberTheory.Beal.Mordell.piece196_q852`, `OAI_NumberTheory_Beal_Mordell_piece197`, `OAI.NumberTheory.Beal.Mordell.piece197_q852`, `OAI_NumberTheory_Beal_Mordell_piece198`, `OAI.NumberTheory.Beal.Mordell.piece198_q852`, `OAI_NumberTheory_Beal_Mordell_piece199`, `OAI.NumberTheory.Beal.Mordell.piece199_q852`, `OAI.NumberTheory.Beal.Mordell.piece19_q852`, `OAI_NumberTheory_Beal_Mordell_piece200`, `OAI.NumberTheory.Beal.Mordell.piece200_q852`, `OAI_NumberTheory_Beal_Mordell_piece201`, `OAI.NumberTheory.Beal.Mordell.piece201_q852`, `OAI_NumberTheory_Beal_Mordell_piece202`, `OAI.NumberTheory.Beal.Mordell.piece202_q852`, `OAI_NumberTheory_Beal_Mordell_piece203`, `OAI.NumberTheory.Beal.Mordell.piece203_q852`, `OAI_NumberTheory_Beal_Mordell_piece204`, `OAI.NumberTheory.Beal.Mordell.piece204_q852`, `OAI_NumberTheory_Beal_Mordell_piece205`, `OAI.NumberTheory.Beal.Mordell.piece205_q852`, `OAI_NumberTheory_Beal_Mordell_piece206`, `OAI.NumberTheory.Beal.Mordell.piece206_q852`, `OAI_NumberTheory_Beal_Mordell_piece207`, `OAI.NumberTheory.Beal.Mordell.piece207_q852`, `OAI_NumberTheory_Beal_Mordell_piece208`, `OAI.NumberTheory.Beal.Mordell.piece208_q852`, `OAI_NumberTheory_Beal_Mordell_piece209`, `OAI.NumberTheory.Beal.Mordell.piece209_q852`, `OAI_NumberTheory_Beal_Mordell_piece210`, `OAI.NumberTheory.Beal.Mordell.piece210_q852`, `OAI_NumberTheory_Beal_Mordell_piece211`, `OAI.NumberTheory.Beal.Mordell.piece211_q852`, `OAI_NumberTheory_Beal_Mordell_piece212`, `OAI.NumberTheory.Beal.Mordell.piece212_q852`, `OAI_NumberTheory_Beal_Mordell_piece213`, `OAI.NumberTheory.Beal.Mordell.piece213_q852`, `OAI_NumberTheory_Beal_Mordell_piece214`, `OAI.NumberTheory.Beal.Mordell.piece214_q852`, `OAI_NumberTheory_Beal_Mordell_piece215`, `OAI.NumberTheory.Beal.Mordell.piece215_q852`, `OAI_NumberTheory_Beal_Mordell_piece216`, `OAI.NumberTheory.Beal.Mordell.piece216_q852`, `OAI_NumberTheory_Beal_Mordell_piece217`, `OAI.NumberTheory.Beal.Mordell.piece217_q852`, `OAI_NumberTheory_Beal_Mordell_piece218`, `OAI.NumberTheory.Beal.Mordell.piece218_q852`, `OAI_NumberTheory_Beal_Mordell_piece219`, `OAI.NumberTheory.Beal.Mordell.piece219_q852`, `OAI_NumberTheory_Beal_Mordell_piece220`, `OAI.NumberTheory.Beal.Mordell.piece220_q852`, `OAI_NumberTheory_Beal_Mordell_piece221`, `OAI.NumberTheory.Beal.Mordell.piece221_q852`, `OAI_NumberTheory_Beal_Mordell_piece222`, `OAI.NumberTheory.Beal.Mordell.piece222_q852`, `OAI_NumberTheory_Beal_Mordell_piece223`, `OAI.NumberTheory.Beal.Mordell.piece223_q852`, `OAI_NumberTheory_Beal_Mordell_piece224`, `OAI.NumberTheory.Beal.Mordell.piece224_q852`, `OAI_NumberTheory_Beal_Mordell_piece225`, `OAI.NumberTheory.Beal.Mordell.piece225_q852`, `OAI_NumberTheory_Beal_Mordell_piece226`, `OAI.NumberTheory.Beal.Mordell.piece226_q852`, `OAI_NumberTheory_Beal_Mordell_piece227`, `OAI.NumberTheory.Beal.Mordell.piece227_q852`, `OAI_NumberTheory_Beal_Mordell_piece228`, `OAI.NumberTheory.Beal.Mordell.piece228_q852`, `OAI_NumberTheory_Beal_Mordell_piece229`, `OAI.NumberTheory.Beal.Mordell.piece229_q852`, `OAI_NumberTheory_Beal_Mordell_piece230`, `OAI.NumberTheory.Beal.Mordell.piece230_q852`, `OAI_NumberTheory_Beal_Mordell_piece231`, `OAI.NumberTheory.Beal.Mordell.piece231_q852`, `OAI_NumberTheory_Beal_Mordell_piece232`, `OAI.NumberTheory.Beal.Mordell.piece232_q852`, `OAI_NumberTheory_Beal_Mordell_piece233`, `OAI.NumberTheory.Beal.Mordell.piece233_q852`, `OAI_NumberTheory_Beal_Mordell_piece234`, `OAI.NumberTheory.Beal.Mordell.piece234_q852`, `OAI_NumberTheory_Beal_Mordell_piece235`, `OAI.NumberTheory.Beal.Mordell.piece235_q852`, `OAI_NumberTheory_Beal_Mordell_piece236`, `OAI.NumberTheory.Beal.Mordell.piece236_q852`, `OAI_NumberTheory_Beal_Mordell_piece237`, `OAI.NumberTheory.Beal.Mordell.piece237_q852`, `OAI_NumberTheory_Beal_Mordell_piece238`, `OAI.NumberTheory.Beal.Mordell.piece238_q852`, `OAI_NumberTheory_Beal_Mordell_piece239`, `OAI.NumberTheory.Beal.Mordell.piece239_q852`, `OAI_NumberTheory_Beal_Mordell_piece240`, `OAI.NumberTheory.Beal.Mordell.piece240_q852`, `OAI_NumberTheory_Beal_Mordell_piece241`, `OAI.NumberTheory.Beal.Mordell.piece241_q852`, `OAI_NumberTheory_Beal_Mordell_piece242`, `OAI.NumberTheory.Beal.Mordell.piece242_q852`, `OAI_NumberTheory_Beal_Mordell_piece243`, `OAI.NumberTheory.Beal.Mordell.piece243_q852`, `OAI_NumberTheory_Beal_Mordell_piece244`, `OAI.NumberTheory.Beal.Mordell.piece244_q852`, `OAI_NumberTheory_Beal_Mordell_piece245`, `OAI.NumberTheory.Beal.Mordell.piece245_q852`, `OAI_NumberTheory_Beal_Mordell_piece246`, `OAI.NumberTheory.Beal.Mordell.piece246_q852`, `OAI_NumberTheory_Beal_Mordell_piece247`, `OAI.NumberTheory.Beal.Mordell.piece247_q852`, `OAI_NumberTheory_Beal_Mordell_piece248`, `OAI.NumberTheory.Beal.Mordell.piece248_q852`, `OAI_NumberTheory_Beal_Mordell_piece249`, `OAI.NumberTheory.Beal.Mordell.piece249_q852`, `OAI_NumberTheory_Beal_Mordell_piece250`, `OAI.NumberTheory.Beal.Mordell.piece250_q852`, `OAI_NumberTheory_Beal_Mordell_piece251`, `OAI.NumberTheory.Beal.Mordell.piece251_q852`, `OAI_NumberTheory_Beal_Mordell_piece252`, `OAI.NumberTheory.Beal.Mordell.piece252_q852`, `OAI_NumberTheory_Beal_Mordell_piece253`, `OAI.NumberTheory.Beal.Mordell.piece253_q852`, `OAI_NumberTheory_Beal_Mordell_piece254`, `OAI.NumberTheory.Beal.Mordell.piece254_q852`, `OAI_NumberTheory_Beal_Mordell_piece255`, `OAI.NumberTheory.Beal.Mordell.piece255_q852`, `OAI_NumberTheory_Beal_Mordell_piece256`, `OAI.NumberTheory.Beal.Mordell.piece256_q852`, `OAI_NumberTheory_Beal_Mordell_piece257`, `OAI.NumberTheory.Beal.Mordell.piece257_q852`, `OAI_NumberTheory_Beal_Mordell_piece258`, `OAI.NumberTheory.Beal.Mordell.piece258_q852`, `OAI_NumberTheory_Beal_Mordell_piece259`, `OAI.NumberTheory.Beal.Mordell.piece259_q852`, `OAI_NumberTheory_Beal_Mordell_piece260`, `OAI.NumberTheory.Beal.Mordell.piece260_q852`, `OAI_NumberTheory_Beal_Mordell_piece261`, `OAI.NumberTheory.Beal.Mordell.piece261_q852`, `OAI_NumberTheory_Beal_Mordell_piece262`, `OAI.NumberTheory.Beal.Mordell.piece262_q852`, `OAI_NumberTheory_Beal_Mordell_piece263`, `OAI.NumberTheory.Beal.Mordell.piece263_q852`, `OAI_NumberTheory_Beal_Mordell_piece264`, `OAI.NumberTheory.Beal.Mordell.piece264_q852`, `OAI_NumberTheory_Beal_Mordell_piece265`, `OAI.NumberTheory.Beal.Mordell.piece265_q852`, `OAI_NumberTheory_Beal_Mordell_piece266`, `OAI.NumberTheory.Beal.Mordell.piece266_q852`, `OAI_NumberTheory_Beal_Mordell_piece267`, `OAI.NumberTheory.Beal.Mordell.piece267_q852`, `OAI_NumberTheory_Beal_Mordell_piece268`, `OAI.NumberTheory.Beal.Mordell.piece268_q852`, `OAI_NumberTheory_Beal_Mordell_piece269`, `OAI.NumberTheory.Beal.Mordell.piece269_q852`, `OAI_NumberTheory_Beal_Mordell_piece270`, `OAI.NumberTheory.Beal.Mordell.piece270_q852`, `OAI_NumberTheory_Beal_Mordell_piece271`, `OAI.NumberTheory.Beal.Mordell.piece271_q852`, `OAI_NumberTheory_Beal_Mordell_piece272`, `OAI.NumberTheory.Beal.Mordell.piece272_q852`, `OAI_NumberTheory_Beal_Mordell_piece273`, `OAI.NumberTheory.Beal.Mordell.piece273_q852`, `OAI_NumberTheory_Beal_Mordell_piece275`, `OAI.NumberTheory.Beal.Mordell.piece275_q852`, `OAI_NumberTheory_Beal_Mordell_piece276`, `OAI.NumberTheory.Beal.Mordell.piece276_q852`, `OAI_NumberTheory_Beal_Mordell_piece277`, `OAI.NumberTheory.Beal.Mordell.piece277_q852`, `OAI_NumberTheory_Beal_Mordell_piece279`, `OAI.NumberTheory.Beal.Mordell.piece279_q852`, `OAI_NumberTheory_Beal_Mordell_piece280`, `OAI.NumberTheory.Beal.Mordell.piece280_q852`, `OAI_NumberTheory_Beal_Mordell_piece281`, `OAI.NumberTheory.Beal.Mordell.piece281_q852`, `OAI_NumberTheory_Beal_Mordell_piece283`, `OAI.NumberTheory.Beal.Mordell.piece283_q852`, `OAI_NumberTheory_Beal_Mordell_piece284`, `OAI.NumberTheory.Beal.Mordell.piece284_q852`, `OAI_NumberTheory_Beal_Mordell_piece285`, `OAI.NumberTheory.Beal.Mordell.piece285_q852`, `OAI_NumberTheory_Beal_Mordell_piece286`, `OAI.NumberTheory.Beal.Mordell.piece286_q852`, `OAI_NumberTheory_Beal_Mordell_piece287`, `OAI.NumberTheory.Beal.Mordell.piece287_q852`, `OAI_NumberTheory_Beal_Mordell_piece288`, `OAI.NumberTheory.Beal.Mordell.piece288_q852`, `OAI_NumberTheory_Beal_Mordell_piece289`, `OAI.NumberTheory.Beal.Mordell.piece289_q852`, `OAI_NumberTheory_Beal_Mordell_piece290`, `OAI.NumberTheory.Beal.Mordell.piece290_q852`, `OAI_NumberTheory_Beal_Mordell_piece291`, `OAI.NumberTheory.Beal.Mordell.piece291_q852`, `OAI_NumberTheory_Beal_Mordell_piece292`, `OAI.NumberTheory.Beal.Mordell.piece292_q852`, `OAI.NumberTheory.Beal.Mordell.piece293_q852`, `OAI_NumberTheory_Beal_Mordell_piece294`, `OAI.NumberTheory.Beal.Mordell.piece294_q852`, `OAI_NumberTheory_Beal_Mordell_piece295`, `OAI.NumberTheory.Beal.Mordell.piece295_q852`, `OAI_NumberTheory_Beal_Mordell_piece296`, `OAI.NumberTheory.Beal.Mordell.piece296_q852`, `OAI_NumberTheory_Beal_Mordell_piece297`, `OAI.NumberTheory.Beal.Mordell.piece297_q852`, `OAI_NumberTheory_Beal_Mordell_piece298`, `OAI.NumberTheory.Beal.Mordell.piece298_q852`, `OAI_NumberTheory_Beal_Mordell_piece299`, `OAI.NumberTheory.Beal.Mordell.piece299_q852`, `OAI_NumberTheory_Beal_Mordell_piece300`, `OAI.NumberTheory.Beal.Mordell.piece300_q852`, `OAI_NumberTheory_Beal_Mordell_piece301`, `OAI.NumberTheory.Beal.Mordell.piece301_q852`, `OAI.NumberTheory.Beal.Mordell.piece302_q852`, `OAI_NumberTheory_Beal_Mordell_piece303`, `OAI.NumberTheory.Beal.Mordell.piece303_q852`, `OAI_NumberTheory_Beal_Mordell_piece304`, `OAI.NumberTheory.Beal.Mordell.piece304_q852`, `OAI_NumberTheory_Beal_Mordell_piece305`, `OAI.NumberTheory.Beal.Mordell.piece305_q852`, `OAI_NumberTheory_Beal_Mordell_piece306`, `OAI.NumberTheory.Beal.Mordell.piece306_q852`, `OAI_NumberTheory_Beal_Mordell_piece307`, `OAI.NumberTheory.Beal.Mordell.piece307_q852`, `OAI.NumberTheory.Beal.Mordell.piece312_q852`, `OAI_NumberTheory_Beal_Mordell_piece313`, `OAI.NumberTheory.Beal.Mordell.piece313_q852`, `OAI_NumberTheory_Beal_Mordell_piece314`, `OAI.NumberTheory.Beal.Mordell.piece314_q852`, `OAI_NumberTheory_Beal_Mordell_piece315`, `OAI.NumberTheory.Beal.Mordell.piece315_q852`, `OAI_NumberTheory_Beal_Mordell_piece316`, `OAI.NumberTheory.Beal.Mordell.piece316_q852`, `OAI_NumberTheory_Beal_Mordell_piece317`, `OAI.NumberTheory.Beal.Mordell.piece317_q852`, `OAI_NumberTheory_Beal_Mordell_piece318`, `OAI.NumberTheory.Beal.Mordell.piece318_q852`, `OAI_NumberTheory_Beal_Mordell_piece319`, `OAI.NumberTheory.Beal.Mordell.piece319_q852`, `OAI_NumberTheory_Beal_Mordell_piece320`, `OAI.NumberTheory.Beal.Mordell.piece320_q852`, `OAI_NumberTheory_Beal_Mordell_piece321`, `OAI.NumberTheory.Beal.Mordell.piece321_q852`, `OAI.NumberTheory.Beal.Mordell.piece322_q852`, `OAI_NumberTheory_Beal_Mordell_piece323`, `OAI.NumberTheory.Beal.Mordell.piece323_q852`, `OAI_NumberTheory_Beal_Mordell_piece324`, `OAI.NumberTheory.Beal.Mordell.piece324_q852`, `OAI_NumberTheory_Beal_Mordell_piece325`, `OAI.NumberTheory.Beal.Mordell.piece325_q852`, `OAI_NumberTheory_Beal_Mordell_piece326`, `OAI.NumberTheory.Beal.Mordell.piece326_q852`, `OAI_NumberTheory_Beal_Mordell_piece327`, `OAI.NumberTheory.Beal.Mordell.piece327_q852`, `OAI_NumberTheory_Beal_Mordell_piece328`, `OAI.NumberTheory.Beal.Mordell.piece328_q852`, `OAI_NumberTheory_Beal_Mordell_piece329`, `OAI.NumberTheory.Beal.Mordell.piece329_q852`, `OAI_NumberTheory_Beal_Mordell_piece330`, `OAI.NumberTheory.Beal.Mordell.piece330_q852`, `OAI_NumberTheory_Beal_Mordell_piece331`, `OAI.NumberTheory.Beal.Mordell.piece331_q852`, `OAI_NumberTheory_Beal_Mordell_piece332`, `OAI.NumberTheory.Beal.Mordell.piece332_q852`, `OAI_NumberTheory_Beal_Mordell_piece333`, `OAI.NumberTheory.Beal.Mordell.piece333_q852`, `OAI_NumberTheory_Beal_Mordell_piece334`, `OAI.NumberTheory.Beal.Mordell.piece334_q852`, `OAI_NumberTheory_Beal_Mordell_piece335`, `OAI.NumberTheory.Beal.Mordell.piece335_q852`, `OAI_NumberTheory_Beal_Mordell_piece336`, `OAI.NumberTheory.Beal.Mordell.piece336_q852`, `OAI_NumberTheory_Beal_Mordell_piece337`, `OAI.NumberTheory.Beal.Mordell.piece337_q852`, `OAI_NumberTheory_Beal_Mordell_piece338`, `OAI.NumberTheory.Beal.Mordell.piece338_q852`, `OAI_NumberTheory_Beal_Mordell_piece339`, `OAI.NumberTheory.Beal.Mordell.piece339_q852`, `OAI_NumberTheory_Beal_Mordell_piece340`, `OAI.NumberTheory.Beal.Mordell.piece340_q852`, `OAI_NumberTheory_Beal_Mordell_piece341`, `OAI.NumberTheory.Beal.Mordell.piece341_q852`, `OAI_NumberTheory_Beal_Mordell_piece342`, `OAI.NumberTheory.Beal.Mordell.piece342_q852`, `OAI_NumberTheory_Beal_Mordell_piece343`, `OAI.NumberTheory.Beal.Mordell.piece343_q852`, `OAI_NumberTheory_Beal_Mordell_piece344`, `OAI.NumberTheory.Beal.Mordell.piece344_q852`, `OAI_NumberTheory_Beal_Mordell_piece345`, `OAI.NumberTheory.Beal.Mordell.piece345_q852`, `OAI_NumberTheory_Beal_Mordell_piece346`, `OAI.NumberTheory.Beal.Mordell.piece346_q852`, `OAI_NumberTheory_Beal_Mordell_piece347`, `OAI.NumberTheory.Beal.Mordell.piece347_q852`, `OAI_NumberTheory_Beal_Mordell_piece348`, `OAI.NumberTheory.Beal.Mordell.piece348_q852`, `OAI_NumberTheory_Beal_Mordell_piece349`, `OAI.NumberTheory.Beal.Mordell.piece349_q852`, `OAI_NumberTheory_Beal_Mordell_piece350`, `OAI.NumberTheory.Beal.Mordell.piece350_q852`, `OAI_NumberTheory_Beal_Mordell_piece351`, `OAI.NumberTheory.Beal.Mordell.piece351_q852`, `OAI_NumberTheory_Beal_Mordell_piece352`, `OAI.NumberTheory.Beal.Mordell.piece352_q852`, `OAI_NumberTheory_Beal_Mordell_piece353`, `OAI.NumberTheory.Beal.Mordell.piece353_q852`, `OAI_NumberTheory_Beal_Mordell_piece354`, `OAI.NumberTheory.Beal.Mordell.piece354_q852`, `OAI_NumberTheory_Beal_Mordell_piece355`, `OAI.NumberTheory.Beal.Mordell.piece355_q852`, `OAI_NumberTheory_Beal_Mordell_piece356`, `OAI.NumberTheory.Beal.Mordell.piece356_q852`, `OAI_NumberTheory_Beal_Mordell_piece357`, `OAI.NumberTheory.Beal.Mordell.piece357_q852`, `OAI_NumberTheory_Beal_Mordell_piece358`, `OAI.NumberTheory.Beal.Mordell.piece358_q852`, `OAI_NumberTheory_Beal_Mordell_piece359`, `OAI.NumberTheory.Beal.Mordell.piece359_q852`, `OAI_NumberTheory_Beal_Mordell_piece360`, `OAI.NumberTheory.Beal.Mordell.piece360_q852`, `OAI_NumberTheory_Beal_Mordell_piece361`, `OAI.NumberTheory.Beal.Mordell.piece361_q852`, `OAI_NumberTheory_Beal_Mordell_piece362`, `OAI.NumberTheory.Beal.Mordell.piece362_q852`, `OAI_NumberTheory_Beal_Mordell_piece363`, `OAI.NumberTheory.Beal.Mordell.piece363_q852`, `OAI_NumberTheory_Beal_Mordell_piece364`, `OAI.NumberTheory.Beal.Mordell.piece364_q852`, `OAI_NumberTheory_Beal_Mordell_piece365`, `OAI.NumberTheory.Beal.Mordell.piece365_q852`, `OAI_NumberTheory_Beal_Mordell_piece366`, `OAI.NumberTheory.Beal.Mordell.piece366_q852`, `OAI_NumberTheory_Beal_Mordell_piece367`, `OAI.NumberTheory.Beal.Mordell.piece367_q852`, `OAI_NumberTheory_Beal_Mordell_piece368`, `OAI.NumberTheory.Beal.Mordell.piece368_q852`, `OAI_NumberTheory_Beal_Mordell_piece369`, `OAI.NumberTheory.Beal.Mordell.piece369_q852`, `OAI_NumberTheory_Beal_Mordell_piece370`, `OAI.NumberTheory.Beal.Mordell.piece370_q852`, `OAI_NumberTheory_Beal_Mordell_piece371`, `OAI.NumberTheory.Beal.Mordell.piece371_q852`, `OAI.NumberTheory.Beal.Mordell.piece372_q852`, `OAI_NumberTheory_Beal_Mordell_piece373`, `OAI.NumberTheory.Beal.Mordell.piece373_q852`, `OAI_NumberTheory_Beal_Mordell_piece374`, `OAI.NumberTheory.Beal.Mordell.piece374_q852`, `OAI_NumberTheory_Beal_Mordell_piece375`, `OAI.NumberTheory.Beal.Mordell.piece375_q852`, `OAI_NumberTheory_Beal_Mordell_piece376`, `OAI.NumberTheory.Beal.Mordell.piece376_q852`, `OAI_NumberTheory_Beal_Mordell_piece377`, `OAI.NumberTheory.Beal.Mordell.piece377_q852`, `OAI_NumberTheory_Beal_Mordell_piece378`, `OAI.NumberTheory.Beal.Mordell.piece378_q852`, `OAI_NumberTheory_Beal_Mordell_piece379`, `OAI.NumberTheory.Beal.Mordell.piece379_q852`, `OAI_NumberTheory_Beal_Mordell_piece380`, `OAI.NumberTheory.Beal.Mordell.piece380_q852`, `OAI_NumberTheory_Beal_Mordell_piece381`, `OAI.NumberTheory.Beal.Mordell.piece381_q852`, `OAI_NumberTheory_Beal_Mordell_piece382`, `OAI.NumberTheory.Beal.Mordell.piece382_q852`, `OAI_NumberTheory_Beal_Mordell_piece383`, `OAI.NumberTheory.Beal.Mordell.piece383_q852`, `OAI_NumberTheory_Beal_Mordell_piece384`, `OAI.NumberTheory.Beal.Mordell.piece384_q852`, `OAI_NumberTheory_Beal_Mordell_piece385`, `OAI.NumberTheory.Beal.Mordell.piece385_q852`, `OAI_NumberTheory_Beal_Mordell_piece386`, `OAI.NumberTheory.Beal.Mordell.piece386_q852`, `OAI_NumberTheory_Beal_Mordell_piece387`, `OAI.NumberTheory.Beal.Mordell.piece387_q852`, `OAI_NumberTheory_Beal_Mordell_piece388`, `OAI.NumberTheory.Beal.Mordell.piece388_q852`, `OAI_NumberTheory_Beal_Mordell_piece389`, `OAI.NumberTheory.Beal.Mordell.piece389_q852`, `OAI_NumberTheory_Beal_Mordell_piece390`, `OAI.NumberTheory.Beal.Mordell.piece390_q852`, `OAI_NumberTheory_Beal_Mordell_piece391`, `OAI.NumberTheory.Beal.Mordell.piece391_q852`, `OAI_NumberTheory_Beal_Mordell_piece392`, `OAI.NumberTheory.Beal.Mordell.piece392_q852`, `OAI_NumberTheory_Beal_Mordell_piece393`, `OAI.NumberTheory.Beal.Mordell.piece393_q852`, `OAI_NumberTheory_Beal_Mordell_piece394`, `OAI.NumberTheory.Beal.Mordell.piece394_q852`, `OAI_NumberTheory_Beal_Mordell_piece395`, `OAI.NumberTheory.Beal.Mordell.piece395_q852`, `OAI_NumberTheory_Beal_Mordell_piece396`, `OAI.NumberTheory.Beal.Mordell.piece396_q852`, `OAI_NumberTheory_Beal_Mordell_piece397`, `OAI.NumberTheory.Beal.Mordell.piece397_q852`, `OAI_NumberTheory_Beal_Mordell_piece398`, `OAI.NumberTheory.Beal.Mordell.piece398_q852`, `OAI_NumberTheory_Beal_Mordell_piece399`, `OAI.NumberTheory.Beal.Mordell.piece399_q852`, `OAI_NumberTheory_Beal_Mordell_piece400`, `OAI.NumberTheory.Beal.Mordell.piece400_q852`, `OAI_NumberTheory_Beal_Mordell_piece401`, `OAI.NumberTheory.Beal.Mordell.piece401_q852`, `OAI_NumberTheory_Beal_Mordell_piece402`, `OAI.NumberTheory.Beal.Mordell.piece402_q852`, `OAI_NumberTheory_Beal_Mordell_piece403`, `OAI.NumberTheory.Beal.Mordell.piece403_q852`, `OAI_NumberTheory_Beal_Mordell_piece404`, `OAI.NumberTheory.Beal.Mordell.piece404_q852`, `OAI_NumberTheory_Beal_Mordell_piece405`, `OAI.NumberTheory.Beal.Mordell.piece405_q852`, `OAI_NumberTheory_Beal_Mordell_piece406`, `OAI.NumberTheory.Beal.Mordell.piece406_q852`, `OAI_NumberTheory_Beal_Mordell_piece407`, `OAI.NumberTheory.Beal.Mordell.piece407_q852`, `OAI_NumberTheory_Beal_Mordell_piece408`, `OAI.NumberTheory.Beal.Mordell.piece408_q852`, `OAI_NumberTheory_Beal_Mordell_piece409`, `OAI.NumberTheory.Beal.Mordell.piece409_q852`, `OAI_NumberTheory_Beal_Mordell_piece410`, `OAI.NumberTheory.Beal.Mordell.piece410_q852`, `OAI_NumberTheory_Beal_Mordell_piece411`, `OAI.NumberTheory.Beal.Mordell.piece411_q852`, `OAI_NumberTheory_Beal_Mordell_piece412`, `OAI.NumberTheory.Beal.Mordell.piece412_q852`, `OAI_NumberTheory_Beal_Mordell_piece413`, `OAI.NumberTheory.Beal.Mordell.piece413_q852`, `OAI_NumberTheory_Beal_Mordell_piece414`, `OAI.NumberTheory.Beal.Mordell.piece414_q852`, `OAI_NumberTheory_Beal_Mordell_piece415`, `OAI.NumberTheory.Beal.Mordell.piece415_q852`, `OAI_NumberTheory_Beal_Mordell_piece416`, `OAI.NumberTheory.Beal.Mordell.piece416_q852`, `OAI_NumberTheory_Beal_Mordell_piece417`, `OAI.NumberTheory.Beal.Mordell.piece417_q852`, `OAI_NumberTheory_Beal_Mordell_piece418`, `OAI.NumberTheory.Beal.Mordell.piece418_q852`, `OAI_NumberTheory_Beal_Mordell_piece419`, `OAI.NumberTheory.Beal.Mordell.piece419_q852`, `OAI_NumberTheory_Beal_Mordell_piece420`, `OAI.NumberTheory.Beal.Mordell.piece420_q852`, `OAI_NumberTheory_Beal_Mordell_piece421`, `OAI.NumberTheory.Beal.Mordell.piece421_q852`, `OAI_NumberTheory_Beal_Mordell_piece422`, `OAI.NumberTheory.Beal.Mordell.piece422_q852`, `OAI_NumberTheory_Beal_Mordell_piece423`, `OAI.NumberTheory.Beal.Mordell.piece423_q852`, `OAI_NumberTheory_Beal_Mordell_piece424`, `OAI.NumberTheory.Beal.Mordell.piece424_q852`, `OAI_NumberTheory_Beal_Mordell_piece425`, `OAI.NumberTheory.Beal.Mordell.piece425_q852`, `OAI_NumberTheory_Beal_Mordell_piece426`, `OAI.NumberTheory.Beal.Mordell.piece426_q852`, `OAI_NumberTheory_Beal_Mordell_piece427`, `OAI.NumberTheory.Beal.Mordell.piece427_q852`, `OAI_NumberTheory_Beal_Mordell_piece428`, `OAI.NumberTheory.Beal.Mordell.piece428_q852`, `OAI_NumberTheory_Beal_Mordell_piece429`, `OAI.NumberTheory.Beal.Mordell.piece429_q852`, `OAI_NumberTheory_Beal_Mordell_piece430`, `OAI.NumberTheory.Beal.Mordell.piece430_q852`, `OAI_NumberTheory_Beal_Mordell_piece431`, `OAI.NumberTheory.Beal.Mordell.piece431_q852`, `OAI_NumberTheory_Beal_Mordell_piece432`, `OAI.NumberTheory.Beal.Mordell.piece432_q852`, `OAI_NumberTheory_Beal_Mordell_piece433`, `OAI.NumberTheory.Beal.Mordell.piece433_q852`, `OAI_NumberTheory_Beal_Mordell_piece434`, `OAI.NumberTheory.Beal.Mordell.piece434_q852`, `OAI_NumberTheory_Beal_Mordell_piece435`, `OAI.NumberTheory.Beal.Mordell.piece435_q852`, `OAI_NumberTheory_Beal_Mordell_piece436`, `OAI.NumberTheory.Beal.Mordell.piece436_q852`, `OAI_NumberTheory_Beal_Mordell_piece437`, `OAI.NumberTheory.Beal.Mordell.piece437_q852`, `OAI_NumberTheory_Beal_Mordell_piece438`, `OAI.NumberTheory.Beal.Mordell.piece438_q852`, `OAI_NumberTheory_Beal_Mordell_piece439`, `OAI.NumberTheory.Beal.Mordell.piece439_q852`, `OAI_NumberTheory_Beal_Mordell_piece440`, `OAI.NumberTheory.Beal.Mordell.piece440_q852`, `OAI_NumberTheory_Beal_Mordell_piece441`, `OAI.NumberTheory.Beal.Mordell.piece441_q852`, `OAI_NumberTheory_Beal_Mordell_piece442`, `OAI.NumberTheory.Beal.Mordell.piece442_q852`, `OAI_NumberTheory_Beal_Mordell_piece443`, `OAI.NumberTheory.Beal.Mordell.piece443_q852`, `OAI_NumberTheory_Beal_Mordell_piece444`, `OAI.NumberTheory.Beal.Mordell.piece444_q852`, `OAI_NumberTheory_Beal_Mordell_piece445`, `OAI.NumberTheory.Beal.Mordell.piece445_q852`, `OAI_NumberTheory_Beal_Mordell_piece446`, `OAI.NumberTheory.Beal.Mordell.piece446_q852`, `OAI_NumberTheory_Beal_Mordell_piece447`, `OAI.NumberTheory.Beal.Mordell.piece447_q852`, `OAI_NumberTheory_Beal_Mordell_piece448`, `OAI.NumberTheory.Beal.Mordell.piece448_q852`, `OAI_NumberTheory_Beal_Mordell_piece449`, `OAI.NumberTheory.Beal.Mordell.piece449_q852`, `OAI_NumberTheory_Beal_Mordell_piece450`, `OAI.NumberTheory.Beal.Mordell.piece450_q852`, `OAI_NumberTheory_Beal_Mordell_piece451`, `OAI.NumberTheory.Beal.Mordell.piece451_q852`, `OAI_NumberTheory_Beal_Mordell_piece452`, `OAI.NumberTheory.Beal.Mordell.piece452_q852`, `OAI_NumberTheory_Beal_Mordell_piece453`, `OAI.NumberTheory.Beal.Mordell.piece453_q852`, `OAI_NumberTheory_Beal_Mordell_piece454`, `OAI.NumberTheory.Beal.Mordell.piece454_q852`, `OAI_NumberTheory_Beal_Mordell_piece455`, `OAI.NumberTheory.Beal.Mordell.piece455_q852`, `OAI_NumberTheory_Beal_Mordell_piece456`, `OAI.NumberTheory.Beal.Mordell.piece456_q852`, `OAI_NumberTheory_Beal_Mordell_piece457`, `OAI.NumberTheory.Beal.Mordell.piece457_q852`, `OAI_NumberTheory_Beal_Mordell_piece458`, `OAI.NumberTheory.Beal.Mordell.piece458_q852`, `OAI_NumberTheory_Beal_Mordell_piece459`, `OAI.NumberTheory.Beal.Mordell.piece459_q852`, `OAI_NumberTheory_Beal_Mordell_piece460`, `OAI.NumberTheory.Beal.Mordell.piece460_q852`, `OAI_NumberTheory_Beal_Mordell_piece461`, `OAI.NumberTheory.Beal.Mordell.piece461_q852`, `OAI_NumberTheory_Beal_Mordell_piece462`, `OAI.NumberTheory.Beal.Mordell.piece462_q852`, `OAI_NumberTheory_Beal_Mordell_piece463`, `OAI.NumberTheory.Beal.Mordell.piece463_q852`, `OAI_NumberTheory_Beal_Mordell_piece464`, `OAI.NumberTheory.Beal.Mordell.piece464_q852`, `OAI_NumberTheory_Beal_Mordell_piece465`, `OAI.NumberTheory.Beal.Mordell.piece465_q852`, `OAI_NumberTheory_Beal_Mordell_piece466`, `OAI.NumberTheory.Beal.Mordell.piece466_q852`, `OAI_NumberTheory_Beal_Mordell_piece467`, `OAI.NumberTheory.Beal.Mordell.piece467_q852`, `OAI_NumberTheory_Beal_Mordell_piece468`, `OAI.NumberTheory.Beal.Mordell.piece468_q852`, `OAI_NumberTheory_Beal_Mordell_piece469`, `OAI.NumberTheory.Beal.Mordell.piece469_q852`, `OAI_NumberTheory_Beal_Mordell_piece470`, `OAI.NumberTheory.Beal.Mordell.piece470_q852`, `OAI_NumberTheory_Beal_Mordell_piece471`, `OAI.NumberTheory.Beal.Mordell.piece471_q852`, `OAI_NumberTheory_Beal_Mordell_piece472`, `OAI.NumberTheory.Beal.Mordell.piece472_q852`, `OAI_NumberTheory_Beal_Mordell_piece473`, `OAI.NumberTheory.Beal.Mordell.piece473_q852`, `OAI_NumberTheory_Beal_Mordell_piece474`, `OAI.NumberTheory.Beal.Mordell.piece474_q852`, `OAI_NumberTheory_Beal_Mordell_piece475`, `OAI.NumberTheory.Beal.Mordell.piece475_q852`, `OAI_NumberTheory_Beal_Mordell_piece476`, `OAI.NumberTheory.Beal.Mordell.piece476_q852`, `OAI_NumberTheory_Beal_Mordell_piece477`, `OAI.NumberTheory.Beal.Mordell.piece477_q852`, `OAI_NumberTheory_Beal_Mordell_piece478`, `OAI.NumberTheory.Beal.Mordell.piece478_q852`, `OAI_NumberTheory_Beal_Mordell_piece479`, `OAI.NumberTheory.Beal.Mordell.piece479_q852`, `OAI_NumberTheory_Beal_Mordell_piece480`, `OAI.NumberTheory.Beal.Mordell.piece480_q852`, `OAI_NumberTheory_Beal_Mordell_piece481`, `OAI.NumberTheory.Beal.Mordell.piece481_q852`, `OAI_NumberTheory_Beal_Mordell_piece482`, `OAI.NumberTheory.Beal.Mordell.piece482_q852`, `OAI_NumberTheory_Beal_Mordell_piece483`, `OAI.NumberTheory.Beal.Mordell.piece483_q852`, `OAI.NumberTheory.Beal.Mordell.piece484_q852`, `OAI_NumberTheory_Beal_Mordell_piece485`, `OAI.NumberTheory.Beal.Mordell.piece485_q852`, `OAI_NumberTheory_Beal_Mordell_piece486`, `OAI.NumberTheory.Beal.Mordell.piece486_q852`, `OAI_NumberTheory_Beal_Mordell_piece487`, `OAI.NumberTheory.Beal.Mordell.piece487_q852`, `OAI_NumberTheory_Beal_Mordell_piece488`, `OAI.NumberTheory.Beal.Mordell.piece488_q852`, `OAI_NumberTheory_Beal_Mordell_piece489`, `OAI.NumberTheory.Beal.Mordell.piece489_q852`, `OAI_NumberTheory_Beal_Mordell_piece490`, `OAI.NumberTheory.Beal.Mordell.piece490_q852`, `OAI_NumberTheory_Beal_Mordell_piece491`, `OAI.NumberTheory.Beal.Mordell.piece491_q852`, `OAI_NumberTheory_Beal_Mordell_piece492`, `OAI.NumberTheory.Beal.Mordell.piece492_q852`, `OAI_NumberTheory_Beal_Mordell_piece493`, `OAI.NumberTheory.Beal.Mordell.piece493_q852`, `OAI_NumberTheory_Beal_Mordell_piece494`, `OAI.NumberTheory.Beal.Mordell.piece494_q852`, `OAI_NumberTheory_Beal_Mordell_piece495`, `OAI.NumberTheory.Beal.Mordell.piece495_q852`, `OAI_NumberTheory_Beal_Mordell_piece496`, `OAI.NumberTheory.Beal.Mordell.piece496_q852`, `OAI_NumberTheory_Beal_Mordell_piece497`, `OAI.NumberTheory.Beal.Mordell.piece497_q852`, `OAI_NumberTheory_Beal_Mordell_piece498`, `OAI.NumberTheory.Beal.Mordell.piece498_q852`, `OAI_NumberTheory_Beal_Mordell_piece499`, `OAI.NumberTheory.Beal.Mordell.piece499_q852`, `OAI_NumberTheory_Beal_Mordell_piece500`, `OAI.NumberTheory.Beal.Mordell.piece500_q852`, `OAI_NumberTheory_Beal_Mordell_piece501`, `OAI.NumberTheory.Beal.Mordell.piece501_q852`, `OAI_NumberTheory_Beal_Mordell_piece502`, `OAI.NumberTheory.Beal.Mordell.piece502_q852`, `OAI_NumberTheory_Beal_Mordell_piece503`, `OAI.NumberTheory.Beal.Mordell.piece503_q852`, `OAI_NumberTheory_Beal_Mordell_piece504`, `OAI.NumberTheory.Beal.Mordell.piece504_q852`, `OAI_NumberTheory_Beal_Mordell_piece505`, `OAI.NumberTheory.Beal.Mordell.piece505_q852`, `OAI_NumberTheory_Beal_Mordell_piece506`, `OAI.NumberTheory.Beal.Mordell.piece506_q852`, `OAI_NumberTheory_Beal_Mordell_piece507`, `OAI.NumberTheory.Beal.Mordell.piece507_q852`, `OAI_NumberTheory_Beal_Mordell_piece508`, `OAI.NumberTheory.Beal.Mordell.piece508_q852`, `OAI_NumberTheory_Beal_Mordell_piece509`, `OAI.NumberTheory.Beal.Mordell.piece509_q852`, `OAI_NumberTheory_Beal_Mordell_piece510`, `OAI.NumberTheory.Beal.Mordell.piece510_q852`, `OAI_NumberTheory_Beal_Mordell_piece511`, `OAI.NumberTheory.Beal.Mordell.piece511_q852`, `OAI_NumberTheory_Beal_Mordell_piece512`, `OAI.NumberTheory.Beal.Mordell.piece512_q852`, `OAI_NumberTheory_Beal_Mordell_piece513`, `OAI.NumberTheory.Beal.Mordell.piece513_q852`, `OAI_NumberTheory_Beal_Mordell_piece514`, `OAI.NumberTheory.Beal.Mordell.piece514_q852`, `OAI.NumberTheory.Beal.Mordell.piece516_q852`, `OAI_NumberTheory_Beal_Mordell_piece517`, `OAI.NumberTheory.Beal.Mordell.piece517_q852`, `OAI_NumberTheory_Beal_Mordell_piece518`, `OAI.NumberTheory.Beal.Mordell.piece518_q852`, `OAI_NumberTheory_Beal_Mordell_piece519`, `OAI.NumberTheory.Beal.Mordell.piece519_q852`, `OAI_NumberTheory_Beal_Mordell_piece520`, `OAI.NumberTheory.Beal.Mordell.piece520_q852`, `OAI_NumberTheory_Beal_Mordell_piece521`, `OAI.NumberTheory.Beal.Mordell.piece521_q852`, `OAI_NumberTheory_Beal_Mordell_piece522`, `OAI.NumberTheory.Beal.Mordell.piece522_q852`, `OAI_NumberTheory_Beal_Mordell_piece523`, `OAI.NumberTheory.Beal.Mordell.piece523_q852`, `OAI_NumberTheory_Beal_Mordell_piece524`, `OAI.NumberTheory.Beal.Mordell.piece524_q852`, `OAI_NumberTheory_Beal_Mordell_piece525`, `OAI.NumberTheory.Beal.Mordell.piece525_q852`, `OAI_NumberTheory_Beal_Mordell_piece526`, `OAI.NumberTheory.Beal.Mordell.piece526_q852`, `OAI_NumberTheory_Beal_Mordell_piece527`, `OAI.NumberTheory.Beal.Mordell.piece527_q852`, `OAI_NumberTheory_Beal_Mordell_piece528`, `OAI.NumberTheory.Beal.Mordell.piece528_q852`, `OAI_NumberTheory_Beal_Mordell_piece529`, `OAI.NumberTheory.Beal.Mordell.piece529_q852`, `OAI_NumberTheory_Beal_Mordell_piece530`, `OAI.NumberTheory.Beal.Mordell.piece530_q852`, `OAI_NumberTheory_Beal_Mordell_piece531`, `OAI.NumberTheory.Beal.Mordell.piece531_q852`, `OAI_NumberTheory_Beal_Mordell_piece532`, `OAI.NumberTheory.Beal.Mordell.piece532_q852`, `OAI_NumberTheory_Beal_Mordell_piece533`, `OAI.NumberTheory.Beal.Mordell.piece533_q852`, `OAI_NumberTheory_Beal_Mordell_piece534`, `OAI.NumberTheory.Beal.Mordell.piece534_q852`, `OAI_NumberTheory_Beal_Mordell_piece535`, `OAI.NumberTheory.Beal.Mordell.piece535_q852`, `OAI_NumberTheory_Beal_Mordell_piece536`, `OAI.NumberTheory.Beal.Mordell.piece536_q852`, `OAI_NumberTheory_Beal_Mordell_piece537`, `OAI.NumberTheory.Beal.Mordell.piece537_q852`, `OAI_NumberTheory_Beal_Mordell_piece538`, `OAI.NumberTheory.Beal.Mordell.piece538_q852`, `OAI_NumberTheory_Beal_Mordell_piece539`, `OAI.NumberTheory.Beal.Mordell.piece539_q852`, `OAI_NumberTheory_Beal_Mordell_piece54`, `OAI_NumberTheory_Beal_Mordell_piece540`, `OAI.NumberTheory.Beal.Mordell.piece540_q852`, `OAI_NumberTheory_Beal_Mordell_piece541`, `OAI.NumberTheory.Beal.Mordell.piece541_q852`, `OAI_NumberTheory_Beal_Mordell_piece542`, `OAI.NumberTheory.Beal.Mordell.piece542_q852`, `OAI_NumberTheory_Beal_Mordell_piece543`, `OAI.NumberTheory.Beal.Mordell.piece543_q852`, `OAI_NumberTheory_Beal_Mordell_piece544`, `OAI.NumberTheory.Beal.Mordell.piece544_q852`, `OAI_NumberTheory_Beal_Mordell_piece545`, `OAI.NumberTheory.Beal.Mordell.piece545_q852`, `OAI_NumberTheory_Beal_Mordell_piece546`, `OAI.NumberTheory.Beal.Mordell.piece546_q852`, `OAI_NumberTheory_Beal_Mordell_piece547`, `OAI.NumberTheory.Beal.Mordell.piece547_q852`, `OAI_NumberTheory_Beal_Mordell_piece548`, `OAI.NumberTheory.Beal.Mordell.piece548_q852`, `OAI_NumberTheory_Beal_Mordell_piece549`, `OAI.NumberTheory.Beal.Mordell.piece549_q852`, `OAI.NumberTheory.Beal.Mordell.piece54_q852`, `OAI_NumberTheory_Beal_Mordell_piece550`, `OAI.NumberTheory.Beal.Mordell.piece550_q852`, `OAI_NumberTheory_Beal_Mordell_piece551`, `OAI.NumberTheory.Beal.Mordell.piece551_q852`, `OAI_NumberTheory_Beal_Mordell_piece552`, `OAI.NumberTheory.Beal.Mordell.piece552_q852`, `OAI_NumberTheory_Beal_Mordell_piece553`, `OAI.NumberTheory.Beal.Mordell.piece553_q852`, `OAI_NumberTheory_Beal_Mordell_piece554`, `OAI.NumberTheory.Beal.Mordell.piece554_q852`, `OAI_NumberTheory_Beal_Mordell_piece555`, `OAI.NumberTheory.Beal.Mordell.piece555_q852`, `OAI_NumberTheory_Beal_Mordell_piece556`, `OAI.NumberTheory.Beal.Mordell.piece556_q852`, `OAI_NumberTheory_Beal_Mordell_piece557`, `OAI.NumberTheory.Beal.Mordell.piece557_q852`, `OAI_NumberTheory_Beal_Mordell_piece558`, `OAI.NumberTheory.Beal.Mordell.piece558_q852`, `OAI_NumberTheory_Beal_Mordell_piece559`, `OAI.NumberTheory.Beal.Mordell.piece559_q852`, `OAI_NumberTheory_Beal_Mordell_piece56`, `OAI_NumberTheory_Beal_Mordell_piece560`, `OAI.NumberTheory.Beal.Mordell.piece560_q852`, `OAI_NumberTheory_Beal_Mordell_piece561`, `OAI.NumberTheory.Beal.Mordell.piece561_q852`, `OAI_NumberTheory_Beal_Mordell_piece562`, `OAI.NumberTheory.Beal.Mordell.piece562_q852`, `OAI_NumberTheory_Beal_Mordell_piece563`, `OAI.NumberTheory.Beal.Mordell.piece563_q852`, `OAI_NumberTheory_Beal_Mordell_piece564`, `OAI.NumberTheory.Beal.Mordell.piece564_q852`, `OAI_NumberTheory_Beal_Mordell_piece565`, `OAI.NumberTheory.Beal.Mordell.piece565_q852`, `OAI_NumberTheory_Beal_Mordell_piece566`, `OAI.NumberTheory.Beal.Mordell.piece566_q852`, `OAI_NumberTheory_Beal_Mordell_piece567`, `OAI.NumberTheory.Beal.Mordell.piece567_q852`, `OAI_NumberTheory_Beal_Mordell_piece568`, `OAI.NumberTheory.Beal.Mordell.piece568_q852`, `OAI_NumberTheory_Beal_Mordell_piece569`, `OAI.NumberTheory.Beal.Mordell.piece569_q852`, `OAI.NumberTheory.Beal.Mordell.piece56_q852`, `OAI_NumberTheory_Beal_Mordell_piece570`, `OAI.NumberTheory.Beal.Mordell.piece570_q852`, `OAI_NumberTheory_Beal_Mordell_piece571`, `OAI.NumberTheory.Beal.Mordell.piece571_q852`, `OAI_NumberTheory_Beal_Mordell_piece572`, `OAI.NumberTheory.Beal.Mordell.piece572_q852`, `OAI_NumberTheory_Beal_Mordell_piece573`, `OAI.NumberTheory.Beal.Mordell.piece573_q852`, `OAI_NumberTheory_Beal_Mordell_piece574`, `OAI.NumberTheory.Beal.Mordell.piece574_q852`, `OAI_NumberTheory_Beal_Mordell_piece575`, `OAI.NumberTheory.Beal.Mordell.piece575_q852`, `OAI_NumberTheory_Beal_Mordell_piece576`, `OAI.NumberTheory.Beal.Mordell.piece576_q852`, `OAI_NumberTheory_Beal_Mordell_piece577`, `OAI.NumberTheory.Beal.Mordell.piece577_q852`, `OAI_NumberTheory_Beal_Mordell_piece578`, `OAI.NumberTheory.Beal.Mordell.piece578_q852`, `OAI_NumberTheory_Beal_Mordell_piece579`, `OAI.NumberTheory.Beal.Mordell.piece579_q852`, `OAI_NumberTheory_Beal_Mordell_piece580`, `OAI.NumberTheory.Beal.Mordell.piece580_q852`, `OAI_NumberTheory_Beal_Mordell_piece581`, `OAI.NumberTheory.Beal.Mordell.piece581_q852`, `OAI_NumberTheory_Beal_Mordell_piece582`, `OAI.NumberTheory.Beal.Mordell.piece582_q852`, `OAI_NumberTheory_Beal_Mordell_piece583`, `OAI.NumberTheory.Beal.Mordell.piece583_q852`, `OAI_NumberTheory_Beal_Mordell_piece584`, `OAI.NumberTheory.Beal.Mordell.piece584_q852`, `OAI_NumberTheory_Beal_Mordell_piece585`, `OAI.NumberTheory.Beal.Mordell.piece585_q852`, `OAI_NumberTheory_Beal_Mordell_piece586`, `OAI.NumberTheory.Beal.Mordell.piece586_q852`, `OAI_NumberTheory_Beal_Mordell_piece587`, `OAI.NumberTheory.Beal.Mordell.piece587_q852`, `OAI_NumberTheory_Beal_Mordell_piece588`, `OAI.NumberTheory.Beal.Mordell.piece588_q852`, `OAI_NumberTheory_Beal_Mordell_piece589`, `OAI.NumberTheory.Beal.Mordell.piece589_q852`, `OAI_NumberTheory_Beal_Mordell_piece590`, `OAI.NumberTheory.Beal.Mordell.piece590_q852`, `OAI.NumberTheory.Beal.Mordell.piece591_q852`, `OAI_NumberTheory_Beal_Mordell_piece592`, `OAI.NumberTheory.Beal.Mordell.piece592_q852`, `OAI_NumberTheory_Beal_Mordell_piece593`, `OAI.NumberTheory.Beal.Mordell.piece593_q852`, `OAI_NumberTheory_Beal_Mordell_piece594`, `OAI.NumberTheory.Beal.Mordell.piece594_q852`, `OAI_NumberTheory_Beal_Mordell_piece595`, `OAI.NumberTheory.Beal.Mordell.piece595_q852`, `OAI_NumberTheory_Beal_Mordell_piece596`, `OAI.NumberTheory.Beal.Mordell.piece596_q852`, `OAI_NumberTheory_Beal_Mordell_piece597`, `OAI.NumberTheory.Beal.Mordell.piece597_q852`, `OAI_NumberTheory_Beal_Mordell_piece598`, `OAI.NumberTheory.Beal.Mordell.piece598_q852`, `OAI_NumberTheory_Beal_Mordell_piece599`, `OAI.NumberTheory.Beal.Mordell.piece599_q852`, `OAI_NumberTheory_Beal_Mordell_piece600`, `OAI.NumberTheory.Beal.Mordell.piece600_q852`, `OAI_NumberTheory_Beal_Mordell_piece601`, `OAI.NumberTheory.Beal.Mordell.piece601_q852`, `OAI_NumberTheory_Beal_Mordell_piece602`, `OAI.NumberTheory.Beal.Mordell.piece602_q852`, `OAI_NumberTheory_Beal_Mordell_piece603`, `OAI.NumberTheory.Beal.Mordell.piece603_q852`, `OAI_NumberTheory_Beal_Mordell_piece604`, `OAI.NumberTheory.Beal.Mordell.piece604_q852`, `OAI_NumberTheory_Beal_Mordell_piece605`, `OAI.NumberTheory.Beal.Mordell.piece605_q852`, `OAI_NumberTheory_Beal_Mordell_piece606`, `OAI.NumberTheory.Beal.Mordell.piece606_q852`, `OAI_NumberTheory_Beal_Mordell_piece607`, `OAI.NumberTheory.Beal.Mordell.piece607_q852`, `OAI_NumberTheory_Beal_Mordell_piece608`, `OAI.NumberTheory.Beal.Mordell.piece608_q852`, `OAI_NumberTheory_Beal_Mordell_piece609`, `OAI.NumberTheory.Beal.Mordell.piece609_q852`, `OAI_NumberTheory_Beal_Mordell_piece610`, `OAI.NumberTheory.Beal.Mordell.piece610_q852`, `OAI_NumberTheory_Beal_Mordell_piece611`, `OAI.NumberTheory.Beal.Mordell.piece611_q852`, `OAI_NumberTheory_Beal_Mordell_piece612`, `OAI.NumberTheory.Beal.Mordell.piece612_q852`, `OAI_NumberTheory_Beal_Mordell_piece613`, `OAI.NumberTheory.Beal.Mordell.piece613_q852`, `OAI_NumberTheory_Beal_Mordell_piece614`, `OAI.NumberTheory.Beal.Mordell.piece614_q852`, `OAI_NumberTheory_Beal_Mordell_piece615`, `OAI.NumberTheory.Beal.Mordell.piece615_q852`, `OAI_NumberTheory_Beal_Mordell_piece616`, `OAI.NumberTheory.Beal.Mordell.piece616_q852`, `OAI_NumberTheory_Beal_Mordell_piece617`, `OAI.NumberTheory.Beal.Mordell.piece617_q852`, `OAI_NumberTheory_Beal_Mordell_piece618`, `OAI.NumberTheory.Beal.Mordell.piece618_q852`, `OAI_NumberTheory_Beal_Mordell_piece619`, `OAI.NumberTheory.Beal.Mordell.piece619_q852`, `OAI_NumberTheory_Beal_Mordell_piece620`, `OAI.NumberTheory.Beal.Mordell.piece620_q852`, `OAI.NumberTheory.Beal.Mordell.piece621_q852`, `OAI_NumberTheory_Beal_Mordell_piece622`, `OAI.NumberTheory.Beal.Mordell.piece622_q852`, `OAI_NumberTheory_Beal_Mordell_piece623`, `OAI.NumberTheory.Beal.Mordell.piece623_q852`, `OAI_NumberTheory_Beal_Mordell_piece624`, `OAI.NumberTheory.Beal.Mordell.piece624_q852`, `OAI_NumberTheory_Beal_Mordell_piece625`, `OAI.NumberTheory.Beal.Mordell.piece625_q852`, `OAI_NumberTheory_Beal_Mordell_piece626`, `OAI.NumberTheory.Beal.Mordell.piece626_q852`, `OAI_NumberTheory_Beal_Mordell_piece627`, `OAI.NumberTheory.Beal.Mordell.piece627_q852`, `OAI_NumberTheory_Beal_Mordell_piece628`, `OAI.NumberTheory.Beal.Mordell.piece628_q852`, `OAI_NumberTheory_Beal_Mordell_piece629`, `OAI.NumberTheory.Beal.Mordell.piece629_q852`, `OAI_NumberTheory_Beal_Mordell_piece630`, `OAI.NumberTheory.Beal.Mordell.piece630_q852`, `OAI_NumberTheory_Beal_Mordell_piece631`, `OAI.NumberTheory.Beal.Mordell.piece631_q852`, `OAI_NumberTheory_Beal_Mordell_piece633`, `OAI.NumberTheory.Beal.Mordell.piece633_q852`, `OAI_NumberTheory_Beal_Mordell_piece634`, `OAI.NumberTheory.Beal.Mordell.piece634_q852`, `OAI_NumberTheory_Beal_Mordell_piece635`, `OAI.NumberTheory.Beal.Mordell.piece635_q852`, `OAI_NumberTheory_Beal_Mordell_piece636`, `OAI.NumberTheory.Beal.Mordell.piece636_q852`, `OAI_NumberTheory_Beal_Mordell_piece637`, `OAI.NumberTheory.Beal.Mordell.piece637_q852`, `OAI_NumberTheory_Beal_Mordell_piece638`, `OAI.NumberTheory.Beal.Mordell.piece638_q852`, `OAI_NumberTheory_Beal_Mordell_piece639`, `OAI.NumberTheory.Beal.Mordell.piece639_q852`, `OAI_NumberTheory_Beal_Mordell_piece640`, `OAI.NumberTheory.Beal.Mordell.piece640_q852`, `OAI_NumberTheory_Beal_Mordell_piece641`, `OAI.NumberTheory.Beal.Mordell.piece641_q852`, `OAI_NumberTheory_Beal_Mordell_piece642`, `OAI.NumberTheory.Beal.Mordell.piece642_q852`, `OAI_NumberTheory_Beal_Mordell_piece643`, `OAI.NumberTheory.Beal.Mordell.piece643_q852`, `OAI.NumberTheory.Beal.Mordell.piece644_q852`, `OAI_NumberTheory_Beal_Mordell_piece645`, `OAI.NumberTheory.Beal.Mordell.piece645_q852`, `OAI_NumberTheory_Beal_Mordell_piece646`, `OAI.NumberTheory.Beal.Mordell.piece646_q852`, `OAI_NumberTheory_Beal_Mordell_piece647`, `OAI.NumberTheory.Beal.Mordell.piece647_q852`, `OAI_NumberTheory_Beal_Mordell_piece648`, `OAI.NumberTheory.Beal.Mordell.piece648_q852`, `OAI_NumberTheory_Beal_Mordell_piece649`, `OAI.NumberTheory.Beal.Mordell.piece649_q852`, `OAI_NumberTheory_Beal_Mordell_piece650`, `OAI.NumberTheory.Beal.Mordell.piece650_q852`, `OAI_NumberTheory_Beal_Mordell_piece651`, `OAI.NumberTheory.Beal.Mordell.piece651_q852`, `OAI_NumberTheory_Beal_Mordell_piece652`, `OAI.NumberTheory.Beal.Mordell.piece652_q852`, `OAI_NumberTheory_Beal_Mordell_piece653`, `OAI.NumberTheory.Beal.Mordell.piece653_q852`, `OAI_NumberTheory_Beal_Mordell_piece654`, `OAI.NumberTheory.Beal.Mordell.piece654_q852`, `OAI_NumberTheory_Beal_Mordell_piece655`, `OAI.NumberTheory.Beal.Mordell.piece655_q852`, `OAI_NumberTheory_Beal_Mordell_piece656`, `OAI.NumberTheory.Beal.Mordell.piece656_q852`, `OAI_NumberTheory_Beal_Mordell_piece657`, `OAI.NumberTheory.Beal.Mordell.piece657_q852`, `OAI_NumberTheory_Beal_Mordell_piece658`, `OAI.NumberTheory.Beal.Mordell.piece658_q852`, `OAI_NumberTheory_Beal_Mordell_piece659`, `OAI.NumberTheory.Beal.Mordell.piece659_q852`, `OAI_NumberTheory_Beal_Mordell_piece660`, `OAI.NumberTheory.Beal.Mordell.piece660_q852`, `OAI_NumberTheory_Beal_Mordell_piece661`, `OAI.NumberTheory.Beal.Mordell.piece661_q852`, `OAI_NumberTheory_Beal_Mordell_piece662`, `OAI.NumberTheory.Beal.Mordell.piece662_q852`, `OAI_NumberTheory_Beal_Mordell_piece663`, `OAI.NumberTheory.Beal.Mordell.piece663_q852`, `OAI_NumberTheory_Beal_Mordell_piece664`, `OAI.NumberTheory.Beal.Mordell.piece664_q852`, `OAI_NumberTheory_Beal_Mordell_piece665`, `OAI.NumberTheory.Beal.Mordell.piece665_q852`, `OAI_NumberTheory_Beal_Mordell_piece666`, `OAI.NumberTheory.Beal.Mordell.piece666_q852`, `OAI_NumberTheory_Beal_Mordell_piece667`, `OAI.NumberTheory.Beal.Mordell.piece667_q852`, `OAI_NumberTheory_Beal_Mordell_piece668`, `OAI.NumberTheory.Beal.Mordell.piece668_q852`, `OAI_NumberTheory_Beal_Mordell_piece669`, `OAI.NumberTheory.Beal.Mordell.piece669_q852`, `OAI_NumberTheory_Beal_Mordell_piece670`, `OAI.NumberTheory.Beal.Mordell.piece670_q852`, `OAI_NumberTheory_Beal_Mordell_piece671`, `OAI.NumberTheory.Beal.Mordell.piece671_q852`, `OAI_NumberTheory_Beal_Mordell_piece672`, `OAI.NumberTheory.Beal.Mordell.piece672_q852`, `OAI_NumberTheory_Beal_Mordell_piece673`, `OAI.NumberTheory.Beal.Mordell.piece673_q852`, `OAI_NumberTheory_Beal_Mordell_piece674`, `OAI.NumberTheory.Beal.Mordell.piece674_q852`, `OAI_NumberTheory_Beal_Mordell_piece675`, `OAI.NumberTheory.Beal.Mordell.piece675_q852`, `OAI_NumberTheory_Beal_Mordell_piece676`, `OAI.NumberTheory.Beal.Mordell.piece676_q852`, `OAI_NumberTheory_Beal_Mordell_piece677`, `OAI.NumberTheory.Beal.Mordell.piece677_q852`, `OAI_NumberTheory_Beal_Mordell_piece678`, `OAI.NumberTheory.Beal.Mordell.piece678_q852`, `OAI_NumberTheory_Beal_Mordell_piece679`, `OAI.NumberTheory.Beal.Mordell.piece679_q852`, `OAI_NumberTheory_Beal_Mordell_piece68`, `OAI_NumberTheory_Beal_Mordell_piece680`, `OAI.NumberTheory.Beal.Mordell.piece680_q852`, `OAI_NumberTheory_Beal_Mordell_piece681`, `OAI.NumberTheory.Beal.Mordell.piece681_q852`, `OAI_NumberTheory_Beal_Mordell_piece682`, `OAI.NumberTheory.Beal.Mordell.piece682_q852`, `OAI_NumberTheory_Beal_Mordell_piece683`, `OAI.NumberTheory.Beal.Mordell.piece683_q852`, `OAI_NumberTheory_Beal_Mordell_piece684`, `OAI.NumberTheory.Beal.Mordell.piece684_q852`, `OAI_NumberTheory_Beal_Mordell_piece685`, `OAI.NumberTheory.Beal.Mordell.piece685_q852`, `OAI_NumberTheory_Beal_Mordell_piece686`, `OAI.NumberTheory.Beal.Mordell.piece686_q852`, `OAI_NumberTheory_Beal_Mordell_piece687`, `OAI.NumberTheory.Beal.Mordell.piece687_q852`, `OAI_NumberTheory_Beal_Mordell_piece688`, `OAI.NumberTheory.Beal.Mordell.piece688_q852`, `OAI_NumberTheory_Beal_Mordell_piece689`, `OAI.NumberTheory.Beal.Mordell.piece689_q852`, `OAI.NumberTheory.Beal.Mordell.piece68_q852`, `OAI_NumberTheory_Beal_Mordell_piece69`, `OAI_NumberTheory_Beal_Mordell_piece690`, `OAI.NumberTheory.Beal.Mordell.piece690_q852`, `OAI_NumberTheory_Beal_Mordell_piece691`, `OAI.NumberTheory.Beal.Mordell.piece691_q852`, `OAI_NumberTheory_Beal_Mordell_piece692`, `OAI.NumberTheory.Beal.Mordell.piece692_q852`, `OAI_NumberTheory_Beal_Mordell_piece693`, `OAI.NumberTheory.Beal.Mordell.piece693_q852`, `OAI_NumberTheory_Beal_Mordell_piece694`, `OAI.NumberTheory.Beal.Mordell.piece694_q852`, `OAI_NumberTheory_Beal_Mordell_piece695`, `OAI.NumberTheory.Beal.Mordell.piece695_q852`, `OAI_NumberTheory_Beal_Mordell_piece696`, `OAI.NumberTheory.Beal.Mordell.piece696_q852`, `OAI_NumberTheory_Beal_Mordell_piece697`, `OAI.NumberTheory.Beal.Mordell.piece697_q852`, `OAI_NumberTheory_Beal_Mordell_piece698`, `OAI.NumberTheory.Beal.Mordell.piece698_q852`, `OAI_NumberTheory_Beal_Mordell_piece699`, `OAI.NumberTheory.Beal.Mordell.piece699_q852`, `OAI.NumberTheory.Beal.Mordell.piece69_q852`, `OAI_NumberTheory_Beal_Mordell_piece70`, `OAI_NumberTheory_Beal_Mordell_piece700`, `OAI.NumberTheory.Beal.Mordell.piece700_q852`, `OAI_NumberTheory_Beal_Mordell_piece701`, `OAI.NumberTheory.Beal.Mordell.piece701_q852`, `OAI_NumberTheory_Beal_Mordell_piece702`, `OAI.NumberTheory.Beal.Mordell.piece702_q852`, `OAI_NumberTheory_Beal_Mordell_piece703`, `OAI.NumberTheory.Beal.Mordell.piece703_q852`, `OAI_NumberTheory_Beal_Mordell_piece704`, `OAI.NumberTheory.Beal.Mordell.piece704_q852`, `OAI_NumberTheory_Beal_Mordell_piece705`, `OAI.NumberTheory.Beal.Mordell.piece705_q852`, `OAI_NumberTheory_Beal_Mordell_piece706`, `OAI.NumberTheory.Beal.Mordell.piece706_q852`, `OAI_NumberTheory_Beal_Mordell_piece707`, `OAI.NumberTheory.Beal.Mordell.piece707_q852`, `OAI_NumberTheory_Beal_Mordell_piece708`, `OAI.NumberTheory.Beal.Mordell.piece708_q852`, `OAI_NumberTheory_Beal_Mordell_piece709`, `OAI.NumberTheory.Beal.Mordell.piece709_q852`, `OAI.NumberTheory.Beal.Mordell.piece70_q852`, `OAI_NumberTheory_Beal_Mordell_piece710`, `OAI.NumberTheory.Beal.Mordell.piece710_q852`, `OAI_NumberTheory_Beal_Mordell_piece711`, `OAI.NumberTheory.Beal.Mordell.piece711_q852`, `OAI_NumberTheory_Beal_Mordell_piece712`, `OAI.NumberTheory.Beal.Mordell.piece712_q852`, `OAI_NumberTheory_Beal_Mordell_piece713`, `OAI.NumberTheory.Beal.Mordell.piece713_q852`, `OAI_NumberTheory_Beal_Mordell_piece714`, `OAI.NumberTheory.Beal.Mordell.piece714_q852`, `OAI_NumberTheory_Beal_Mordell_piece715`, `OAI.NumberTheory.Beal.Mordell.piece715_q852`, `OAI_NumberTheory_Beal_Mordell_piece716`, `OAI.NumberTheory.Beal.Mordell.piece716_q852`, `OAI_NumberTheory_Beal_Mordell_piece718`, `OAI.NumberTheory.Beal.Mordell.piece718_q852`, `OAI_NumberTheory_Beal_Mordell_piece719`, `OAI.NumberTheory.Beal.Mordell.piece719_q852`, `OAI.NumberTheory.Beal.Mordell.piece71_q852`, `OAI_NumberTheory_Beal_Mordell_piece72`, `OAI_NumberTheory_Beal_Mordell_piece720`, `OAI.NumberTheory.Beal.Mordell.piece720_q852`, `OAI_NumberTheory_Beal_Mordell_piece721`, `OAI.NumberTheory.Beal.Mordell.piece721_q852`, `OAI_NumberTheory_Beal_Mordell_piece722`, `OAI.NumberTheory.Beal.Mordell.piece722_q852`, `OAI_NumberTheory_Beal_Mordell_piece723`, `OAI.NumberTheory.Beal.Mordell.piece723_q852`, `OAI.NumberTheory.Beal.Mordell.piece724_q852`, `OAI_NumberTheory_Beal_Mordell_piece726`, `OAI.NumberTheory.Beal.Mordell.piece726_q852`, `OAI_NumberTheory_Beal_Mordell_piece727`, `OAI.NumberTheory.Beal.Mordell.piece727_q852`, `OAI_NumberTheory_Beal_Mordell_piece728`, `OAI.NumberTheory.Beal.Mordell.piece728_q852`, `OAI_NumberTheory_Beal_Mordell_piece729`, `OAI.NumberTheory.Beal.Mordell.piece729_q852`, `OAI.NumberTheory.Beal.Mordell.piece72_q852`, `OAI_NumberTheory_Beal_Mordell_piece730`, `OAI.NumberTheory.Beal.Mordell.piece730_q852`, `OAI_NumberTheory_Beal_Mordell_piece732`, `OAI.NumberTheory.Beal.Mordell.piece732_q852`, `OAI_NumberTheory_Beal_Mordell_piece733`, `OAI.NumberTheory.Beal.Mordell.piece733_q852`, `OAI_NumberTheory_Beal_Mordell_piece734`, `OAI.NumberTheory.Beal.Mordell.piece734_q852`, `OAI_NumberTheory_Beal_Mordell_piece735`, `OAI.NumberTheory.Beal.Mordell.piece735_q852`, `OAI_NumberTheory_Beal_Mordell_piece736`, `OAI.NumberTheory.Beal.Mordell.piece736_q852`, `OAI_NumberTheory_Beal_Mordell_piece737`, `OAI.NumberTheory.Beal.Mordell.piece737_q852`, `OAI_NumberTheory_Beal_Mordell_piece738`, `OAI.NumberTheory.Beal.Mordell.piece738_q852`, `OAI_NumberTheory_Beal_Mordell_piece739`, `OAI.NumberTheory.Beal.Mordell.piece739_q852`, `OAI_NumberTheory_Beal_Mordell_piece740`, `OAI.NumberTheory.Beal.Mordell.piece740_q852`, `OAI_NumberTheory_Beal_Mordell_piece741`, `OAI.NumberTheory.Beal.Mordell.piece741_q852`, `OAI_NumberTheory_Beal_Mordell_piece742`, `OAI.NumberTheory.Beal.Mordell.piece742_q852`, `OAI_NumberTheory_Beal_Mordell_piece743`, `OAI.NumberTheory.Beal.Mordell.piece743_q852`, `OAI_NumberTheory_Beal_Mordell_piece744`, `OAI.NumberTheory.Beal.Mordell.piece744_q852`, `OAI_NumberTheory_Beal_Mordell_piece745`, `OAI.NumberTheory.Beal.Mordell.piece745_q852`, `OAI_NumberTheory_Beal_Mordell_piece746`, `OAI.NumberTheory.Beal.Mordell.piece746_q852`, `OAI_NumberTheory_Beal_Mordell_piece747`, `OAI.NumberTheory.Beal.Mordell.piece747_q852`, `OAI_NumberTheory_Beal_Mordell_piece748`, `OAI.NumberTheory.Beal.Mordell.piece748_q852`, `OAI_NumberTheory_Beal_Mordell_piece749`, `OAI.NumberTheory.Beal.Mordell.piece749_q852`, `OAI_NumberTheory_Beal_Mordell_piece750`, `OAI.NumberTheory.Beal.Mordell.piece750_q852`, `OAI_NumberTheory_Beal_Mordell_piece751`, `OAI.NumberTheory.Beal.Mordell.piece751_q852`, `OAI_NumberTheory_Beal_Mordell_piece752`, `OAI.NumberTheory.Beal.Mordell.piece752_q852`, `OAI_NumberTheory_Beal_Mordell_piece753`, `OAI.NumberTheory.Beal.Mordell.piece753_q852`, `OAI_NumberTheory_Beal_Mordell_piece754`, `OAI.NumberTheory.Beal.Mordell.piece754_q852`, `OAI_NumberTheory_Beal_Mordell_piece755`, `OAI.NumberTheory.Beal.Mordell.piece755_q852`, `OAI_NumberTheory_Beal_Mordell_piece756`, `OAI.NumberTheory.Beal.Mordell.piece756_q852`, `OAI_NumberTheory_Beal_Mordell_piece757`, `OAI.NumberTheory.Beal.Mordell.piece757_q852`, `OAI_NumberTheory_Beal_Mordell_piece758`, `OAI.NumberTheory.Beal.Mordell.piece758_q852`, `OAI_NumberTheory_Beal_Mordell_piece759`, `OAI.NumberTheory.Beal.Mordell.piece759_q852`, `OAI_NumberTheory_Beal_Mordell_piece76`, `OAI_NumberTheory_Beal_Mordell_piece760`, `OAI.NumberTheory.Beal.Mordell.piece760_q852`, `OAI_NumberTheory_Beal_Mordell_piece761`, `OAI.NumberTheory.Beal.Mordell.piece761_q852`, `OAI_NumberTheory_Beal_Mordell_piece762`, `OAI.NumberTheory.Beal.Mordell.piece762_q852`, `OAI_NumberTheory_Beal_Mordell_piece763`, `OAI.NumberTheory.Beal.Mordell.piece763_q852`, `OAI_NumberTheory_Beal_Mordell_piece764`, `OAI.NumberTheory.Beal.Mordell.piece764_q852`, `OAI_NumberTheory_Beal_Mordell_piece765`, `OAI.NumberTheory.Beal.Mordell.piece765_q852`, `OAI_NumberTheory_Beal_Mordell_piece766`, `OAI.NumberTheory.Beal.Mordell.piece766_q852`, `OAI_NumberTheory_Beal_Mordell_piece767`, `OAI.NumberTheory.Beal.Mordell.piece767_q852`, `OAI_NumberTheory_Beal_Mordell_piece768`, `OAI.NumberTheory.Beal.Mordell.piece768_q852`, `OAI_NumberTheory_Beal_Mordell_piece769`, `OAI.NumberTheory.Beal.Mordell.piece769_q852`, `OAI.NumberTheory.Beal.Mordell.piece76_q852`, `OAI_NumberTheory_Beal_Mordell_piece77`, `OAI_NumberTheory_Beal_Mordell_piece770`, `OAI.NumberTheory.Beal.Mordell.piece770_q852`, `OAI_NumberTheory_Beal_Mordell_piece771`, `OAI.NumberTheory.Beal.Mordell.piece771_q852`, `OAI_NumberTheory_Beal_Mordell_piece772`, `OAI.NumberTheory.Beal.Mordell.piece772_q852`, `OAI_NumberTheory_Beal_Mordell_piece773`, `OAI.NumberTheory.Beal.Mordell.piece773_q852`, `OAI_NumberTheory_Beal_Mordell_piece774`, `OAI.NumberTheory.Beal.Mordell.piece774_q852`, `OAI_NumberTheory_Beal_Mordell_piece775`, `OAI.NumberTheory.Beal.Mordell.piece775_q852`, `OAI_NumberTheory_Beal_Mordell_piece776`, `OAI.NumberTheory.Beal.Mordell.piece776_q852`, `OAI_NumberTheory_Beal_Mordell_piece777`, `OAI.NumberTheory.Beal.Mordell.piece777_q852`, `OAI_NumberTheory_Beal_Mordell_piece778`, `OAI.NumberTheory.Beal.Mordell.piece778_q852`, `OAI_NumberTheory_Beal_Mordell_piece779`, `OAI.NumberTheory.Beal.Mordell.piece779_q852`, `OAI.NumberTheory.Beal.Mordell.piece77_q852`, `OAI_NumberTheory_Beal_Mordell_piece78`, `OAI_NumberTheory_Beal_Mordell_piece780`, `OAI.NumberTheory.Beal.Mordell.piece780_q852`, `OAI_NumberTheory_Beal_Mordell_piece781`, `OAI.NumberTheory.Beal.Mordell.piece781_q852`, `OAI_NumberTheory_Beal_Mordell_piece782`, `OAI.NumberTheory.Beal.Mordell.piece782_q852`, `OAI_NumberTheory_Beal_Mordell_piece783`, `OAI.NumberTheory.Beal.Mordell.piece783_q852`, `OAI_NumberTheory_Beal_Mordell_piece784`, `OAI.NumberTheory.Beal.Mordell.piece784_q852`, `OAI_NumberTheory_Beal_Mordell_piece785`, `OAI.NumberTheory.Beal.Mordell.piece785_q852`, `OAI_NumberTheory_Beal_Mordell_piece786`, `OAI.NumberTheory.Beal.Mordell.piece786_q852`, `OAI_NumberTheory_Beal_Mordell_piece787`, `OAI.NumberTheory.Beal.Mordell.piece787_q852`, `OAI_NumberTheory_Beal_Mordell_piece788`, `OAI.NumberTheory.Beal.Mordell.piece788_q852`, `OAI_NumberTheory_Beal_Mordell_piece789`, `OAI.NumberTheory.Beal.Mordell.piece789_q852`, `OAI.NumberTheory.Beal.Mordell.piece78_q852`, `OAI_NumberTheory_Beal_Mordell_piece79`, `OAI_NumberTheory_Beal_Mordell_piece790`, `OAI.NumberTheory.Beal.Mordell.piece790_q852`, `OAI_NumberTheory_Beal_Mordell_piece791`, `OAI.NumberTheory.Beal.Mordell.piece791_q852`, `OAI_NumberTheory_Beal_Mordell_piece792`, `OAI.NumberTheory.Beal.Mordell.piece792_q852`, `OAI_NumberTheory_Beal_Mordell_piece793`, `OAI.NumberTheory.Beal.Mordell.piece793_q852`, `OAI_NumberTheory_Beal_Mordell_piece794`, `OAI.NumberTheory.Beal.Mordell.piece794_q852`, `OAI_NumberTheory_Beal_Mordell_piece795`, `OAI.NumberTheory.Beal.Mordell.piece795_q852`, `OAI_NumberTheory_Beal_Mordell_piece796`, `OAI.NumberTheory.Beal.Mordell.piece796_q852`, `OAI_NumberTheory_Beal_Mordell_piece797`, `OAI.NumberTheory.Beal.Mordell.piece797_q852`, `OAI_NumberTheory_Beal_Mordell_piece798`, `OAI.NumberTheory.Beal.Mordell.piece798_q852`, `OAI_NumberTheory_Beal_Mordell_piece799`, `OAI.NumberTheory.Beal.Mordell.piece799_q852`, `OAI.NumberTheory.Beal.Mordell.piece79_q852`, `OAI.NumberTheory.Beal.Mordell.piece800_q852`, `OAI_NumberTheory_Beal_Mordell_piece801`, `OAI.NumberTheory.Beal.Mordell.piece801_q852`, `OAI_NumberTheory_Beal_Mordell_piece802`, `OAI.NumberTheory.Beal.Mordell.piece802_q852`, `OAI_NumberTheory_Beal_Mordell_piece803`, `OAI.NumberTheory.Beal.Mordell.piece803_q852`, `OAI_NumberTheory_Beal_Mordell_piece804`, `OAI.NumberTheory.Beal.Mordell.piece804_q852`, `OAI_NumberTheory_Beal_Mordell_piece805`, `OAI.NumberTheory.Beal.Mordell.piece805_q852`, `OAI_NumberTheory_Beal_Mordell_piece806`, `OAI.NumberTheory.Beal.Mordell.piece806_q852`, `OAI_NumberTheory_Beal_Mordell_piece808`, `OAI.NumberTheory.Beal.Mordell.piece808_q852`, `OAI_NumberTheory_Beal_Mordell_piece809`, `OAI.NumberTheory.Beal.Mordell.piece809_q852`, `OAI_NumberTheory_Beal_Mordell_piece810`, `OAI.NumberTheory.Beal.Mordell.piece810_q852`, `OAI_NumberTheory_Beal_Mordell_piece811`, `OAI.NumberTheory.Beal.Mordell.piece811_q852`, `OAI_NumberTheory_Beal_Mordell_piece812`, `OAI.NumberTheory.Beal.Mordell.piece812_q852`, `OAI_NumberTheory_Beal_Mordell_piece813`, `OAI.NumberTheory.Beal.Mordell.piece813_q852`, `OAI_NumberTheory_Beal_Mordell_piece814`, `OAI.NumberTheory.Beal.Mordell.piece814_q852`, `OAI_NumberTheory_Beal_Mordell_piece815`, `OAI.NumberTheory.Beal.Mordell.piece815_q852`, `OAI_NumberTheory_Beal_Mordell_piece816`, `OAI.NumberTheory.Beal.Mordell.piece816_q852`, `OAI_NumberTheory_Beal_Mordell_piece817`, `OAI.NumberTheory.Beal.Mordell.piece817_q852`, `OAI_NumberTheory_Beal_Mordell_piece818`, `OAI.NumberTheory.Beal.Mordell.piece818_q852`, `OAI_NumberTheory_Beal_Mordell_piece819`, `OAI.NumberTheory.Beal.Mordell.piece819_q852`, `OAI_NumberTheory_Beal_Mordell_piece820`, `OAI.NumberTheory.Beal.Mordell.piece820_q852`, `OAI_NumberTheory_Beal_Mordell_piece821`, `OAI.NumberTheory.Beal.Mordell.piece821_q852`, `OAI_NumberTheory_Beal_Mordell_piece822`, `OAI.NumberTheory.Beal.Mordell.piece822_q852`, `OAI_NumberTheory_Beal_Mordell_piece823`, `OAI.NumberTheory.Beal.Mordell.piece823_q852`, `OAI_NumberTheory_Beal_Mordell_piece824`, `OAI.NumberTheory.Beal.Mordell.piece824_q852`, `OAI_NumberTheory_Beal_Mordell_piece825`, `OAI.NumberTheory.Beal.Mordell.piece825_q852`, `OAI_NumberTheory_Beal_Mordell_piece826`, `OAI.NumberTheory.Beal.Mordell.piece826_q852`, `OAI_NumberTheory_Beal_Mordell_piece827`, `OAI.NumberTheory.Beal.Mordell.piece827_q852`, `OAI_NumberTheory_Beal_Mordell_piece828`, `OAI.NumberTheory.Beal.Mordell.piece828_q852`, `OAI_NumberTheory_Beal_Mordell_piece829`, `OAI.NumberTheory.Beal.Mordell.piece829_q852`, `OAI_NumberTheory_Beal_Mordell_piece830`, `OAI.NumberTheory.Beal.Mordell.piece830_q852`, `OAI.NumberTheory.Beal.Mordell.piece831_q852`, `OAI.NumberTheory.Beal.Mordell.piece832_q852`, `OAI.NumberTheory.Beal.Mordell.piece833_q852`, `OAI.NumberTheory.Beal.Mordell.piece834_q852`, `OAI.NumberTheory.Beal.Mordell.piece835_q852`, `OAI.NumberTheory.Beal.Mordell.piece836_q852`, `OAI.NumberTheory.Beal.Mordell.piece837_q852`, `OAI.NumberTheory.Beal.Mordell.piece838_q852`, `OAI_NumberTheory_Beal_Mordell_piece839`, `OAI.NumberTheory.Beal.Mordell.piece839_q852`, `OAI.NumberTheory.Beal.Mordell.piece83_q852`, `OAI.NumberTheory.Beal.Mordell.piece840_q852`, `OAI.NumberTheory.Beal.Mordell.piece842_q852`, `OAI_NumberTheory_Beal_Mordell_piece843`, `OAI.NumberTheory.Beal.Mordell.piece843_q852`, `OAI_NumberTheory_Beal_Mordell_piece844`, `OAI.NumberTheory.Beal.Mordell.piece844_q852`, `OAI_NumberTheory_Beal_Mordell_piece846`, `OAI.NumberTheory.Beal.Mordell.piece846_q852`, `OAI_NumberTheory_Beal_Mordell_piece847`, `OAI.NumberTheory.Beal.Mordell.piece847_q852`, `OAI_NumberTheory_Beal_Mordell_piece848`, `OAI.NumberTheory.Beal.Mordell.piece848_q852`, `OAI_NumberTheory_Beal_Mordell_piece849`, `OAI.NumberTheory.Beal.Mordell.piece849_q852`, `OAI_NumberTheory_Beal_Mordell_piece850`, `OAI.NumberTheory.Beal.Mordell.piece850_q852`, `OAI_NumberTheory_Beal_Mordell_piece851`, `OAI.NumberTheory.Beal.Mordell.piece851_q852`, `OAI.NumberTheory.Beal.Mordell.piece852_q852`, `OAI_NumberTheory_Beal_Mordell_piece853`, `OAI.NumberTheory.Beal.Mordell.piece853_q852`, `OAI_NumberTheory_Beal_Mordell_piece854`, `OAI.NumberTheory.Beal.Mordell.piece854_q852`, `OAI_NumberTheory_Beal_Mordell_piece855`, `OAI.NumberTheory.Beal.Mordell.piece855_q852`, `OAI_NumberTheory_Beal_Mordell_piece856`, `OAI.NumberTheory.Beal.Mordell.piece856_q852`, `OAI_NumberTheory_Beal_Mordell_piece857`, `OAI.NumberTheory.Beal.Mordell.piece857_q852`, `OAI_NumberTheory_Beal_Mordell_piece858`, `OAI.NumberTheory.Beal.Mordell.piece858_q852`, `OAI_NumberTheory_Beal_Mordell_piece859`, `OAI.NumberTheory.Beal.Mordell.piece859_q852`, `OAI_NumberTheory_Beal_Mordell_piece860`, `OAI.NumberTheory.Beal.Mordell.piece860_q852`, `OAI_NumberTheory_Beal_Mordell_piece861`, `OAI.NumberTheory.Beal.Mordell.piece861_q852`, `OAI_NumberTheory_Beal_Mordell_piece862`, `OAI.NumberTheory.Beal.Mordell.piece862_q852`, `OAI_NumberTheory_Beal_Mordell_piece863`, `OAI.NumberTheory.Beal.Mordell.piece863_q852`, `OAI_NumberTheory_Beal_Mordell_piece864`, `OAI.NumberTheory.Beal.Mordell.piece864_q852`, `OAI_NumberTheory_Beal_Mordell_piece87`, `OAI.NumberTheory.Beal.Mordell.piece870_q852`, `OAI.NumberTheory.Beal.Mordell.piece871_q852`, `OAI.NumberTheory.Beal.Mordell.piece872_q852`, `OAI.NumberTheory.Beal.Mordell.piece873_q852`, `OAI.NumberTheory.Beal.Mordell.piece874_q852`, `OAI.NumberTheory.Beal.Mordell.piece875_q852`, `OAI.NumberTheory.Beal.Mordell.piece877_q852`, `OAI_NumberTheory_Beal_Mordell_piece878`, `OAI.NumberTheory.Beal.Mordell.piece878_q852`, `OAI.NumberTheory.Beal.Mordell.piece879_q852`, `OAI.NumberTheory.Beal.Mordell.piece87_q852`, `OAI_NumberTheory_Beal_Mordell_piece880`, `OAI.NumberTheory.Beal.Mordell.piece880_q852`, `OAI.NumberTheory.Beal.Mordell.piece881_q852`, `OAI_NumberTheory_Beal_Mordell_piece882`, `OAI.NumberTheory.Beal.Mordell.piece882_q852`, `OAI_NumberTheory_Beal_Mordell_piece883`, `OAI.NumberTheory.Beal.Mordell.piece883_q852`, `OAI_NumberTheory_Beal_Mordell_piece884`, `OAI.NumberTheory.Beal.Mordell.piece884_q852`, `OAI.NumberTheory.Beal.Mordell.piece885_q852`, `OAI_NumberTheory_Beal_Mordell_piece886`, `OAI.NumberTheory.Beal.Mordell.piece886_q852`, `OAI_NumberTheory_Beal_Mordell_piece887`, `OAI.NumberTheory.Beal.Mordell.piece887_q852`, `OAI_NumberTheory_Beal_Mordell_piece888`, `OAI.NumberTheory.Beal.Mordell.piece888_q852`, `OAI.NumberTheory.Beal.Mordell.piece889_q852`, `OAI_NumberTheory_Beal_Mordell_piece890`, `OAI.NumberTheory.Beal.Mordell.piece890_q852`, `OAI_NumberTheory_Beal_Mordell_piece891`, `OAI.NumberTheory.Beal.Mordell.piece891_q852`, `OAI_NumberTheory_Beal_Mordell_piece892`, `OAI.NumberTheory.Beal.Mordell.piece892_q852`, `OAI_NumberTheory_Beal_Mordell_piece894`, `OAI.NumberTheory.Beal.Mordell.piece894_q852`, `OAI.NumberTheory.Beal.Mordell.piece896_q852`, `OAI_NumberTheory_Beal_Mordell_piece897`, `OAI.NumberTheory.Beal.Mordell.piece897_q852`, `OAI.NumberTheory.Beal.Mordell.piece898_q852`, `OAI_NumberTheory_Beal_Mordell_piece899`, `OAI.NumberTheory.Beal.Mordell.piece899_q852`, `OAI_NumberTheory_Beal_Mordell_piece90`, `OAI.NumberTheory.Beal.Mordell.piece900_q852`, `OAI_NumberTheory_Beal_Mordell_piece901`, `OAI.NumberTheory.Beal.Mordell.piece901_q852`, `OAI_NumberTheory_Beal_Mordell_piece902`, `OAI.NumberTheory.Beal.Mordell.piece902_q852`, `OAI.NumberTheory.Beal.Mordell.piece903_q852`, `OAI.NumberTheory.Beal.Mordell.piece905_q852`, `OAI.NumberTheory.Beal.Mordell.piece907_q852`, `OAI.NumberTheory.Beal.Mordell.piece908_q852`, `OAI.NumberTheory.Beal.Mordell.piece909_q852`, `OAI.NumberTheory.Beal.Mordell.piece90_q852`, `OAI_NumberTheory_Beal_Mordell_piece91`, `OAI.NumberTheory.Beal.Mordell.piece910_q852`, `OAI.NumberTheory.Beal.Mordell.piece912_q852`, `OAI.NumberTheory.Beal.Mordell.piece914_q852`, `OAI.NumberTheory.Beal.Mordell.piece91_q852`, `OAI_NumberTheory_Beal_Mordell_piece95`, `OAI.NumberTheory.Beal.Mordell.piece95_q852`, `OAI_NumberTheory_Beal_Mordell_piece96`, `OAI.NumberTheory.Beal.Mordell.piece96_q852`, `OAI_NumberTheory_Beal_Mordell_piece97`, `OAI.NumberTheory.Beal.Mordell.piece97_q852`, `OAI_NumberTheory_Beal_Mordell_piece98`, `OAI.NumberTheory.Beal.Mordell.piece98_q852`, `OAI_NumberTheory_Beal_Mordell_piece99`, `OAI.NumberTheory.Beal.Mordell.piece99_q852`, `OAI.NumberTheory.Beal.Mordell.piece9_q852`, `OAI_NumberTheory_Beal_Pair_exclude`, `OAI_NumberTheory_Transcendence_Arith_TransferLaws_assemblyStep`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_BoundCore_le_of_zeros`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_apply`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_comp`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq_const`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_optionMap`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_order_le`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_order_lt`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_some`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_add`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_comp`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_dense`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_mono`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_neg`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_optionElim`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sum`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sumElim`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_test_zero`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_comp`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_ite`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_neg`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_optionElim`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_prod_sign`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_Cargo_test`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_assemblyStep`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_mem_contents`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_prod_contents`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_total_contents` and `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Test_imp`; the proofs of `OAI.NumberTheory.Beal.Cyclic.Fiber.valid_three_q852`, `OAI.NumberTheory.Beal.Cyclic.degreeSix_of_global_q852`, `OAI.NumberTheory.Beal.Klein.Initial.candidateGoal_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.M_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.adj_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.cross_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.g3_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.h_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.mat_dot_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.mulVec_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.partials_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.q_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.vec_add_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.vec_scale_q852`, `OAI.NumberTheory.Beal.Klein.Mat.adj_mul_q852`, `OAI.NumberTheory.Beal.Klein.Mat.adj_mul_self_q852`, `OAI.NumberTheory.Beal.Klein.Mat.adj_scale_q852`, `OAI.NumberTheory.Beal.Klein.Mat.adj_transpose_q852`, `OAI.NumberTheory.Beal.Klein.Mat.det_mul_q852`, `OAI.NumberTheory.Beal.Klein.Mat.det_of_vol_q852`, `OAI.NumberTheory.Beal.Klein.Mat.det_scale_q852`, `OAI.NumberTheory.Beal.Klein.Mat.dot_mulVec_q852`, `OAI.NumberTheory.Beal.Klein.Mat.map_transpose_q852`, `OAI.NumberTheory.Beal.Klein.Mat.mulVec_cross_q852`, `OAI.NumberTheory.Beal.Klein.Mat.mul_adj_self_q852`, `OAI.NumberTheory.Beal.Klein.Mat.mul_scale_q852`, `OAI.NumberTheory.Beal.Klein.Mat.scale_mulVec_q852`, `OAI.NumberTheory.Beal.Klein.Mat.scale_mul_q852`, `OAI.NumberTheory.Beal.Klein.Mat.scale_scale_q852`, `OAI.NumberTheory.Beal.Klein.Mat.transpose_scale_q852`, `OAI.NumberTheory.Beal.Klein.Phys.hom_q852`, `OAI.NumberTheory.Beal.Klein.Vec.cross_scale_q852`, `OAI.NumberTheory.Beal.Klein.Vec.dot_scale_q852`, `OAI.NumberTheory.Beal.Klein.Vec.scale_cross_q852`, `OAI.NumberTheory.Beal.Klein.Vec.scale_dot_q852`, `OAI.NumberTheory.Beal.Klein.Vec.scale_scale_q852`, `OAI_NumberTheory_Beal_Mordell_Check_fast_eq`, `OAI_NumberTheory_Beal_Mordell_Chunk_all`, `OAI.NumberTheory.Beal.Mordell.Chunk.all_q852`, `OAI_NumberTheory_Beal_Mordell_Chunk_join`, `OAI.NumberTheory.Beal.Mordell.Chunk.join_q852`, `OAI_NumberTheory_Beal_NeutralSubstitution_prime_log_pos`, `OAI.NumberTheory.Beal.NeutralSubstitution.prime_log_pos_q852`, `OAI_NumberTheory_Transcendence_Arith_TransferLaws_assemblyStep`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_BoundCore_le_of_zeros`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_apply`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_comp`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq_const`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_optionMap`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_order_le`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_order_lt`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_some`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_add`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_comp`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_dense`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_mono`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_neg`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_optionElim`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sum`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sumElim`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_test_zero`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_comp`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_ite`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_neg`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_optionElim`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_prod_sign`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_mem_contents`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_prod_contents`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_total_contents` and `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Test_imp`.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory at commit d8a83e9

import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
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
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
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
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop

section
-- module Solutions.OAIQ852BL.Compat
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
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Regular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Set Filter Real
open scoped Topology

variable {F G : ℝ → ℝ} {x : ℝ}

/-- Regularity of a radial potential (as function of height at score 1). -/
structure Radial (F : ℝ → ℝ) : Prop where
  nonpos {x : ℝ} : x ≤ 0 → F x = 0
  convex : ConvexOn ℝ univ F
  diff : Differentiable ℝ F
  bound {x y : ℝ} : x ≤ y → deriv F (exp y) - deriv F (exp x) ≤ y - x

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open scoped Classical

/-- Trivial absolute value of a field. -/
def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_ResidueLabels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel
open Filter Polynomial

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

section

variable {m : ℕ}

/-- A test domain for capacity from a finite group. It decomposes as a list
of labels plus a small-noise coordinate. -/
structure Extn (R : Type) [AddCommGroup R] (m : ℕ) where
  X : Type
  [group : AddCommGroup X]
  [finite : Finite X]
  f : X →+ R
  Y : Type
  [finiteY : Finite Y]
  [nonemptyY : Nonempty Y]
  equiv : Fin m × Y ≃ X
  noise : Y → R

attribute [instance] Extn.group Extn.finite Extn.finiteY Extn.nonemptyY

instance instNonemptyExtnOfNeZeroNat (R : Type) [AddCommGroup R] [NeZero m] : Nonempty (Extn R m) :=
  ⟨{ X := Fin m
     f := 0
     Y := Unit
     equiv := Equiv.prodPUnit _
     noise := fun _ => 0 }⟩

end
end OAI.NumberTheory.Beal.LocalModel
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

/-- Intersect an initial set of bits with masks supplied by `f`. -/
def sift {α : Type} (f : α → Nat) : List α → Nat → Nat :=
  List.rec
    (fun m => m)
    (fun q _ next m =>
      Bool.rec (next (m.land (f q))) 0 (m.beq 0))

/-! ### Exact test -/

/-- Guess integer root (checked on use). -/
def bisect (i d : Nat) : Nat → Nat → Nat :=
  Nat.rec
    (fun a => a)
    (fun b next a =>
      let m := a.add (Nat.shiftLeft 1 b)
      next (Bool.rec a m ((m.pow i).ble d)))

/-- Rule out a point individually. -/
def reject (i j Z : Nat) (y : Int) : Bool :=
  let d := ((Z : Int) - y^j).natAbs
  (y.natAbs == 0) || (d == 0) || (Nat.gcd Z y.natAbs != 1) ||
  let a := bisect i d 48 0
  (a^i < d && d < (a+1)^i)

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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Guess of an integer fourth root. First bit search for approximate size via powers
of 16, then monotone Newton iteration. Results always checked, so accuracy is irrelevant
to soundness. -/
def root : ℕ → ℕ :=
  (fun (n : Nat) ↦
  let cse_0 := Nat.add (Nat.add (nat_lit 0) (Nat.mul (nat_lit 128) (Nat.sub (nat_lit 1) (Nat.sub (Nat.pow (nat_lit 16) (Nat.add (nat_lit 0) (nat_lit 128))) n))));
  let cse_1 := Nat.add (cse_0 (Nat.mul (nat_lit 64) (Nat.sub (nat_lit 1) (Nat.sub (Nat.pow (nat_lit 16) (cse_0 (nat_lit 64))) n))));
  let cse_2 := Nat.add (cse_1 (Nat.mul (nat_lit 32) (Nat.sub (nat_lit 1) (Nat.sub (Nat.pow (nat_lit 16) (cse_1 (nat_lit 32))) n))));
  let cse_3 := Nat.add (cse_2 (Nat.mul (nat_lit 16) (Nat.sub (nat_lit 1) (Nat.sub (Nat.pow (nat_lit 16) (cse_2 (nat_lit 16))) n))));
  let cse_4 := Nat.add (cse_3 (Nat.mul (nat_lit 8) (Nat.sub (nat_lit 1) (Nat.sub (Nat.pow (nat_lit 16) (cse_3 (nat_lit 8))) n))));
  let cse_5 := Nat.add (cse_4 (Nat.mul (nat_lit 4) (Nat.sub (nat_lit 1) (Nat.sub (Nat.pow (nat_lit 16) (cse_4 (nat_lit 4))) n))));
  let cse_6 := Nat.add (cse_5 (Nat.mul (nat_lit 2) (Nat.sub (nat_lit 1) (Nat.sub (Nat.pow (nat_lit 16) (cse_5 (nat_lit 2))) n))));
  let cse_7 := Nat.pow (nat_lit 2) (Nat.add (cse_6 (Nat.mul (nat_lit 1) (Nat.sub (nat_lit 1) (Nat.sub (Nat.pow (nat_lit 16) (cse_6 (nat_lit 1))) n)))) (nat_lit 1));
  let cse_8 := Nat.sub cse_7 (Nat.div (Nat.sub (Nat.add cse_7 (nat_lit 3)) (Nat.div n (Nat.pow cse_7 (nat_lit 3)))) (nat_lit 4));
  let cse_9 := Nat.sub cse_8 (Nat.div (Nat.sub (Nat.add cse_8 (nat_lit 3)) (Nat.div n (Nat.pow cse_8 (nat_lit 3)))) (nat_lit 4));
  let cse_10 := Nat.sub cse_9 (Nat.div (Nat.sub (Nat.add cse_9 (nat_lit 3)) (Nat.div n (Nat.pow cse_9 (nat_lit 3)))) (nat_lit 4));
  let cse_11 := Nat.sub cse_10 (Nat.div (Nat.sub (Nat.add cse_10 (nat_lit 3)) (Nat.div n (Nat.pow cse_10 (nat_lit 3)))) (nat_lit 4));
  let cse_12 := Nat.sub cse_11 (Nat.div (Nat.sub (Nat.add cse_11 (nat_lit 3)) (Nat.div n (Nat.pow cse_11 (nat_lit 3)))) (nat_lit 4));
  let cse_13 := Nat.sub cse_12 (Nat.div (Nat.sub (Nat.add cse_12 (nat_lit 3)) (Nat.div n (Nat.pow cse_12 (nat_lit 3)))) (nat_lit 4));
  let cse_14 := Nat.sub cse_13 (Nat.div (Nat.sub (Nat.add cse_13 (nat_lit 3)) (Nat.div n (Nat.pow cse_13 (nat_lit 3)))) (nat_lit 4));
  let cse_15 := Nat.sub cse_14 (Nat.div (Nat.sub (Nat.add cse_14 (nat_lit 3)) (Nat.div n (Nat.pow cse_14 (nat_lit 3)))) (nat_lit 4));
  let cse_16 := Nat.sub cse_15 (Nat.div (Nat.sub (Nat.add cse_15 (nat_lit 3)) (Nat.div n (Nat.pow cse_15 (nat_lit 3)))) (nat_lit 4));
  Nat.sub cse_16 (Nat.div (Nat.sub (Nat.add cse_16 (nat_lit 3)) (Nat.div n (Nat.pow cse_16 (nat_lit 3)))) (nat_lit 4)))

/-! ## Final tests on recovered forms -/

/-! ## Reconstructing from chart data -/

/-! ## z = 0

Write b,c for slots 1 and 2. In this case we must have
1 ≤ b ≤ 300, y = -b², x = b³, |c| ≤ b and 4b ∣ 3c².
Use chart Y to recover the form.
-/

/-! ## z ≠ 0

For each Z₀ = |z|, sieve y' (equal to y if z < 0; -y otherwise) using
Z₀⁵ - y'³ = ±x². Since z ≠ 0, we can recover the form from chart Z and
b (slot 1) alone. Prune b using z*c = y+b² and the bound on |c|.
-/

end OAI.NumberTheory.Beal.Edwards.Search
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Eisenstein_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Eisenstein integers

Realized as `QuadraticAlgebra ℤ (-1) (-1)`, for elementary descents.
We supply a Euclidean domain structure (in particular PID, UFD)
and describe the units. Compare the Gaussian instance and the more general
number field PID results in Mathlib.
-/

section

namespace OAI.NumberTheory.Beal

/-- The Eisenstein integers in basis `1, ω` where `ω ^ 2 + ω + 1 = 0`. -/
abbrev Eisenstein := QuadraticAlgebra ℤ (-1) (-1)

namespace Eisenstein

open QuadraticAlgebra

variable {z : Eisenstein}

/-- The element `1 + 2ω`, squaring to `-3`. -/
def sqrtm3 : Eisenstein := ⟨1, 2⟩

theorem norm_nonneg (z : Eisenstein) : 0 ≤ z.norm := by
  rw [norm_def]
  nlinarith [sq_nonneg (z.re - z.im)]

theorem norm_pos (hz : z ≠ 0) : 0 < z.norm := by
  contrapose! hz
  rw [norm_def] at hz
  have h : z.re ^ 2 + z.im ^ 2 = 0 := by nlinarith [sq_nonneg (z.re - z.im)]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff] at h
  exact QuadraticAlgebra.ext h.1 h.2

theorem cast_norm (z : Eisenstein) : (z.norm : Eisenstein) = z * star z :=
  z.algebraMap_norm_eq_mul_star

/-- Coordinatewise floor division of `a * star b` by the norm of `b`. -/
def quo (a b : Eisenstein) : Eisenstein :=
  ⟨(a * star b).re / b.norm, (a * star b).im / b.norm⟩

theorem rem_lt (a b : Eisenstein) (hb : b ≠ 0) :
    (a - b * quo a b).norm < b.norm := by
  have hp := norm_pos hb
  apply lt_of_mul_lt_mul_right _ hp.le
  conv_lhs => rhs; rw [← norm_star b]
  rw [← map_mul]
  have hre : (a - b * quo a b) * star b =
      ⟨(a * star b).re % b.norm, (a * star b).im % b.norm⟩ := by
    rw [sub_mul, mul_right_comm, ← cast_norm]
    ext <;> simp [quo, Int.emod_def]
  rw [hre, norm_def]
  generalize a * star b = u
  change u.re % b.norm * _ + -1 * _ * _ - -1 * _ * _ < _
  have hl := Int.emod_nonneg u.re hp.ne'
  have hr := Int.emod_nonneg u.im hp.ne'
  have hlo := Int.emod_lt_of_pos u.re hp
  have hro := Int.emod_lt_of_pos u.im hp
  rcases le_total (u.re % b.norm) (u.im % b.norm) with h|h <;> nlinarith

instance instEuclideanDomain : EuclideanDomain Eisenstein where
  quotient := quo
  quotient_zero _ := by simp [quo]; rfl
  remainder a b := a - b * quo a b
  quotient_mul_add_remainder_eq _ _ := by abel
  r a b := a.norm.toNat < b.norm.toNat
  r_wellFounded := (measure _).wf
  remainder_lt a b hb := (Int.toNat_lt_toNat (norm_pos hb)).mpr (rem_lt a b hb)
  mul_left_not_lt a b hb := by
    rw [map_mul, not_lt]
    exact Int.toNat_le_toNat (by nlinarith [norm_nonneg a, norm_pos hb])

end Eisenstein
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Eisenstein_TwoCube
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Eisenstein
open QuadraticAlgebra

variable {x y z : ℤ} {n : ℕ}

structure SplitData (x y z : ℤ) (n e : ℕ)
    (s : ℤ) (β : Eisenstein) : Prop where
  e_le : e ≤ 1
  e_sum : e = 1 ↔ 3 ∣ x+y
  e_z : e = 1 ↔ 3 ∣ z
  sum_eq : x+y = 3^(e*(n-1))*s^n
  norm_eq : x^2 - x*y + y^2 = 3^e * β.norm^n
  z_eq : z = 3^e * s * β.norm
  s_pos : 0 < s
  norm_pos : 0 < β.norm
  coprime : IsCoprime β (star β)
  coprime_three : IsCoprime β.norm 3
  coprime_sum : IsCoprime β.norm (x+y)

end OAI.NumberTheory.Beal.Eisenstein
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Monomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Monomials
-/

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss

variable {ν A B : Type}

/-- Pairing of an exponent vector with weights or log radii. -/
def wt (d : ν →₀ ℕ) : (ν → ℝ) →ₗ[ℝ] ℝ where
  toFun w := d.sum fun j n => n * w j
  map_add' w z := by simp only [Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum, Finset.mul_sum,
      mul_left_comm c]

@[fun_prop] theorem continuous_wt (d : ν →₀ ℕ) : Continuous (wt d) := by
  change Continuous fun w : ν → ℝ => ∑ j ∈ d.support, (d j : ℝ) * w j
  fun_prop

def mon [CommMonoid A] (d : ν →₀ ℕ) (x : ν → A) : A :=
  d.prod fun j n => x j ^ n

open MvPolynomial

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mean_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal

/-- A mean on bounded functions. Only use positivity on bounded functions. -/
structure Mean (X : Type*) where
  toLinearMap : (X → ℝ) →ₗ[ℝ] ℝ
  const' (c : ℝ) : toLinearMap (fun _ => c) = c
  nonneg' {f : X → ℝ} (h : ∀ x, 0 ≤ f x) {c : ℝ} (hc : ∀ x, f x ≤ c) : 0 ≤ toLinearMap f

namespace Mean

variable {X Y : Type*}

/-- Bounded function. -/
def Bdd (f : X → ℝ) : Prop := ∃ c : ℝ, ∀ x, |f x| ≤ c

namespace Bdd

lemma const (c : ℝ) : Bdd (fun _ : X => c) := ⟨|c|, fun _ => le_rfl⟩

lemma of_interval {f : X → ℝ} {a b : ℝ} (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) : Bdd f := by
  refine ⟨max b (-a), fun x => ?_⟩
  exact max_le_max (hb x) (neg_le_neg (ha x))

lemma add {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f + g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (ha x) (hb x))⟩

lemma neg {f : X → ℝ} (hf : Bdd f) : Bdd (-f) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun x => (abs_neg (f x)).le.trans (ha x)⟩

lemma sub {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma smul {f : X → ℝ} (hf : Bdd f) (c : ℝ) : Bdd (c • f) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨|c| * a, fun x => (abs_mul c (f x)).le.trans
    (mul_le_mul_of_nonneg_left (ha x) (abs_nonneg c))⟩

end Bdd

instance instFunLikeForallReal : FunLike (Mean X) (X → ℝ) ℝ where
  coe m := m.toLinearMap
  coe_injective := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
    congr
    ext f
    exact congrFun h f

instance instLinearMapClassRealForall : LinearMapClass (Mean X) ℝ (X → ℝ) ℝ where
  map_add m := m.toLinearMap.map_add'
  map_smulₛₗ m := m.toLinearMap.map_smul'

variable (m : Mean X)

@[simp] lemma const (c : ℝ) : m (fun _ => c) = c := m.const' c

lemma nonneg {f : X → ℝ} (hf : Bdd f) (h : ∀ x, 0 ≤ f x) : 0 ≤ m f := by
  obtain ⟨a, ha⟩ := hf
  exact m.nonneg' h fun x => (le_abs_self (f x)).trans (ha x)

lemma mono {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) (h : ∀ x, f x ≤ g x) : m f ≤ m g := by
  rw [← sub_nonneg, ← map_sub]
  exact m.nonneg (hg.sub hf) fun x => sub_nonneg.mpr (h x)

/-- Pushforward. -/
def map (g : X → Y) : Mean Y where
  toLinearMap := {
    toFun := fun f => m (f ∘ g)
    map_add' := fun f h => map_add m (f ∘ g) (h ∘ g)
    map_smul' := fun c f => map_smul m c (f ∘ g)
  }
  const' := m.const'
  nonneg' h _ hc := m.nonneg' (fun x => h (g x)) (fun x => hc (g x))

@[simp] lemma map_apply (g : X → Y) (f : Y → ℝ) : m.map g f = m (f ∘ g) := rfl

/-- Evaluation mean. -/
def pure (x : X) : Mean X where
  toLinearMap := {
    toFun := fun f => f x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  const' := fun _ => rfl
  nonneg' h _ _ := h x

@[simp] lemma pure_apply (x : X) (f : X → ℝ) : pure x f = f x := rfl

/-! Helper forms of linearity for rewriting expressions under binders. -/

lemma add (f g : X → ℝ) : m (fun x => f x + g x) = m f + m g := map_add m f g
lemma mul (a : ℝ) (f : X → ℝ) : m (fun x => a * f x) = a * m f := map_smul m a f

end Mean
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_System
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Gauss

open Filter Topology

variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B]

/-- Ambient field with many generic variables indexed by value and label. -/
structure Arena (A B : Type) [Field A] [Field B] where
  emb : A →+* B
  var : ℝ → ℕ → B

namespace Arena
variable (a : Arena A B)

def scale (g : ℝ) : Arena A B := ⟨a.emb, fun r => a.var (g*r)⟩

@[simp] theorem scale_emb (g : ℝ) : (a.scale g).emb = a.emb := rfl

/-- Choose distinct labels for a variable type. -/
def num (ν : Type) [Finite ν] : ν ↪ ℕ := ⟨_, (Countable.exists_injective_nat ν).choose_spec⟩

variable {ν : Type} [Finite ν]

def x (w : ν → ℝ) (j : ν) := a.var (w j) (num ν j)

def eval (w : ν → ℝ) : MvPolynomial ν A →+* B := MvPolynomial.eval₂Hom a.emb (a.x w)

@[simp] theorem eval_C (w : ν → ℝ) (c : A) : a.eval w (MvPolynomial.C c) = a.emb c := by
  simp [eval]
@[simp] theorem eval_X (w : ν → ℝ) (j : ν) : a.eval w (MvPolynomial.X j) = a.x w j := by
  simp [eval]

end Arena

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Lift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {A B : Type} [Field A] [Field B]
variable {ν X : Type}

def coeff (P : X → MvPolynomial ν A) (d : ν →₀ ℕ) : X → A :=
  fun x => (P x).coeff d

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mean_Solve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mean

variable {X : Type*}

/-- A mean can satisfy any additive family of bounded-cost inequalities
which is weakly feasible one inequality at a time. -/
theorem solve (S : Set (X → ℝ))
    (hz : 0 ∈ S)
    (ha : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ x, h x ≤ f x + g x)
    (hw : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ x, 0 ≤ f x + ε)
    (hb : ∀ f ∈ S, Bdd f) :
    ∃ m : Mean X, ∀ f ∈ S, 0 ≤ m f := by
  obtain ⟨x, -⟩ := hw 0 hz 1 zero_lt_one
  let V : Submodule ℝ (X → ℝ) := {
    carrier := {f | Bdd f}
    zero_mem' := Bdd.const _
    add_mem' := Bdd.add
    smul_mem' := fun c _ h => Bdd.smul h c
  }
  let C : PointedCone ℝ V := {
    carrier := {g | ∃ d : ℝ, ∀ t : ℝ, 0 ≤ t → ∃ f ∈ S, ∀ y, f y ≤ t * g.val y + d}
    zero_mem' := ⟨0, fun _ _ => ⟨0, hz, by simp⟩⟩
    add_mem' := by
      rintro a b ⟨d,hd⟩ ⟨e,he⟩
      refine ⟨d+e, fun t ht => ?_⟩
      obtain ⟨f,hf,hfa⟩ := hd t ht
      obtain ⟨g,hg,hgb⟩ := he t ht
      obtain ⟨h,hh,hhh⟩ := ha f hf g hg
      refine ⟨h, hh, fun y => (hhh y).trans ?_⟩
      change _ ≤ t * (a.val y + b.val y) + _
      linarith only [hfa y, hgb y]
    smul_mem' := by
      rintro ⟨r,hr⟩ g ⟨d,hd⟩
      refine ⟨d, fun t ht => ?_⟩
      obtain ⟨f,hf,hfg⟩ := hd (t*r) (mul_nonneg ht hr)
      refine ⟨f,hf,fun y => ?_⟩
      change _ ≤ t * (r * g.val y) + _
      rw [← mul_assoc]
      exact hfg y
  }
  let p : V →ₗ.[ℝ] ℝ := {
    domain := {
      carrier := {g | ∀ y, g.val y = g.val x}
      zero_mem' := fun _ => rfl
      add_mem' := fun h1 h2 y => congrArg₂ (·+·) (h1 y) (h2 y)
      smul_mem' := fun c _ h y => congrArg (c * ·) (h y)
    }
    toFun := {
      toFun := fun g => g.val.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
  }
  have hp : ∀ g : p.domain, g.val ∈ C → 0 ≤ p g := by
    rintro ⟨g,hg⟩ ⟨d,hd⟩
    change 0 ≤ g.val x
    by_contra! h
    obtain ⟨t, ht⟩ := exists_nat_gt ((d+1) / (-g.val x))
    obtain ⟨f,hf,hfg⟩ := hd t (Nat.cast_nonneg _)
    obtain ⟨y,hy⟩ := hw f hf 1 zero_lt_one
    specialize hfg y
    rw [hg y] at hfg
    rw [div_lt_iff₀ (by simpa using h)] at ht
    linarith only [hy, ht, hfg]
  have hc : ∀ g : V, (∀ y, 0 ≤ g.val y) → g ∈ C := by
    intro g hg
    exact ⟨0, fun t ht => ⟨0,hz, fun y => add_nonneg (mul_nonneg ht (hg y)) le_rfl⟩⟩
  have hdense : ∀ g : V, ∃ z : p.domain, z.val + g ∈ C := by
    intro g
    obtain ⟨d,h⟩ := g.prop
    refine ⟨⟨⟨fun _ => d,Bdd.const d⟩,fun _ => rfl⟩,hc _ fun y => ?_⟩
    change 0 ≤ d + g.val y
    exact neg_le_iff_add_nonneg.mp <| (neg_le_abs (g.val y)).trans (h y)
  obtain ⟨L, hL, hC⟩ := riesz_extension C p hp hdense
  obtain ⟨M,hM⟩ := L.exists_extend
  have eM (g : V) : M g.val = L g := DFunLike.congr_fun hM g
  let m : Mean X := {
    toLinearMap := M
    const' := fun c => (eM _).trans (hL ⟨⟨fun _ => c,Bdd.const c⟩,fun _ => rfl⟩)
    nonneg' := fun hg _ hd => (hC _ (hc ⟨_, Bdd.of_interval hg hd⟩ hg)).trans (eM _).ge
  }
  refine ⟨m, fun f hf => ?_⟩
  refine (hC _ ?_).trans (eM ⟨f,hb f hf⟩).ge
  have pow (n : ℕ) : ∃ g ∈ S, ∀ y, g y ≤ n * f y := by
    induction n with
    | zero => exact ⟨0,hz,by simp⟩
    | succ n ih =>
      obtain ⟨g,hg,h⟩ := ih
      obtain ⟨g',hg',h'⟩ := ha g hg f hf
      refine ⟨g',hg',fun y => (h' y).trans ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add_left (h y) _
  obtain ⟨d, hd⟩ := hb f hf
  refine ⟨d, fun t ht => ?_⟩
  obtain ⟨g,hg,h⟩ := pow ⌊t⌋₊
  refine ⟨g,hg,fun y => (h y).trans ?_⟩
  have h₁ : (t-⌊t⌋₊) * (-f y) ≤ d :=
    (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hd y))
        (sub_nonneg.mpr (Nat.floor_le ht))).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans (hd y))
        (by linarith only [Nat.lt_floor_add_one t]))
  change _ ≤ t * f y + _
  linarith only [h₁]

end OAI.NumberTheory.Beal.Mean
end

section
-- module Solutions.OAIQ852BL.Beal_Mean_Regular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Regular means

We can arrange that means on compact spaces work like regular probabilities for
taking a descending limit of continuous functions. Used to do the monotone
convergence step with rear prices.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Mean
open Filter Topology
variable {X : Type*} [TopologicalSpace X]

@[expose] def Regular (m : Mean X) :=
  ∀ g : ℝ → X → ℝ, (∀ t, Continuous (g t)) → Antitone g →
    ∀ f : X → ℝ, Bdd f → (∀ x, Tendsto (fun t => g t x) atTop (𝓝 (f x))) →
    Tendsto (fun t => m (g t)) atTop (𝓝 (m f))

end OAI.NumberTheory.Beal.Mean
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Core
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
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {A B K : Type} [Field A] [Field B] [Field K] [NumberField K]

/-- ℓ¹ archimedean bound for an ordinary tensor. -/
def Arch {X : Type} [Fintype X] (i : K →+* A) (T : X → A)
    (M : (K →+* ℂ) → ℝ) :=
  ∀ σ : A →+* ℂ, ∑ x, ‖σ (T x)‖ ≤ Real.exp (M (σ.comp i))

open scoped BigOperators

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Arch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {A K ν X : Type} [Field A] [Field K]
    {i : K →+* A}

variable [Fintype X]

def anorm (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) :=
  ∑ x, ‖MvPolynomial.eval₂Hom σ z (P x)‖

/-- Archimedean hypothesis on a polynomial tensor. -/
def PolyArch (i : K →+* A) (P : X → MvPolynomial ν A)
    (r : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ) :=
  ∀ σ z, (∀ j, ‖z j‖ = Real.exp (r (σ.comp i) j)) →
    anorm σ z P ≤ Real.exp (M (σ.comp i))

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Integral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Polynomials with integral coefficients. -/

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open MvPolynomial

def intPoly (ν A : Type) [Field A] : Subring (MvPolynomial ν A) :=
  (map (integralClosure ℤ A).toSubring.subtype).range

variable {ν A : Type} [Field A]

theorem intPoly_C {x : A} (hx : IsIntegral ℤ x) :
    C x ∈ intPoly ν A :=
  ⟨C ⟨x,hx⟩, map_C _ _⟩

theorem intPoly_X (j : ν) : X j ∈ intPoly ν A :=
  ⟨X j, map_X _ _⟩

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Sign
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]

def signed {R : Type} [Neg R] (s : ν → Bool) (z : ν → R) : ν → R :=
  fun j => if s j then -z j else z j

variable [Fintype X] {J : Type} [Fintype J] {i : K →+* A}

def SignArch (i : K →+* A) (P : X → MvPolynomial ν A)
    (r : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ) (sign : J → ν → Bool) :=
  ∀ σ z, (∀ j, ‖z j‖ = Real.exp (r (σ.comp i) j)) →
    ∏ j, anorm σ (signed (sign j) z) P ≤ Real.exp (Fintype.card J * M (σ.comp i))

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_BatchArch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open scoped BigOperators

variable {A K ν X : Type}
  [Field A]
  [Field K]
  {i : K →+* A}
  {n : ℕ}
  {s : Finset (Fin n → X)}
  [Fintype X]
  [Nonempty X]

@[expose] def Typical (s : Finset (Fin n → X)) (ε : ℝ) :=
  ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
    ∑ j, f (w j) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X)

end OAI.NumberTheory.Beal.Gauss.Trial
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Generic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Set

variable {ν ι : Type}

variable {A : Type} [Field A] {I : Type}

structure Orthogonal (v : AbsoluteValue A ℝ) (u : Filter I)
    (x : I → ν → A) (w : ν → ℝ) : Prop where
  variable_lim (j : ν) : Tendsto (fun i => v (x i j)) u (𝓝 (Real.exp (w j)))
  mon_lim (d : ν →₀ ℕ) : Tendsto (fun i => v (mon d (x i))) u (𝓝 (Real.exp (wt d w)))
  dom (D : Finset (ν →₀ ℕ)) (a : D → A) (d : D)
      (c : ℝ) (hc : c < Real.exp (wt d w) * v (a d)) :
    ∀ᶠ i in u, c < v (∑ t, mon t.val (x i) * a t)

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_LocalModel_Construction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel

open Filter Polynomial
open scoped Classical

namespace Construction

theorem primitive {B : Type} [Field B] [CharZero B] {x : B}
    (hx : IsAlgebraic ℚ x) :
    ∃ f : ℤ[X], f.IsPrimitive ∧ aeval x f = 0 := by
  let := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨f, hn, he⟩ := hx.restrictScalars ℤ
  refine ⟨f.primPart, f.isPrimitive_primPart, ?_⟩
  rw [f.eq_C_content_mul_primPart, map_mul, aeval_C] at he
  exact (mul_eq_zero.mp he).resolve_left
    (Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hn))

theorem integral_of_primitive {R : Type} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hr : (p : R) = 0) {x : R} {f : ℤ[X]}
    (hf : f.IsPrimitive) (he : aeval x f = 0) :
    IsIntegral ℤ x := by
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) R := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  have hx : IsAlgebraic (ZMod p) x := by
    refine ⟨f.map (algebraMap ℤ (ZMod p)), ?_, by rw [aeval_map_algebraMap, he]⟩
    intro h
    refine (Nat.prime_iff_prime_int.mp hp).not_isUnit (hf _ ((C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_))
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using congrArg (fun g : (ZMod p)[X] => g.coeff i) h
  exact isIntegral_trans x hx.isIntegral

section

variable {B : Type}
  [Field B]
  (p : Nat.Primes)
variable {S : Subring B}

theorem finite_of_cover {R T : Type} [CommRing R] [CommRing T]
    [Algebra.FiniteType ℤ T] (f : T →+* R) (hf : Function.Surjective f)
    (hint : ∀ x, IsIntegral ℤ (f x))
    (n : ℕ) (hn : n ≠ 0) (hr : (n : R) = 0) : Finite R := by
  have hI : Algebra.IsIntegral ℤ R := by
    constructor
    intro x
    obtain ⟨y, rfl⟩ := hf x
    exact hint y
  have hF : Module.Finite ℤ R := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨hI, Algebra.FiniteType.of_surjective f.toIntAlgHom hf⟩
  let : NeZero n := ⟨hn⟩
  let : Algebra (ZMod n) R := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod n) R
  exact Module.finite_of_finite (ZMod n)

theorem finiteType_closure {s : Set B} (hs : s.Finite) :
    Algebra.FiniteType ℤ (Subring.closure s) :=
  (Subalgebra.fg_iff_finiteType _).mp
    (Subalgebra.fg_def.mpr ⟨s, hs, Algebra.adjoin_int s⟩)

end
end Construction

open Construction

end OAI.NumberTheory.Beal.LocalModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_Construction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Constructor for zoom laboratories. -/

section
noncomputable section
open NumberField Filter Topology
open scoped Classical

namespace OAI.NumberTheory.Beal.ScaledModel

variable {K : Type} [Field K] [NumberField K]
variable (κ : ℝ)
variable {B : Type} [Field B] [CharZero B]
variable (emb : K →+* B)

open RingOfIntegers

@[no_expose] def makeBase : Finset B :=
  Finset.univ.image fun i => emb (basis K i)

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_LocalModel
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
open Filter Topology

variable {K : Type} [Field K] [NumberField K]

namespace Gauss
variable {A : Type} [Field A] {i : K →+* A}

theorem closure_nonempty (k : Type) [Field k] [Algebra k A] [IsAlgClosed A] :
    Nonempty (AlgebraicClosure k →+* A) :=
  ⟨(IsAlgClosed.lift (R := k)).toRingHom⟩

end Gauss

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_BoundedProbes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Filter

namespace BProbe

variable {ι : Type}
  {u : Ultrafilter ι}
variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {κ : Type*} {s : Finset κ}

/-! ## Lattice -/

theorem through_sup {α β : Type*} [SemilatticeSup α] [OrderBot α]
    [SemilatticeSup β] [OrderBot β]
    (f : α → β) (h : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (hb : f ⊥ = ⊥)
    (s : Finset κ) (p : κ → α) :
    f (s.sup p) = s.sup (fun i => f (p i)) :=
  map_finset_sup (⟨⟨f, h⟩, hb⟩ : SupBotHom α β) s p

/-! ## Capacity -/

/-! ## Pull -/

/-! ## Ceilings -/

/-! ## Cooling down to the floor -/

end BProbe

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Prism
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

open NumberField

namespace OAI.NumberTheory.Beal.Jets

variable (p : Nat.Primes) (E : Type) [Field E] [NumberField E]

scoped instance instFactPrimeValNat_solutions : Fact (Nat.Prime p) := ⟨p.prop⟩

/-- Shift and branch labels. -/
abbrev Slot := ℕ × (E →+* ℂ_[p])

/-- `A_inf ⊗ 𝓞 E` arithmetic data for local jets. -/
structure Prism where
  /-- Coefficient ring. -/
  R : Type
  [ring : CommRing R]
  /-- Arithmetic constants. -/
  of : 𝓞 E →+* R
  /-- Evaluation at each Frobenius shift and branch. -/
  ev : Slot p E → R →+* ℂ_[p]
  ev_of (i) (x : 𝓞 E) : ev i (of x) = i.2 x
  norm_ev_le_one (i) (x : R) : ‖ev i x‖ ≤ 1
  /-- Submonoid of Teichmüller representatives. -/
  isTeich : R → Prop
  teich_zero : isTeich 0
  teich_one : isTeich 1
  teich_mul {x y} : isTeich x → isTeich y → isTeich (x * y)
  teich_ne {x} : isTeich x → x ≠ 0 → ∀ i, ev i x ≠ 0
  teich_consistent {x} (hx : isTeich x) (s n : ℕ) (σ τ) :
    ev (s+n, τ) x = (ev (s, σ) x) ^ (p.val ^ n)
  /-- Choice of Teichmüller lift for elements of the closed unit ball. -/
  teich : ℕ → ℂ_[p] → R
  isTeich_teich (s x) : isTeich (teich s x)
  ev_teich (s σ x) : ‖x‖ ≤ 1 → ev (s, σ) (teich s x) = x
  /-- Shifted Fontaine kernel generator; prime factored by `eta`. -/
  xi : ℕ → R
  xi_def (s) : xi s = p.val - teich s p.val
  eta : Slot p E → R
  xi_eq_prod (s) : xi s = ∏ σ, eta (s, σ)
  xi_regular (s) : xi s ∈ nonZeroDivisors _
  ker (i x) : ev i x = 0 ↔ eta i ∣ x
  ev_eta_ne {i j} : i ≠ j → ev i (eta j) ≠ 0
  /-- First-order error. -/
  D : ℂ_[p] → ℂ_[p]
  D_zero : D 0 = 0
  D_add (x y) : ‖D (x+y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  D_mul (x y) : ‖D (x*y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖
  /-- First-order comparison, cleared with a bracket killing denominators.
  The variable `x` can be a projective coordinate; `a,b` clear its arithmetic denominator. -/
  clear (i : Slot p E) (a b : 𝓞 E) (x z : ℂ_[p]) (hx : ‖x‖ ≤ 1)
      (hz : ‖z‖ ≤ 1) (h : ‖z * D x‖ ≤ 1)
      (he : i.2 b = i.2 a * x) :
    eta i ^ 2 ∣ teich i.1 z * of b -
      of a * (teich i.1 z * teich i.1 x + xi i.1 * teich i.1 (z * D x))
  /-- Discriminant ≤ squared product of contacts (in valuation notation). -/
  contact_discr [LinearOrder (E →+* ℂ_[p])] (s) :
    Real.log ‖(discr E : ℂ_[p])‖ ≥
      2 * ∑ σ, ∑ τ ∈ Finset.univ.filter (· < σ), Real.log ‖ev (s, σ) (eta (s, τ))‖
  contact_unram (hu : ‖(discr E : ℂ_[p])‖ = 1)
      (s) {σ τ} (hne : σ ≠ τ) :
    ‖ev (s, σ) (eta (s, τ))‖ = 1
  contact_frob (hu : ‖(discr E : ℂ_[p])‖ = 1)
      (s) (σ τ : E →+* ℂ_[p])
      (hf : ∀ x : 𝓞 E, ‖τ x - σ x ^ p.val‖ < 1) :
    ‖ev (s + 1, τ) (eta (s, σ))‖ = ‖(p.val : ℂ_[p])‖

attribute [instance] Prism.ring

namespace Prism

variable {p E} (P : Prism p E)

/-- The normalized valuation at a given slot. Defined as 0 at the kernel by convention. -/
def w (i : Slot p E) (x : P.R) : ℝ := -Real.log ‖P.ev i x‖ / p.val ^ i.1

lemma w_nonneg (i : Slot p E) (x : P.R) : 0 ≤ P.w i x :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (P.norm_ev_le_one ..)))
    (by positivity)

@[simp] lemma w_one (i : Slot p E) : P.w i 1 = 0 := by
  simp [w]

lemma w_mul {i : Slot p E} {x y : P.R} (hx : P.ev i x ≠ 0) (hy : P.ev i y ≠ 0) :
    P.w i (x * y) = P.w i x + P.w i y := by
  unfold w
  rw [map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),
    neg_add, add_div]

@[simp] lemma w_pow (i : Slot p E) (x : P.R) (n : ℕ) :
    P.w i (x ^ n) = n * P.w i x := by
  unfold w
  rw [map_pow, norm_pow, Real.log_pow, ← mul_div_assoc, mul_neg]

lemma teich_w {x} (hx : P.isTeich x) (i j : Slot p E) :
    P.w i x = P.w j x := by
  obtain ⟨s,σ⟩ := i
  obtain ⟨n,τ⟩ := j
  unfold w
  dsimp
  rw [← zero_add s, ← zero_add n,
    P.teich_consistent hx _ _ σ, P.teich_consistent hx _ _ σ]
  simp
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  field_simp

lemma eta_dvd_xi (i : Slot p E) : P.eta i ∣ P.xi i.1 := by
  rw [P.xi_eq_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i.2)

@[simp] lemma ev_eta_self (i : Slot p E) : P.ev i (P.eta i) = 0 := (P.ker ..).mpr dvd_rfl

lemma teich_pow {x} (hx : P.isTeich x) (n : ℕ) : P.isTeich (x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using P.teich_one
  | succ n ih => rw [pow_succ]; exact P.teich_mul ih hx

lemma teich_prod {ι : Type*} (s : Finset ι) (x : ι → P.R) (h : ∀ i ∈ s, P.isTeich (x i)) :
    P.isTeich (∏ i ∈ s, x i) :=
  Finset.prod_induction x P.isTeich (fun _ _ => P.teich_mul) P.teich_one h

lemma w_prod {ι : Type*} (s : Finset ι) (x : ι → P.R) (i)
    (h : ∀ j ∈ s, P.ev i (x j) ≠ 0) :
    P.w i (∏ j ∈ s, x j) = ∑ j ∈ s, P.w i (x j) := by
  unfold w
  rw [map_prod, norm_prod, Real.log_prod (fun j hj => norm_ne_zero_iff.mpr (h j hj)),
    ← Finset.sum_neg_distrib, Finset.sum_div]

/-- Clear a scalar simultaneously modulo powers of any selected branch parameters,
at controlled cost equal to the sum of its valuations there (with multiplicities). -/
lemma common_teich {ι : Type*} (s : Finset ι) (f : ι → Slot p E) (n : ℕ) (c : P.R)
    (h : ∀ i ∈ s, P.ev (f i) c ≠ 0) :
    ∃ z b : P.R, P.isTeich z ∧ z ≠ 0 ∧
      (∀ j, P.w j z = n * ∑ i ∈ s, P.w (f i) c) ∧
      (∏ i ∈ s, P.eta (f i)) ^ n ∣ z - c * b := by
  let t (i : ι) := P.teich (f i).1 (P.ev (f i) c)
  have tt i : P.isTeich (t i) := P.isTeich_teich ..
  have et i : P.ev (f i) (t i) = P.ev (f i) c :=
    P.ev_teich _ (f i).2 _ (P.norm_ev_le_one ..)
  have nt j i (hi : i ∈ s) : P.ev j (t i) ≠ 0 := by
    apply P.teich_ne (tt i)
    intro h0
    exact h i hi ((et i).symm.trans (by rw [h0, map_zero]))
  obtain ⟨b, hb⟩ : c ∣ (∏ i ∈ s, t i) ^ n - (∏ i ∈ s, (t i - c)) ^ n := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd]
    simp [map_prod]
  refine ⟨(∏ i ∈ s, t i) ^ n, b, P.teich_pow (P.teich_prod s t (fun i _ => tt i)) _, ?_, ?_, ?_⟩
  · intro h0
    let i : Slot p E := (0, Classical.ofNonempty)
    have := congrArg (P.ev i) h0
    rw [map_pow, map_prod, map_zero] at this
    exact (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (nt i))) this
  · intro j
    rw [w_pow, P.w_prod s t j (nt j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.teich_w (tt i) j (f i)]
    simp [w, et]
  · rw [← hb, sub_sub_cancel]
    refine pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => ?_)) _
    rw [← P.ker, map_sub, et, sub_self]

open scoped Classical

/-- Product of all shifted branch parameters at that shift except one. -/
def coeta (i : Slot p E) : P.R := ∏ τ ∈ Finset.univ.erase i.2, P.eta (i.1, τ)

lemma coeta_mul (i) : P.coeta i * P.eta i = P.xi i.1 := by
  rw [mul_comm, P.xi_eq_prod]
  exact Finset.mul_prod_erase _ (fun τ => P.eta (i.1, τ)) (Finset.mem_univ i.2)

end Prism
end OAI.NumberTheory.Beal.Jets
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

lemma mul_me (ha : 0 < a) : MeasurableEmbedding (fun r => a * r) :=
  (continuous_const.mul continuous_id').measurableEmbedding
    (fun _ _ e => mul_left_cancel₀ ha.ne' e)

end OAI.NumberTheory.Beal.Profile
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
open ProbeCalculus Profile Filter NumberField

/-- A budget: how much energy (relative frequency × profile height),
how many shifts by p, and what precision (as a power of p). Divisibility
of this last integer simplifies an exact nilpotence argument. -/
structure Budget (p : Nat.Primes) where
  energy : ℝ
  pos : 0 < energy
  shifts : ℕ
  n : ℕ
  big : 4 ≤ n
  enough : ∃ d ≤ n, (p.val : ℝ) ^ shifts * energy ≤ d * Real.log p.val ∧
    p.val ^ d * d.factorial ∣ n

variable {p : Nat.Primes}

variable {ι : Type}

/-- A map inducing a ring hom on germs. -/
structure Coeff (u : Ultrafilter ι) (R : Type) (X : ι → Type)
    [CommRing R] [∀ i, CommRing (X i)] where
  rep : R → ∀ i, X i
  one : ∀ᶠ i in u, rep 1 i = 1
  add (a b) : ∀ᶠ i in u, rep (a+b) i = rep a i + rep b i
  mul (a b) : ∀ᶠ i in u, rep (a*b) i = rep a i * rep b i

variable {u : Ultrafilter ι}

/-- Multiplier action. -/
def Coeff.act {R : Type} {X : ι → Type} [CommRing R] [∀ i, CommRing (X i)]
    (C : Coeff u R X) (a : R) (i) : X i →+ X i :=
  .mulLeft (C.rep a i)

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Strip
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
variable {b : Budget p}
  {t r : ℝ}

theorem prime_gt (p : Nat.Primes) : (1 : ℝ) < p.val := by
  exact_mod_cast p.prop.one_lt

theorem log_prime_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (prime_gt _)

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Folding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

open Filter MeasureTheory Profile

variable {p : Nat.Primes}
  {m : ℕ}
  {r : ℝ}

/-- Frequency shift factor. -/
def factor (p : Nat.Primes) (m : ℕ) : ℝ := p.val ^ m

theorem factor_pos (p : Nat.Primes) (m : ℕ) : 0 < factor p m := by
  exact pow_pos (zero_lt_one.trans (prime_gt p)) _

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_FullRank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type}
  {u : Ultrafilter ι}
variable {p : Nat.Primes} {K : Type} [Field K]

/-! ## Reduction -/

/-! ## Teichmüller term -/

def threshold (p : Nat.Primes) (m : ℕ) : ℝ := Real.log p.val / p.val ^ m

theorem threshold_pos (p : Nat.Primes) (m : ℕ) : 0 < threshold p m :=
  div_pos (log_prime_pos p) (pow_pos (one_pos.trans (prime_gt p)) m)

@[simp] theorem threshold_zero (p : Nat.Primes) : threshold p 0 = Real.log p.val := by
  simp [threshold]

theorem threshold_le (p : Nat.Primes) (m : ℕ) : threshold p m ≤ Real.log p.val :=
  div_le_self (log_prime_pos p).le (one_le_pow₀ (prime_gt p).le)

variable [NumberField K]
  {b : Budget p}
  {P : Prism p K}

namespace Frame

variable (I)

variable {m : ℕ}

/-! ## Nilpotence -/

theorem dvd_choose {q d n i : ℕ} (hi : i ≤ d) (hd : d ≤ n)
    (h : q^d * d.factorial ∣ n) :
    q^i ∣ n.choose i := by
  cases i with
  | zero => simp
  | succ i =>
    rcases n with _|n
    · omega
    rw [← mul_dvd_mul_iff_right (Nat.succ_ne_zero i), ← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left
      ((mul_dvd_mul (pow_dvd_pow q hi) (Nat.dvd_factorial (by omega) hi)).trans h) _

/-! ## Full rank -/

/-! ## Each branch contributes -/

end Frame

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Test
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Beal.WindowPrice

variable {K : Type}
  [Field K]
  [NumberField K]
  {X Y : Type}

-- q852 port: named copy of Lean's auxiliary `marker._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.WindowPrice.Win.marker.q852aux_2 :
    @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) := by
  intros; first | exact inferInstance | exact le_rfl

end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Taper
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Filter NumberField
open ProbeCalculus.BProbe

open Profile

variable {K : Type} [Field K] [NumberField K]
variable {κ : ℝ}

namespace Taper

variable {H : ℝ}
  {N : ℕ}
variable (τ : Gal(K/ℚ)) {t u : ℝ}

abbrev Fits (H t u : ℝ) := 0 ≤ u ∧ u ≤ t ∧ t ≤ H

/-! ## Lowering precision -/

/-! ## Gate supply -/

/-! ## Joint capacities -/

end Taper

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Local_Basic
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

variable (p : ℕ) [Fact p.Prime]

/-! ### Field instances -/

section Padic

variable (K L M : Type*) [NormedField K] [NormedField L] [NormedField M]
  [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra ℚ_[p] M]

theorem norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

theorem norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one

end Padic

/-! ### Intermediate fields

To enable an inclusion of intermediate fields as a typeclass instance use
`letI := inclusionAlgebra h`. In the p-adic setting the tower over `ℚ_[p]` is automatic.
-/

variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]

/-! ### The valuation ring and its topology -/

@[simp] theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem norm_le_one (x : integers K) : ‖x‖ ≤ 1 := x.prop

theorem valuation_integers : Valuation.Integers (R := K) NormedField.valuation (integers K) :=
  Valuation.integer.integers _

theorem dvd_iff_norm_le {x y : integers K} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
  valuation_integers.dvd_iff_le

theorem mem_span_iff_norm_le {x y : integers K} : x ∈ Ideal.span {y} ↔ ‖x‖ ≤ ‖y‖ := by
  rw [Ideal.mem_span_singleton, dvd_iff_norm_le]

theorem isUnit_iff_norm {x : integers K} : IsUnit x ↔ ‖x‖ = 1 :=
  valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm

-- Prioritize over `Valued.integer.norm_coe_unit`, costly to try.
@[scoped simp high]
theorem norm_coe_unit (x : (integers K)ˣ) : ‖((x : integers K) : K)‖ = 1 :=
  isUnit_iff_norm.mp x.isUnit

theorem mem_maximalIdeal_iff_norm {x : integers K} :
    x ∈ maximalIdeal (integers K) ↔ ‖x‖ < 1 :=
  (not_congr isUnit_iff_norm).trans ⟨lt_of_le_of_ne (norm_le_one x), ne_of_lt⟩

variable (K) in
theorem coe_integers : (integers K : Set K) = Metric.closedBall 0 1 := by
  ext; simp

variable (K) in
theorem isClosed_integers : IsClosed (integers K : Set K) := by
  rw [coe_integers]
  exact Metric.isClosed_closedBall

instance instCompleteSpaceSubtypeMemValuationSubringIntegers [CompleteSpace K] : CompleteSpace (integers K) :=
  letI := isClosed_integers K
  IsClosed.completeSpace_coe

/-! ### Algebras on valuation rings -/

/-! ### The p-adic integers -/

section Padic

variable [NormedAlgebra ℚ_[p] K]

variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]

variable (K) in
theorem norm_p_integers_lt_one : ‖(p : integers K)‖ < 1 := norm_p_lt_one p K

variable (K) in
theorem p_mem_maximalIdeal : (p : integers K) ∈ maximalIdeal (integers K) :=
  mem_maximalIdeal_iff_norm.mpr (norm_p_integers_lt_one p K)

end Padic

/-! ### Functoriality -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_PrismLift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open NumberField

/-- Valuation ring of ℂ_[p], with membership defined using the norm. -/
abbrev OC (p : Nat.Primes) := OAI.NumberTheory.Transcendence.Arith.Local.integers ℂ_[p]

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

structure Prism.Lifts (P : Prism p K) : Prop where
  lift (m : ℕ) {A B : Type} [CommRing A] [CommRing B]
    (hp : (p.val : B) = 0) (c : OC p →+* B)
    (o : 𝓞 K →+* A) (f : WittVector p B →+* A) :
    ∃ φ : P.R →+* A, (∀ x, φ (P.of x) = o x) ∧
      ∀ x, P.isTeich x → ∃ z : OC p,
        φ x = f (WittVector.teichmuller p (c z)) ∧
        ∀ σ, P.ev (0, σ) x = (z : ℂ_[p]) ^ (p.val ^ m)

  hom_ext {A : Type} [CommRing A] (hp : IsNilpotent (p.val : A)) (f g : P.R →+* A)
    (ho : ∀ x, f (P.of x) = g (P.of x))
    (ht : ∀ x, P.isTeich x → f x = g x) :
    f = g

def Prisms (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ p : Nat.Primes, ∃ P : Prism p K, P.Lifts

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_FontaineBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

open OAI.NumberTheory.Transcendence.Arith.Local

/-- Base-prism data. -/
structure Fontaine (p : Nat.Primes) where
  A : Type
  [ring : CommRing A]
  [domain : IsDomain A]
  θ : A →+* ℂ_[p]
  norm_le (x) : ‖θ x‖ ≤ 1
  unit {x} : ‖θ x‖ = 1 → IsUnit x
  T : Submonoid A
  T_zero : 0 ∈ T
  T_dvd {x y} : x ∈ T → y ∈ T → ‖θ y‖ ≤ ‖θ x‖ → x ∣ y
  bracket : ℂ_[p] → A
  bracket_mem (x) : bracket x ∈ T
  bracket_spec {x} : ‖x‖ ≤ 1 → θ (bracket x) = x
  ker (x) : θ x = 0 → p.val - bracket p.val ∣ x
  frob (s : ℕ) : A ≃+* A
  frob_mem (s) {x} : x ∈ T → (frob s).symm x ∈ T
  frob_teich (s) {x} : x ∈ T → frob s x = x ^ (p.val ^ s)

  lift (m : ℕ) {B : Type} [CommRing B] (hp : (p.val : B) = 0) (c : OC p →+* B) :
    ∃ f : A →+* WittVector p B, ∀ x ∈ T, ∃ z : OC p,
      f x = WittVector.teichmuller p (c z) ∧ θ x = (z : ℂ_[p]) ^ (p.val ^ m)
  hom_ext {B : Type} [CommRing B] (hp : IsNilpotent (p.val : B)) (f g : A →+* B) :
    (∀ x ∈ T, f x = g x) → f = g

namespace Fontaine

attribute [instance] ring domain

variable {p : Nat.Primes} (F : Fontaine p)

lemma T_zero_of {x} (h : x ∈ F.T) (hx : F.θ x = 0) : x = 0 :=
  zero_dvd_iff.mp <| F.T_dvd F.T_zero h (by simp [hx])

@[simp] lemma bracket_zero : F.bracket 0 = 0 :=
  F.T_zero_of (F.bracket_mem _) (F.bracket_spec (by simp))

def atShift (s) := F.θ.comp (F.frob s).toRingHom

lemma atShift_apply (s x) : F.atShift s x = F.θ (F.frob s x) := rfl

lemma norm_atShift_le (s x) : ‖F.atShift s x‖ ≤ 1 := F.norm_le _

lemma unit_atShift {s x} (h : ‖F.atShift s x‖ = 1) : IsUnit x := by
  rw [atShift_apply] at h
  simpa using (F.unit h).map (F.frob s).symm

lemma atShift_T (s) {x} (hx : x ∈ F.T) : F.atShift s x = F.θ x ^ (p.val ^ s) := by
  rw [atShift_apply, F.frob_teich s hx, map_pow]

lemma atShift_T_ne (s) {x} (hx : x ∈ F.T) (hne : x ≠ 0) : F.atShift s x ≠ 0 := by
  rw [F.atShift_T s hx]
  exact pow_ne_zero _ (mt (F.T_zero_of hx) hne)

lemma atShift_add_T (s n) {x} (hx : x ∈ F.T) :
    F.atShift (s+n) x = F.atShift s x ^ (p.val ^ n) := by
  rw [F.atShift_T _ hx, F.atShift_T _ hx, pow_add, pow_mul]

def br (s) (x) := (F.frob s).symm (F.bracket x)

lemma br_mem (s x) : F.br s x ∈ F.T := F.frob_mem s (F.bracket_mem _)

@[simp] lemma frob_br (s x) : F.frob s (F.br s x) = F.bracket x :=
  (F.frob s).apply_symm_apply _

lemma br_spec (s) {x} (hx : ‖x‖ ≤ 1) : F.atShift s (F.br s x) = x := by
  rw [atShift_apply, frob_br, F.bracket_spec hx]

lemma br_succ (s) {x} (hx : ‖x‖ ≤ 1) : F.atShift (s+1) (F.br s x) = x ^ p.val := by
  rw [F.atShift_add_T _ _ (F.br_mem ..), F.br_spec _ hx, pow_one]

def param := p.val - F.bracket p.val

@[simp] lemma θ_param : F.θ F.param = 0 := by
  rw [param, map_sub, map_natCast, F.bracket_spec (norm_p_lt_one _ _).le, sub_self]

def ξ (s) := p.val - F.br s p.val

@[simp] lemma frob_ξ (s) : F.frob s (F.ξ s) = F.param := by simp [ξ, param]

@[simp] lemma atShift_ξ (s) : F.atShift s (F.ξ s) = 0 := by simp [atShift_apply]

lemma dvd_of_atShift {s x} (hx : F.atShift s x = 0) : F.ξ s ∣ x := by
  have h : F.param ∣ F.frob s x := F.ker _ hx
  rw [← F.frob_ξ s] at h
  simpa only [RingEquiv.symm_apply_apply] using map_dvd (F.frob s).symm h

lemma norm_sub_of_lt {x y : ℂ_[p]} (h : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ := by
  have : ‖-y‖ < ‖x‖ := by simpa
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne',
    max_eq_left this.le]

lemma normP_pos (p : Nat.Primes) : 0 < ‖(p.val : ℂ_[p])‖ := by
  exact norm_pos_iff.mpr (by exact_mod_cast p.prop.ne_zero)

lemma normP_pow_lt {k} (hk : 1 < k) :
    ‖(p.val : ℂ_[p]) ^ k‖ < ‖(p.val : ℂ_[p])‖ := by
  simpa only [norm_pow, pow_one] using
    pow_lt_pow_right_of_lt_one₀ (normP_pos p) (norm_p_lt_one _ _) hk

lemma norm_succ_ξ (s) : ‖F.atShift (s+1) (F.ξ s)‖ = ‖(p.val : ℂ_[p])‖ := by
  rw [ξ, map_sub, map_natCast, F.br_succ _ (norm_p_lt_one _ _).le]
  exact norm_sub_of_lt (normP_pow_lt p.prop.one_lt)

lemma atShift_ξ_ne {s t} (hne : t ≠ s) : F.atShift t (F.ξ s) ≠ 0 := by
  rw [ξ, map_sub, map_natCast, sub_ne_zero, ne_comm]
  intro ht
  have hs := F.br_spec s (norm_p_lt_one p _).le
  have H {x} (hx : x ∈ F.T) {i j} (h : i < j)
      (hi : F.atShift i x = p.val) (hj : F.atShift j x = p.val) : False := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [F.atShift_add_T _ _ hx, hi] at hj
    exact (normP_pow_lt (one_lt_pow₀ p.prop.one_lt (by omega))).ne (congrArg norm hj)
  rcases hne.lt_or_gt with h|h
  · exact H (F.br_mem ..) h ht hs
  · exact H (F.br_mem ..) h hs ht

lemma ξ_ne (s) : F.ξ s ≠ 0 := fun h =>
  F.atShift_ξ_ne (Nat.succ_ne_self s) (by rw [h, map_zero])

lemma param_ne : F.param ≠ 0 := by
  rw [← F.frob_ξ 0]
  exact (map_ne_zero_iff _ (F.frob _).injective).mpr (F.ξ_ne _)

end Fontaine
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_Smooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Further lemmas on smoothness

* Generic smoothness in characteristic zero.
* Smoothness of morphisms with transitive symmetry.
* Preservation of reducedness.
-/

section

namespace OAI.NumberTheory.Transcendence

open Function

variable {R S : Type*} [CommRing R] [CommRing S]

section Generic

-- Also used privately in Shared.FieldDerivation.
theorem formallySmooth_charZero (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

end Generic

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_FontaineDual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open DualNumber TrivSqZeroExt

section

variable {K : Type} [Field K] [CharZero K] {S : Type} [CommRing S]

lemma dual_sq_zero (f : S →+* K) (u : S)
    (surj : Function.Surjective f)
    (ker : ∀ x, f x = 0 ↔ u ∣ x) (hu : u ≠ 0) (hsq : u^2 = 0) :
    ∃ g : S →+* K[ε], (∀ x, fst (g x) = f x) ∧ snd (g u) = -1 := by
  have := OAI.NumberTheory.Transcendence.formallySmooth_charZero ℚ K
  have : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  have : Algebra.FormallySmooth ℤ K := .comp ℤ ℚ K
  have nil : IsNilpotent (RingHom.ker f.toIntAlgHom) := by
    have : RingHom.ker f.toIntAlgHom = Ideal.span {u} := by
      ext x
      exact (ker x).trans Ideal.mem_span_singleton.symm
    exact ⟨2, by rw [this, Ideal.span_singleton_pow, hsq, Ideal.span_singleton_eq_bot.mpr rfl]; rfl⟩
  let a := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℤ K) f.toIntAlgHom surj nil
  have ha x : f (a x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ℤ K) f.toIntAlgHom surj nil x
  let b := DualNumber.lift ⟨(a,-u), by simpa [sq] using hsq, fun _ => Commute.all ..⟩
  have hb (x : K[ε]) : b x = a (fst x) + a (snd x) * -u := rfl
  have hf x : f (b x) = fst x := by simp [hb, ha, (ker _).mpr dvd_rfl]
  have lift x : u ∣ x - a (f x) := (ker _).mp (by simp [ha])
  have bij : Function.Bijective b := by
    constructor
    · refine (injective_iff_map_eq_zero b).mpr ?_
      intro x hx
      have h : fst x = 0 := by rw [← hf, hx, map_zero]
      refine TrivSqZeroExt.ext h ?_
      change snd x = 0
      by_contra hn
      rw [hb, h, map_zero, zero_add] at hx
      exact neg_ne_zero.mpr hu (((isUnit_iff_ne_zero.mpr hn).map a).mul_right_eq_zero.mp hx)
    · intro x
      obtain ⟨y,hy⟩ := lift x
      obtain ⟨z,hz⟩ := lift y
      refine ⟨⟨f x, -f y⟩, (hb _).trans ?_⟩
      change a (f x) + a (-f y) * -u = x
      rw [map_neg]
      linear_combination -hy - u * hz - z * hsq
  let e := AlgEquiv.ofBijective b bij
  refine ⟨e.symm.toRingEquiv.toRingHom, fun x => ?_, ?_⟩
  · exact (hf (e.symm x)).symm.trans (congrArg f (e.apply_symm_apply x))
  · have : e.symm u = ⟨0,-1⟩ := e.symm_apply_eq.mpr
      ((hb ⟨0,-1⟩).trans (show a 0 + a (-1) * -u = u from by simp)).symm
    exact congrArg snd this

lemma dual_surj [IsDomain S] (f : S →+* K) (u : S)
    (surj : Function.Surjective f)
    (ker : ∀ x, f x = 0 ↔ u ∣ x) (hu : u ≠ 0) :
    ∃ g : S →+* K[ε], (∀ x, fst (g x) = f x) ∧ snd (g u) = -1 := by
  have h0 := (ker _).mpr dvd_rfl
  let q := Ideal.Quotient.mk (Ideal.span {u^2})
  let f' := Ideal.Quotient.lift (Ideal.span {u^2}) f
    (by
      intro x hx
      exact (ker x).mpr ((dvd_pow_self _ two_ne_zero).trans (Ideal.mem_span_singleton.mp hx)))
  have hne : q u ≠ 0 := by
    intro h
    unfold q at h
    rw [Ideal.Quotient.eq_zero_iff_dvd] at h
    obtain ⟨x,hx⟩ := h
    have : 1 = u*x := mul_left_cancel₀ hu (by linear_combination hx)
    have := congrArg f this
    simp [h0] at this
  have hk y : f' y = 0 ↔ q u ∣ y := by
    constructor
    · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact fun h => map_dvd q ((ker x).mp h)
    · rintro ⟨z,rfl⟩
      rw [map_mul, show f' (q u) = 0 from h0, zero_mul]
  have hsq : q u ^ 2 = 0 := by
    unfold q
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd]
  obtain ⟨g,hg,hgu⟩ := dual_sq_zero f' (q u)
    (Ideal.Quotient.lift_surjective_of_surjective _ _ surj) hk hne hsq
  exact ⟨g.comp q, fun x => hg (q x), hgu⟩

end

variable {p : Nat.Primes} (F : Fontaine p)

lemma exists_dual :
    ∃ g : F.A →+* DualNumber ℂ_[p], (∀ x, fst (g x) = F.θ x) ∧ snd (g F.param) = -1 := by
  let P := RingHom.ker F.θ
  have : P.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime P
  let i := algebraMap F.A L
  have hu (y : P.primeCompl) : IsUnit (F.θ y) := isUnit_iff_ne_zero.mpr y.property
  let f : L →+* ℂ_[p] := IsLocalization.lift hu
  have hf x : f (i x) = F.θ x := IsLocalization.lift_eq hu x
  have surj : Function.Surjective f := by
    refine (IsLocalization.lift_surjective_iff hu).mpr (fun x => ?_)
    by_cases hx : ‖x‖ ≤ 1
    · exact ⟨(F.bracket x,1), by simp [F.bracket_spec hx]⟩
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    have he : F.θ (F.bracket x⁻¹) = x⁻¹ :=
      F.bracket_spec (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp hx).le)
    have : F.θ (F.bracket x⁻¹) ≠ 0 := he.symm ▸ inv_ne_zero hn
    exact ⟨(1, ⟨F.bracket x⁻¹, this⟩), by simp [he,hn]⟩
  have hk x : f x = 0 ↔ i F.param ∣ x := by
    have h : (RingHom.ker f).under F.A = Ideal.span {F.param} := by
      ext y
      rw [Ideal.mem_span_singleton]
      change f (i y) = 0 ↔ _
      rw [hf]
      refine ⟨F.ker y, ?_⟩
      rintro ⟨z,rfl⟩
      simp
    rw [← RingHom.mem_ker, ← IsLocalization.map_under P.primeCompl L (RingHom.ker f), h,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  have hinj : Function.Injective i := IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  obtain ⟨g,hg,hgu⟩ := dual_surj f _ surj hk ((map_ne_zero_iff _ hinj).mpr F.param_ne)
  exact ⟨g.comp i, fun x => (hg (i x)).trans (hf x), hgu⟩

def dual := F.exists_dual.choose

@[simp] lemma fst_dual x : fst (F.dual x) = F.θ x := F.exists_dual.choose_spec.1 x

@[simp] lemma snd_dual_param : snd (F.dual F.param) = -1 := F.exists_dual.choose_spec.2

/-- Teichmüller fractions, as a subset of the dual numbers. -/
def Fraction (x : DualNumber ℂ_[p]) : Prop :=
  ∃ a ∈ F.T, ∃ b ∈ F.T, F.θ b ≠ 0 ∧ x * F.dual b = F.dual a

lemma frac_mul {x y} (hx : F.Fraction x) (hy : F.Fraction y) : F.Fraction (x*y) := by
  obtain ⟨a,ha,b,hb,b0,he⟩ := hx
  obtain ⟨c,hc,d,hd,d0,he'⟩ := hy
  exact ⟨_, mul_mem ha hc, _, mul_mem hb hd, by rw [map_mul]; exact mul_ne_zero b0 d0,
    by rw [map_mul, mul_mul_mul_comm, he, he', map_mul]⟩

lemma frac_range {x} (hx : F.Fraction x) (h : ‖fst x‖ ≤ 1) : x ∈ F.dual.range := by
  obtain ⟨a,ha,b,hb,b0,he⟩ := hx
  have hn : ‖F.θ a‖ ≤ ‖F.θ b‖ := by
    rw [← F.fst_dual a, ← he, fst_mul, F.fst_dual, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  obtain ⟨c,rfl⟩ := F.T_dvd hb ha hn
  have hu : IsUnit (F.dual b) := by rwa [isUnit_iff_isUnit_fst, F.fst_dual, isUnit_iff_ne_zero]
  exact ⟨c, hu.mul_left_cancel (by rw [← map_mul, ← he, mul_comm])⟩

def jet (x : ℂ_[p]) : DualNumber ℂ_[p] :=
  if ‖x‖ ≤ 1 then F.dual (F.bracket x) else (F.dual (F.bracket x⁻¹))⁻¹

lemma jet_spec x : fst (F.jet x) = x ∧ F.Fraction (F.jet x) := by
  unfold jet
  split
  next h =>
    rw [F.fst_dual, F.bracket_spec h]
    exact ⟨rfl, _, F.bracket_mem x, _, F.T.one_mem, by simp, by simp⟩
  next h =>
    have hn : x ≠ 0 := by rintro rfl; simp at h
    have hs : F.θ (F.bracket x⁻¹) = x⁻¹ :=
      F.bracket_spec (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp h).le)
    rw [fst_inv, F.fst_dual, hs, inv_inv]
    have hne : F.θ (F.bracket x⁻¹) ≠ 0 := by rw [hs]; exact inv_ne_zero hn
    refine ⟨rfl, _, F.T.one_mem, _, F.bracket_mem _, hne, ?_⟩
    rw [map_one]
    exact TrivSqZeroExt.inv_mul_cancel (by rwa [F.fst_dual])

@[simp] lemma fst_jet x : fst (F.jet x) = x := (F.jet_spec x).1

def D (x : ℂ_[p]) := snd (F.jet x)

end Fontaine
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Local_Adic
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

section Adic

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

variable {I : Ideal (integers K)} {x : integers K}

theorem coe_span_eq_closedBall (x : integers K) :
    (Ideal.span {x} : Set (integers K)) = Metric.closedBall 0 ‖x‖ := by
  ext y
  rw [SetLike.mem_coe, mem_span_iff_norm_le, Metric.mem_closedBall, dist_zero_right]

theorem isOpen_ideal (hI : I ≠ ⊥) : IsOpen (I : Set (integers K)) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine I.toAddSubgroup.isOpen_of_mem_nhds
    (mem_of_superset (Metric.closedBall_mem_nhds 0 (norm_pos_iff.mpr hx0)) ?_)
  rw [← coe_span_eq_closedBall]
  exact (Ideal.span_singleton_le_iff_mem ..).mpr hx

theorem isAdic_of_le_span (hI : I ≠ ⊥) (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdic I := by
  refine isAdic_iff.mpr ⟨fun n => isOpen_ideal (pow_ne_zero n hI), fun s hs => ?_⟩
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hx
  refine ⟨n, Set.Subset.trans (Ideal.pow_right_mono h n) ?_⟩
  rw [Ideal.span_singleton_pow, coe_span_eq_closedBall, norm_pow]
  exact (Metric.closedBall_subset_closedBall hn.le).trans hs

variable [CompleteSpace K]

theorem isAdicComplete_of_le_span (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdicComplete I (integers K) := by
  obtain rfl | hI := eq_or_ne I ⊥
  · infer_instance
  · exact (isAdic_of_le_span hI hx h).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

theorem isAdicComplete_span (hx : ‖x‖ < 1) :
    IsAdicComplete (Ideal.span {x}) (integers K) :=
  isAdicComplete_of_le_span hx le_rfl

end Adic

variable (p : ℕ) [Fact p.Prime]

section Padic

variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

variable [CompleteSpace K]

instance instIsAdicCompleteSubtypeMemValuationSubringIntegersSpanSingletonSetCast : IsAdicComplete (Ideal.span {(p : integers K)}) (integers K) :=
  isAdicComplete_span (norm_p_integers_lt_one p K)

end Padic

/-! ### Integrality -/

/-! ### Residue and rank -/

/-! ### Discreteness and the unramified norm condition -/

/-! ### Root lifting -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_FontaineWitt
attribute [-simp] _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace WittBuild

open OAI.NumberTheory.Transcendence.Arith.Local

variable (p : Nat.Primes)

local instance instFactNotIsUnitSubtypePadicComplexValNatPrimeMemValuationSubringOCCast : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨p_mem_maximalIdeal _ _⟩

abbrev B := PreTilt (OC p) p
abbrev W := WittVector p (B p)

local instance instIsDomainB : IsDomain (B p) :=
  PreTilt.isDomain _ _ _ valuation_integers _

open Perfection

def seq : B p ≃* Perfection (OC p) p :=
  (quotientMulEquiv p (Ideal.span {(p.val : OC p)})).symm

variable {p}

lemma seq_zero (x : B p) :
    coeffMonoidHom _ _ 0 (seq p x) = x.untilt :=
  coeff_zero_symm_quotientMulEquiv _

lemma seq_dvd {x y : Perfection (OC p) p}
    (h : ‖coeffMonoidHom _ _ 0 y‖ ≤ ‖coeffMonoidHom _ _ 0 x‖) : x ∣ y := by
  let a i : ℂ_[p] := coeffMonoidHom (OC p) p i x
  let b i : ℂ_[p] := coeffMonoidHom (OC p) p i y
  have hi i : ‖b i‖ ≤ ‖a i‖ := by
    change ‖coeffMonoidHom _ _ i y‖ ≤ ‖coeffMonoidHom _ _ i x‖
    apply le_of_pow_le_pow_left₀ (pow_ne_zero i p.prop.ne_zero) (norm_nonneg _)
    rwa [← norm_pow, ← norm_pow, coeffMonoidHom_pow_p_pow_self, coeffMonoidHom_pow_p_pow_self]
  let z i : OC p := ⟨b i / a i, by
    change ‖_‖ ≤ 1
    rw [norm_div]
    exact div_le_one_of_le₀ (hi i) (norm_nonneg _)⟩
  have hz i : z (i+1) ^ p.val = z i := by
    apply Subtype.ext
    change (b (i+1) / a (i+1)) ^ p.val = b i / a i
    rw [div_pow]
    exact congrArg₂ (· / ·)
      (congrArg Subtype.val (coeffMonoidHom_pow_p' y i))
      (congrArg Subtype.val (coeffMonoidHom_pow_p' x i))
  refine ⟨⟨z,hz⟩, extMonoid fun i => Subtype.ext ?_⟩
  change b i = a i * (b i / a i)
  by_cases ha : a i = 0
  · have : b i = 0 := by simpa [ha] using hi i
    rw [this, ha, zero_mul]
  · rw [mul_div_cancel₀ _ ha]

lemma dvd_of_untilt {x y : B p} (h : ‖y.untilt‖ ≤ ‖x.untilt‖) : x ∣ y := by
  have h' : seq p x ∣ seq p y := seq_dvd (by rwa [seq_zero, seq_zero])
  simpa using map_dvd (seq p).symm h'

lemma surj_untilt (z : OC p) : ∃ x : B p, x.untilt = z := by
  have H (x : OC p) : ∃ y, y ^ p.val = x := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[p]) p.prop.pos
    exact ⟨⟨a, show ‖a‖ ≤ 1 from le_of_pow_le_pow_left₀ p.prop.ne_zero zero_le_one
      (by rw [one_pow, ← norm_pow, ha]; exact x.property)⟩, Subtype.ext ha⟩
  choose f hf using H
  let y : Perfection (OC p) p := ⟨fun i => f^[i] z, fun i => by
    dsimp only
    rw [Function.iterate_succ_apply', hf]⟩
  obtain ⟨x, hx⟩ := (seq p).surjective y
  exact ⟨x, by rw [← seq_zero, hx]; rfl⟩

lemma adic_dvd {R} [CommRing R] (c : R) [IsAdicComplete (Ideal.span {c}) R]
    (N : Ideal R) {x} (hx : x ∈ N)
    (h : ∀ y ∈ N, ∃ a, ∃ z ∈ N, y - a * x = c * z)
    (y) (hy : y ∈ N) : x ∣ y := by
  let f : R →ₗ[R] N := LinearMap.toSpanSingleton R N ⟨x, hx⟩
  have : IsHausdorff (Ideal.span {c}) N := by
    refine AdicCompletion.of_injective_iff.mp (fun a b hab => N.injective_subtype ?_)
    apply AdicCompletion.of_injective (Ideal.span {c})
    rw [← AdicCompletion.map_of, ← AdicCompletion.map_of, hab]
  have hs : Function.Surjective f := by
    apply surjective_of_mkQ_comp_surjective (I := Ideal.span {c})
    intro q
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨a, z, hz, he⟩ := h t t.property
    refine ⟨a, Eq.symm ((Submodule.Quotient.eq _ (y := f a)).mpr ?_)⟩
    rw [show t - f a = c • (⟨z, hz⟩ : N) from Subtype.ext he]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  obtain ⟨a, ha⟩ := hs ⟨y, hy⟩
  exact ⟨a, (show y = a * x from congrArg Subtype.val ha.symm).trans (mul_comm ..)⟩

open WittVector

def θ (p : Nat.Primes) : W p →+* ℂ_[p] :=
  (algebraMap (OC p) _).comp (fontaineTheta (OC p) p)

lemma norm_le (x : W p) : ‖θ p x‖ ≤ 1 :=
  (fontaineTheta (OC p) p x).property

lemma θ_t (x : B p) : θ p (WittVector.teichmuller p x) = x.untilt :=
  congrArg Subtype.val (fontaineTheta_teichmuller x)

lemma diff (x : W p) :
    ‖θ p x - ((constantCoeff x).untilt : ℂ_[p])‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  have h : (p.val : OC p) ∣ fontaineTheta (OC p) p x - (constantCoeff x).untilt := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, mk_fontaineTheta,
      PreTilt.mk_untilt_eq_coeff_zero, constantCoeff_apply, sub_self]
  exact dvd_iff_norm_le.mp h

lemma unit {x : W p} (hx : ‖θ p x‖ = 1) : IsUnit x := by
  have h : ‖(constantCoeff x).untilt‖ = 1 := by
    have hd := (diff x).trans_lt ((norm_p_lt_one _ _).trans_eq hx.symm)
    have := Fontaine.norm_sub_of_lt hd
    rw [sub_sub_cancel, hx] at this
    exact this
  have h₀ : IsUnit (constantCoeff x) := isUnit_iff_dvd_one.mpr
    (dvd_of_untilt (by rw [h, map_one]; exact (1 : OC p).property))
  exact (mkUnit (A := x) (a := h₀.unit) rfl).isUnit

lemma ker {u : B p} (hu : (u.untilt : ℂ_[p]) = p.val)
    (x : W p) (hx : θ p x = 0) :
    p.val - WittVector.teichmuller p u ∣ x := by
  let ξ : W p := p.val - WittVector.teichmuller p u
  have hξ : θ p ξ = 0 := by simp [ξ, θ_t, hu]
  refine adic_dvd (p.val : W p) (RingHom.ker (θ p)) hξ ?_ x hx
  intro y hy
  change θ p y = 0 at hy
  obtain ⟨a,ha⟩ : u ∣ constantCoeff y := by
    apply dvd_of_untilt
    have := diff y
    rw [hy, zero_sub, norm_neg, ← hu] at this
    exact this
  obtain ⟨z,hz⟩ : (p.val : W p) ∣ y - -(WittVector.teichmuller p a) * ξ := by
    rw [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker]
    unfold ξ
    rw [map_sub, map_mul, map_sub, map_neg, map_natCast, CharP.cast_eq_zero, ha]
    simp [mul_comm]
  refine ⟨_, z, ?_, hz⟩
  have := congrArg (θ p) hz.symm
  rw [map_mul, map_natCast, map_sub, hy, map_mul, hξ, mul_zero, sub_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (norm_ne_zero_iff.mp (Fontaine.normP_pos p).ne')

variable (p)

abbrev φ (s) := iterateFrobeniusEquiv (B p) p s

def Φ (s : ℕ) : W p ≃+* W p :=
  RingEquiv.ofBijective (WittVector.map (φ p s).toRingHom)
    ⟨map_injective _ (φ p s).injective, map_surjective _ (φ p s).surjective⟩

abbrev t : B p →* W p := WittVector.teichmuller p

lemma Φ_t (s) (x) : Φ p s (t p x) = t p (φ p s x) :=
  map_teichmuller p (φ p s).toRingHom x

lemma root (s) (x) : ((φ p s).symm x) ^ (p.val ^ s) = x := by
  exact (φ p s).apply_symm_apply x

def flat (x : ℂ_[p]) : B p :=
  if h : ‖x‖ ≤ 1 then (surj_untilt (p := p) ⟨x,h⟩).choose else 0

lemma lift (m : ℕ) {S : Type} [CommRing S] (hp : (p.val : S) = 0) (c : OC p →+* S) :
    ∃ f : W p →+* WittVector p S, ∀ x ∈ MonoidHom.mrange (t p), ∃ z : OC p,
      f x = WittVector.teichmuller p (c z) ∧ θ p x = (z : ℂ_[p]) ^ (p.val ^ m) := by
  have hc : Ideal.span {(p.val : OC p)} ≤ RingHom.ker c := by
    rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
  let g := Ideal.Quotient.lift _ c hc
  let j := (g.comp (PreTilt.coeff 0)).comp (φ p m).symm.toRingHom
  refine ⟨WittVector.map j, ?_⟩
  rintro _ ⟨x,rfl⟩
  let y := (φ p m).symm x
  refine ⟨y.untilt, (map_teichmuller p j x).trans (congrArg _ ?_), (θ_t x).trans ?_⟩
  · exact congrArg g (PreTilt.mk_untilt_eq_coeff_zero y).symm
  · exact congrArg Subtype.val (show x.untilt = y.untilt ^ (p.val ^ m) from
      (congrArg PreTilt.untilt (root p m x).symm).trans (map_pow _ y _))

end WittBuild

end OAI.NumberTheory.Beal.Jets
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Over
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

/-- Extension of coefficients by the ring of integers of K. -/
def Over := A ⊗[ℤ] 𝓞 K
deriving CommRing

namespace Over

variable {K A}

def l : A →+* Over K A := algebraMap A (A ⊗[ℤ] 𝓞 K)
def r : 𝓞 K →+* Over K A := Algebra.TensorProduct.includeRight.toRingHom

abbrev Ix (K : Type) [Field K] [NumberField K] := Fin (Module.finrank ℚ K)

def basis (K : Type) [Field K] [NumberField K] : Module.Basis (Ix K) ℤ (𝓞 K) :=
  (Module.finBasis ℤ (𝓞 K)).reindex (finCongr (RingOfIntegers.rank K))

def equiv : Over K A ≃+ (Ix K → A) :=
  ((basis K).baseChange A).equivFun.toAddEquiv

@[expose] def proj (i : Ix K) : Over K A →+ A :=
  (Pi.evalAddMonoidHom (fun _ => A) i).comp equiv.toAddMonoidHom

instance instFinite [Finite A] : Finite (Over K A) := Finite.of_equiv _ equiv.symm.toEquiv

lemma proj_r (i : Ix K) (z : 𝓞 K) :
    proj i (r z) = ((basis K).equivFun z i : A) := by
  change ((basis K).baseChange A).repr (1 ⊗ₜ[ℤ] z) i = _
  rw [Module.Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one]
  rfl

lemma proj_l_mul (i : Ix K) (a : A) (x : Over K A) :
    proj i (l a * x) = a * proj i x := by
  unfold Over at x
  change ((basis K).baseChange A).repr (algebraMap A _ a * x) i = _
  rw [← Algebra.smul_def, map_smul]
  rfl

lemma sum (x : Over K A) :
    ∑ i, l (proj i x) * r (basis K i) = x := by
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (((basis K).baseChange A).sum_repr x)
  rw [Module.Basis.baseChange_apply]
  exact (Algebra.smul_def (proj i x) ((1 : A) ⊗ₜ[ℤ] basis K i)).symm

lemma proj_mul_left (i : Ix K) (x y : Over K A) :
    proj i (x * y) = ∑ j, proj j y * proj i (x * r (basis K j)) := by
  conv_lhs => rw [← sum y, Finset.mul_sum, map_sum]
  simp_rw [mul_left_comm x, proj_l_mul]

section

omit [NumberField K]
variable {B : Type} [CommRing B] (f : A →+* B) (g : 𝓞 K →+* B)

/-- Lift a pair of ring homomorphisms. -/
def lift : Over K A →+* B :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom

lemma lift_tmul (x : A) (z : 𝓞 K) :
    lift f g (x ⊗ₜ[ℤ] z) = f x * g z :=
  Algebra.TensorProduct.lift_tmul ..

lemma lift_l (x : A) : lift f g (l x) = f x := by
  change lift f g (x ⊗ₜ[ℤ] 1) = _
  rw [lift_tmul, map_one, mul_one]

lemma lift_r (x : 𝓞 K) : lift f g (r x) = g x := by
  change lift f g (1 ⊗ₜ[ℤ] x) = _
  rw [lift_tmul, map_one, one_mul]

end

end Over
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_AffineSol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine points for varying embeddings

A point of Spec(A) in L above a fixed base map ι:R → L. It is helpful to
keep ι separate instead of making L an R-algebra when multiple embeddings
are in play. The topology, whenever L has one, is pointwise convergence.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {R S L M : Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]

structure Sol (ι : R →+* L) (A : Type*) [CommRing A] [Algebra R A] extends A →+* L where
  commutes' (r : R) : toRingHom (algebraMap R A r) = ι r

namespace Sol

variable {ι : R →+* L} {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

instance instFunLike : FunLike (Sol ι A) A L where
  coe x := x.toRingHom
  coe_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have : x = y := DFunLike.coe_injective h
    cases this
    rfl

instance instRingHomClass : RingHomClass (Sol ι A) A L where
  map_zero x := map_zero x.toRingHom
  map_one x := map_one x.toRingHom
  map_add x := map_add x.toRingHom
  map_mul x := map_mul x.toRingHom

@[simp] theorem commutes (x : Sol ι A) (r : R) : x (algebraMap R A r) = ι r := x.commutes' r

theorem map_smul (x : Sol ι A) (r : R) (a : A) : x (r • a) = ι r * x a := by
  rw [Algebra.smul_def, map_mul, commutes]

@[ext] theorem ext {x y : Sol ι A} (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h

@[simp] theorem coe_toRingHom (x : Sol ι A) : ⇑x.toRingHom = x := rfl

@[simp] theorem coe_mk (x : A →+* L) (hx) : ⇑(mk (ι := ι) x hx) = x := rfl

/-- Transport along a change of base map; keeps underlying function. -/
def ofEq (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') : Sol ι' A :=
  ⟨x.toRingHom, e ▸ x.commutes⟩

@[simp] theorem ofEq_apply (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') (a : A) :
    x.ofEq e a = x a := rfl

def equivAlgHom [Algebra R L] :
    Sol (algebraMap R L) A ≃ (A →ₐ[R] L) where
  toFun x := { x.toRingHom with commutes' := x.commutes }
  invFun f := ⟨f.toRingHom, f.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivAlgHom_apply [Algebra R L] (x : Sol (algebraMap R L) A) (a : A) :
    equivAlgHom x a = x a := rfl

@[simp] theorem equivAlgHom_symm_apply [Algebra R L] (x : A →ₐ[R] L) (a : A) :
    equivAlgHom.symm x a = x a := rfl

def map (x : Sol ι A) (σ : L →+* M) : Sol (σ.comp ι) A :=
  ⟨σ.comp x.toRingHom, fun r => congrArg σ (x.commutes r)⟩

@[simp] theorem map_apply (x : Sol ι A) (σ : L →+* M) (a : A) :
    x.map σ a = σ (x a) := rfl

def comp (x : Sol ι B) (f : A →ₐ[R] B) : Sol ι A :=
  ⟨x.toRingHom.comp f.toRingHom, fun r => by simp⟩

@[simp] theorem comp_apply (x : Sol ι B) (f : A →ₐ[R] B) (a : A) :
    x.comp f a = x (f a) := rfl

def restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) : Sol (ι.comp (algebraMap S R)) A :=
  ⟨x.toRingHom, fun s => by rw [IsScalarTower.algebraMap_apply S R A, x.commutes']; rfl⟩

@[simp] theorem restrictScalars_apply (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) (a : A) :
    x.restrictScalars S a = x a := rfl

section Topology
open Topology
variable [TopologicalSpace L]

instance instTopologicalSpace : TopologicalSpace (Sol ι A) := .induced (fun x => (x : A → L)) inferInstance

theorem isEmbedding : IsEmbedding fun x : Sol ι A => (x : A → L) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

@[fun_prop] theorem continuous_apply (a : A) : Continuous fun x : Sol ι A => x a :=
  (_root_.continuous_apply _).comp isEmbedding.continuous

theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → Sol ι A) :
    Continuous f ↔ ∀ a, Continuous fun x => f x a :=
  isEmbedding.continuous_iff.trans continuous_pi_iff

@[fun_prop] theorem continuous_comp (f : A →ₐ[R] B) :
    Continuous fun x : Sol ι B => x.comp f :=
  (continuous_iff _).mpr fun _ => continuous_apply _

end Topology

open TensorProduct

section Tensor

variable [Algebra R S] {σ : S →+* L}

def restrictTensor (x : Sol σ (S ⊗[R] A)) : Sol (σ.comp (algebraMap R S)) A :=
  (x.restrictScalars R).comp Algebra.TensorProduct.includeRight

@[simp] theorem restrictTensor_apply (x : Sol σ (S ⊗[R] A)) (a : A) :
    x.restrictTensor a = x (1 ⊗ₜ[R] a) := rfl

noncomputable def extendTensor (x : Sol (σ.comp (algebraMap R S)) A) : Sol σ (S ⊗[R] A) := by
  letI := σ.toAlgebra
  letI := (σ.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact equivAlgHom.symm <|
    Algebra.TensorProduct.lift (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..)

@[simp] theorem extendTensor_tmul (x : Sol (σ.comp (algebraMap R S)) A) (s : S) (a : A) :
    x.extendTensor (s ⊗ₜ[R] a) = σ s * x a := by
  let := σ.toAlgebra
  let := (σ.comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..) s a

noncomputable def tensorEquiv : Sol σ (S ⊗[R] A) ≃ Sol (σ.comp (algebraMap R S)) A where
  toFun := restrictTensor
  invFun := extendTensor
  left_inv x := by
    ext v
    induction v with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul s a =>
      rw [extendTensor_tmul, restrictTensor_apply, ← Sol.map_smul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  right_inv x := by ext; simp

end Tensor

end Sol
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Curves_Cover_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Punctured lines and finite covers

We routinely work with restriction and base change; to avoid confusion between
maps on rings and points we use lowercase `a` etc. for ring elements, `p` for points.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Polynomial

structure Line (k : Type) [Field k] where
  d : k[X]
  ne : d ≠ 0

variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

/-- Coordinate ring (`Localization.Away`, with a short type name and instances). -/
def R : Type := Localization.Away L.d

instance instCommRingR : CommRing L.R := inferInstanceAs (CommRing (Localization.Away L.d))
instance instAlgebraR : Algebra k L.R := inferInstanceAs (Algebra k (Localization.Away L.d))
instance instAlgebraPolynomialR : Algebra k[X] L.R := inferInstanceAs (Algebra k[X] (Localization.Away L.d))
instance instIsScalarTowerPolynomialR : IsScalarTower k k[X] L.R := inferInstanceAs (IsScalarTower k k[X] (Localization.Away L.d))
instance instAwayPolynomialDR : IsLocalization.Away L.d L.R :=
  inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))

theorem d_unit : IsUnit (algebraMap k[X] L.R L.d) :=
  IsLocalization.Away.algebraMap_isUnit L.d

def t : L.R := algebraMap k[X] L.R X

variable {M : Type*} [CommRing M] (ι : k →+* M)

/-- Evaluation at a point where the denominator doesn't vanish. -/
def eval (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : Sol ι L.R :=
  ⟨IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz, fun r => by
    erw [IsScalarTower.algebraMap_apply k k[X] L.R, IsLocalization.Away.lift_eq]
    simp⟩

@[simp] theorem eval_t (z : M) (hz) : L.eval ι z hz L.t = z := by
  change (IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz : L.R →+* M) (algebraMap _ _ X) = z
  erw [IsLocalization.Away.lift_eq]
  simp

variable {ι}

theorem sol_poly (p : Sol ι L.R) (f : k[X]) :
    p (algebraMap _ _ f) = f.eval₂ ι (p L.t) := by
  have h : p.toRingHom.comp (algebraMap k[X] L.R) = eval₂RingHom ι (p L.t) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp
    · simp [t]
  exact DFunLike.congr_fun h f

theorem sol_ext {p q : Sol ι L.R} (h : p L.t = q L.t) : p = q := by
  have H : p.toRingHom = q.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers L.d)
    apply DFunLike.ext
    intro f
    simp only [RingHom.coe_comp, Function.comp_apply, Sol.coe_toRingHom]
    rw [L.sol_poly, L.sol_poly, h]
  have := DFunLike.congr_fun H
  exact Sol.ext this

theorem eval_isUnit (p : Sol ι L.R) : IsUnit (L.d.eval₂ ι (p L.t)) := by
  rw [← L.sol_poly]
  exact L.d_unit.map p

end Line

/-- Finite étale cover (given by its affine coordinate ring) of a punctured line.
We keep the k[X]- and k-actions explicit, for convenience when restricting scalars. -/
structure Cover (L : Line k) where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra L.R carrier]
  [poly : Algebra k[X] carrier]
  [base : Algebra k carrier]
  [towerPoly : IsScalarTower k[X] L.R carrier]
  [tower : IsScalarTower k L.R carrier]
  [finite : Module.Finite L.R carrier]
  [etale : Algebra.Etale L.R carrier]

namespace Cover
variable {L : Line k}

attribute [instance] ring alg poly base towerPoly tower finite etale
instance instCoeSortType : CoeSort (Cover L) Type := ⟨carrier⟩

variable (A : Cover L)

def t : A := algebraMap L.R A L.t

variable {M : Type*} [CommRing M]

abbrev Pt (ι : k →+* M) := Sol ι A

def z {ι : k →+* M} (p : A.Pt ι) : M := p A.t

abbrev Fiber (ι : k →+* M) (z₀ : M) := {p : A.Pt ι // A.z p = z₀}

@[fun_prop] theorem continuous_z [TopologicalSpace M] (ι : k →+* M) :
    Continuous (A.z (ι := ι)) := Sol.continuous_apply _

variable {A} {B : Cover L}

/-- Map on points induced by an algebra hom. -/
def pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) : A.Pt ι :=
  p.comp (f.restrictScalars k)

@[simp] theorem pull_apply (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) (a : A) :
    pull f p a = p (f a) := rfl

@[simp] theorem z_pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) :
    A.z (pull f p) = B.z p := by simp [z, t]

@[fun_prop] theorem continuous_pull [TopologicalSpace M] (f : A →ₐ[L.R] B) (ι : k →+* M) :
    Continuous (pull f (ι := ι)) := Sol.continuous_comp _

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Curves_Cover_IsChange
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.eval_t
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar extension along an explicit ring hom

We give a convenient version of the universal property, as bijectivity
on solutions, with the base map as explicit data instead of an instance.
This makes composing, working with several maps at once (e.g. several
embeddings of number fields), and applying this universal property
particularly easy. We relate to the usual tensor product.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct Module

variable {R S T K A B C : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing K]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra S B] [Algebra T C]

def Sol.pre (σ : R →+* S) (f : A →+* B)
    (hf : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r))
    {g : S →+* K} (x : Sol g B) : Sol (g.comp σ) A :=
  ⟨x.toRingHom.comp f, fun r => by simp [hf]⟩

structure IsChange (σ : R →+* S) (f : A →+* B) : Prop where
  commutes (r : R) : f (algebraMap R A r) = algebraMap S B (σ r)
  bijective {K : Type} [CommRing K] (g : S →+* K) :
    Function.Bijective (Sol.pre σ f commutes (g := g))

namespace IsChange

variable {σ : R →+* S} {f : A →+* B} (h : IsChange σ f)

def sol (g : S →+* K) : Sol g B ≃ Sol (g.comp σ) A :=
  Equiv.ofBijective _ (h.bijective g)

@[simp] theorem sol_apply (g : S →+* K) (x : Sol g B) (a : A) :
    h.sol g x a = x (f a) := rfl

@[simp] theorem sol_symm_apply (g : S →+* K) (x : Sol (g.comp σ) A) (a : A) :
    (h.sol g).symm x (f a) = x a :=
  DFunLike.congr_fun ((h.sol g).apply_symm_apply x) a

def lift (g : S →+* K) (p : A →+* K) (hp : ∀ r, p (algebraMap R A r) = g (σ r)) : B →+* K :=
  ((h.sol g).symm ⟨p,hp⟩).toRingHom

@[simp] theorem lift_algebraMap (g : S →+* K) (p : A →+* K) (hp) (s : S) :
    h.lift g p hp (algebraMap S B s) = g s := Sol.commutes' _ _

@[simp] theorem lift_apply (g : S →+* K) (p : A →+* K) (hp) (a : A) :
    h.lift g p hp (f a) = p a := h.sol_symm_apply g ⟨p,hp⟩ _

section
include h

theorem sol_ext {g : S →+* K} {x y : Sol g B} (e : ∀ a, x (f a) = y (f a)) : x = y :=
  (h.sol g).injective <| Sol.ext e

theorem hom_ext {x y : B →+* K}
    (e₁ : ∀ s, x (algebraMap S B s) = y (algebraMap S B s))
    (e₂ : ∀ a, x (f a) = y (f a)) : x = y := by
  let g := y.comp (algebraMap S B)
  have : (⟨x,e₁⟩ : Sol g B) = ⟨y, fun _ => rfl⟩ := h.sol_ext e₂
  exact congrArg Sol.toRingHom this

theorem smul (r : R) (a : A) : f (r • a) = σ r • f a := by
  simp [Algebra.smul_def, h.commutes]

end

theorem comp {τ : S →+* T} {f' : B →+* C} (h' : IsChange τ f') (h : IsChange σ f) :
    IsChange (τ.comp σ) (f'.comp f) :=
  ⟨by simp [h.commutes, h'.commutes], fun g =>
    (h.bijective (g.comp τ)).comp (h'.bijective g)⟩

theorem ofEquiv {B' : Type} [CommRing B'] [Algebra R B'] (e : A ≃ₐ[R] B') :
    IsChange (RingHom.id R) e.toAlgHom.toRingHom := by
  refine ⟨e.commutes, fun g => ?_⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨(fun x => x.comp e.symm.toAlgHom), ?_, ?_⟩ <;>
    intro x <;> ext a <;> simp [Sol.pre]

section Vertical

variable {D E : Type} [CommRing D] [CommRing E]
  [Algebra A D] [Algebra R D] [Algebra B E] [Algebra S E]
  [IsScalarTower R A D] [IsScalarTower S B E]
  {p : D →+* E}

include h

theorem vertical (hp : IsChange f p) : IsChange σ p := by
  refine ⟨fun r => ?_, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply R A D, hp.commutes, h.commutes,
      IsScalarTower.algebraMap_apply S B E]
  · have e₁ : ∀ a, x (p a) = y (p a) := DFunLike.congr_fun e
    apply Sol.ext
    change ∀ a, x.toRingHom a = y.toRingHom a
    refine DFunLike.congr_fun (hp.hom_ext (x := x.toRingHom) (y := y.toRingHom) ?_ e₁)
    change ∀ b, (x.toRingHom.comp (algebraMap B E)) b = (y.toRingHom.comp (algebraMap B E)) b
    refine DFunLike.congr_fun
      (h.hom_ext (x := x.toRingHom.comp (algebraMap B E)) (y := y.toRingHom.comp (algebraMap B E)) ?_ ?_)
    · intro s
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, Sol.coe_toRingHom, Sol.commutes]
    · intro a
      simp only [RingHom.comp_apply, ← hp.commutes, Sol.coe_toRingHom, e₁]
  · let y := (h.sol g).symm (x.comp (IsScalarTower.toAlgHom R A D))
    have u (a : A) : x.toRingHom (algebraMap A D a) = y.toRingHom (f a) := by simp [y]
    refine ⟨⟨hp.lift y.toRingHom x.toRingHom u, fun s => ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    rw [IsScalarTower.algebraMap_apply S B E, hp.lift_algebraMap, y.commutes']

end Vertical

section Unique

variable {B' : Type} [CommRing B'] [Algebra S B'] {f' : A →+* B'} (h' : IsChange σ f')

def compareHom : B →ₐ[S] B' where
  __ := h.lift (algebraMap S B') f' h'.commutes
  commutes' _ := h.lift_algebraMap ..

@[simp] theorem compareHom_apply (a : A) : h.compareHom h' (f a) = f' a := h.lift_apply ..

theorem compareHom_inv :
    (h'.compareHom h).comp (h.compareHom h') = AlgHom.id S B := by
  suffices ((h'.compareHom h).comp (h.compareHom h')).toRingHom = RingHom.id B from
    DFunLike.ext _ _ fun b => by exact DFunLike.congr_fun this b
  apply h.hom_ext <;> simp

def compare : B ≃ₐ[S] B' :=
  AlgEquiv.ofAlgHom (h.compareHom h') (h'.compareHom h)
    (h'.compareHom_inv h) (h.compareHom_inv h')

@[simp] theorem compare_apply (a : A) : h.compare h' (f a) = f' a := h.compareHom_apply ..

@[simp] theorem compare_symm : (h.compare h').symm = h'.compare h := rfl

end Unique

section Tensor
variable [Algebra R S]

theorem tensor (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] :
    IsChange (algebraMap R S) (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom :=
  ⟨by intro; simp [← IsScalarTower.algebraMap_apply],
    fun _ => Sol.tensorEquiv.bijective⟩

variable (h : IsChange (algebraMap R S) f)

def tensorEquiv : S ⊗[R] A ≃ₐ[S] B :=
  (tensor R S A).compare h

@[simp] theorem tensorEquiv_tmul (s : S) (a : A) :
    h.tensorEquiv (s ⊗ₜ[R] a) = s • f a := by
  have : h.tensorEquiv (1 ⊗ₜ[R] a) = f a := (tensor R S A).compare_apply h a
  rw [← this, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem of_tensorEquiv (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = f a) :
    IsChange (algebraMap R S) f := by
  have : f = e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom :=
    DFunLike.ext _ _ fun a => (he a).symm
  rw [this]
  exact (ofEquiv e).comp (tensor R S A)

end Tensor

include h in
@[elab_as_elim] theorem induction {motive : B → Prop}
    (smul : ∀ s : S, ∀ a : A, motive (s • f a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (b : B) : motive b := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  obtain ⟨b,rfl⟩ := h.tensorEquiv.surjective b
  induction b with
  | zero => rw [map_zero]; simpa using smul 0 0
  | add _ _ ha hb => rw [map_add]; exact add _ _ ha hb
  | tmul => rw [h.tensorEquiv_tmul]; apply smul

section Basis
variable {ι : Type*}

def basis (b : Basis ι R A) : Basis ι S B := by
  letI := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  exact (b.baseChange S).map h'.tensorEquiv.toLinearEquiv

@[simp] theorem basis_apply (b : Basis ι R A) (i : ι) :
    h.basis b i = f (b i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_apply, Basis.baseChange_apply]
  exact (tensor R S A).compare_apply h' _

theorem basis_repr (b : Basis ι R A) (a : A) (i : ι) :
    (h.basis b).repr (f a) i = σ (b.repr a i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_repr, LinearEquiv.trans_apply]
  have : h'.tensorEquiv.toLinearEquiv.symm (f a) = 1 ⊗ₜ[R] a := by
    apply h'.tensorEquiv.toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((tensor R S A).compare_apply h' _).symm
  rw [this, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

theorem of_basis (b : Basis ι R A) (c : Basis ι S B)
    (comm : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r)) (hc : ∀ i, f (b i) = c i) :
    IsChange σ f := by
  let := σ.toAlgebra
  let u : S ⊗[R] A →ₐ[S] B :=
    { (tensor R S A).lift (algebraMap S B) f comm with
      commutes' := (tensor R S A).lift_algebraMap _ _ _ }
  have hu (a : A) : u (1 ⊗ₜ[R] a) = f a := (tensor R S A).lift_apply _ _ comm a
  have e : u.toLinearMap = ((b.baseChange S).equiv c (Equiv.refl _)).toLinearMap := by
    refine (b.baseChange S).ext fun i => ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Basis.baseChange_apply]
    exact (hu _).trans (hc _)
  have bij : Function.Bijective u := by
    change Function.Bijective u.toLinearMap
    rw [e]
    exact ((b.baseChange S).equiv c (Equiv.refl _)).bijective
  exact of_tensorEquiv (AlgEquiv.ofBijective u bij) hu

end Basis

def solHomeomorph [TopologicalSpace K] [IsTopologicalRing K] (g : S →+* K) :
    Sol g B ≃ₜ Sol (g.comp σ) A where
  toEquiv := h.sol g
  continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  continuous_invFun := by
    change Continuous (h.sol g).symm
    refine (Sol.continuous_iff _).mpr fun b => ?_
    induction b using h.induction with
    | smul =>
      simp only [Sol.map_smul, sol_symm_apply]
      exact continuous_const.mul (Sol.continuous_apply _)
    | add _ _ hx hy =>
      simp only [map_add]
      exact hx.add hy

end IsChange

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Curves_Cover_BaseChange
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Base change on covers

`A.map σ` is an explicit change of base. `Cover.Change σ A B` allows more
flexibility: specify a cartesian square between any covers of lines related
by the given homomorphism of ground fields. This keeps maps and compositions
available without having to transport along equalities of lines.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Polynomial Module TensorProduct

variable {k K E : Type} [Field k] [Field K] [Field E]
  {S : Type} [CommRing S]

namespace Line

@[ext] theorem ext {L M : Line k} (h : L.d = M.d) : L = M := by
  cases L; cases M; cases h; rfl

structure Change (σ : k →+* K) (L : Line k) (M : Line K) : Prop where
  d : M.d = L.d.map σ

variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}

namespace Change

variable (h : Change σ L M)
include h

theorem eval₂_d (g : K →+* S) (z : S) : M.d.eval₂ g z = L.d.eval₂ (g.comp σ) z := by
  rw [h.d, eval₂_map]

def sol : Sol ((algebraMap K M.R).comp σ) L.R :=
  L.eval _ M.t (by
    rw [← h.eval₂_d]
    exact M.eval_isUnit ⟨RingHom.id _, fun _ => rfl⟩)

def hom : L.R →+* M.R := h.sol.toRingHom

@[simp] theorem hom_t : h.hom L.t = M.t := L.eval_t ..

@[simp] theorem hom_base (a : k) : h.hom (algebraMap k L.R a) = algebraMap K M.R (σ a) :=
  h.sol.commutes _

@[simp] theorem hom_poly (p : k[X]) :
    h.hom (algebraMap k[X] L.R p) = algebraMap K[X] M.R (p.map σ) := by
  let y : Sol (algebraMap K M.R) M.R := ⟨RingHom.id _, fun _ => rfl⟩
  change h.sol _ = y (algebraMap K[X] M.R (p.map σ))
  rw [L.sol_poly, M.sol_poly, eval₂_map, show h.sol L.t = M.t from h.hom_t]
  rfl

theorem isChange : IsChange σ h.hom := by
  refine ⟨h.hom_base, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · apply M.sol_ext
    rw [← h.hom_t]
    exact DFunLike.congr_fun e L.t
  · refine ⟨M.eval g (x L.t) (by rw [h.eval₂_d]; exact L.eval_isUnit x), L.sol_ext ?_⟩
    simp [Sol.pre]

end Change

end Line

variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}

namespace Cover

structure Change (σ : k →+* K) (A : Cover L) (B : Cover M) extends A →+* B where
  line : Line.Change σ L M
  isChangeR : IsChange line.hom toRingHom

variable {A : Cover L} {B : Cover M} {C : Cover N}

namespace Change

instance instFunLikeCarrier : FunLike (Change σ A B) A B where
  coe e := e.toRingHom
  coe_injective := by
    rintro ⟨e,_⟩ ⟨f,_⟩ h
    have : e = f := DFunLike.coe_injective h
    cases this; rfl

@[ext] theorem ext {e f : Change σ A B} (h : ∀ a, e a = f a) : e = f :=
  DFunLike.ext _ _ h

variable (e : Change σ A B)

@[simp] theorem coe_toRingHom : ⇑e.toRingHom = e := rfl

theorem isChange : IsChange σ e.toRingHom := e.line.isChange.vertical e.isChangeR

@[simp] theorem map_L (r : L.R) :
    e (algebraMap L.R A r) = algebraMap M.R B (e.line.hom r) :=
  e.isChangeR.commutes r

@[simp] theorem map_t : e A.t = B.t := by simp [t]

@[simp] theorem map_base (r : k) : e (algebraMap k A r) = algebraMap K B (σ r) :=
  e.isChange.commutes r

@[simp] theorem map_poly (p : k[X]) :
    e (algebraMap k[X] A p) = algebraMap K[X] B (p.map σ) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, map_L, e.line.hom_poly,
    ← IsScalarTower.algebraMap_apply]

@[elab_as_elim]
theorem induction {motive : B → Prop}
    (smul : ∀ s : K, ∀ a : A, motive (s • e a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (b : B) : motive b :=
  e.isChange.induction smul add b

def pt (ι : K →+* S) : B.Pt ι ≃ A.Pt (ι.comp σ) := e.isChange.sol ι

@[simp] theorem pt_apply (ι : K →+* S) (p : B.Pt ι) (a : A) : e.pt ι p a = p (e a) := rfl

@[simp] theorem pt_symm_apply (ι : K →+* S) (p : A.Pt (ι.comp σ)) (a : A) :
    (e.pt ι).symm p (e a) = p a :=
  e.isChange.sol_symm_apply ι p a

@[simp] theorem z_pt (ι : K →+* S) (p : B.Pt ι) : A.z (e.pt ι p) = B.z p := by simp [z]

@[simp] theorem z_pt_symm (ι : K →+* S) (p : A.Pt (ι.comp σ)) :
    B.z ((e.pt ι).symm p) = A.z p := by
  rw [← e.z_pt, Equiv.apply_symm_apply]

def fiber (ι : K →+* S) (z : S) : B.Fiber ι z ≃ A.Fiber (ι.comp σ) z :=
  Equiv.subtypeEquiv (e.pt ι) (by simp)

@[simp] theorem fiber_apply (ι : K →+* S) (z : S) (p : B.Fiber ι z) :
    (e.fiber ι z p).val = e.pt ι p.val := rfl

@[simp] theorem fiber_symm_apply (ι : K →+* S) (z : S) (p : A.Fiber (ι.comp σ) z) :
    ((e.fiber ι z).symm p).val = (e.pt ι).symm p.val := rfl

section Homeomorph
variable [TopologicalSpace S] [IsTopologicalRing S] {ι : K →+* S} {ι₀ : k →+* S}

/-- Homeomorphism of points (on the nose also for compatible embeddings that
don't definitionally form a commuting triangle). -/
def homeo (h : ι.comp σ = ι₀) : B.Pt ι ≃ₜ A.Pt ι₀ :=
  (e.isChange.solHomeomorph ι).trans
    { toFun := fun p => p.ofEq h
      invFun := fun p => p.ofEq h.symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
      continuous_invFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _ }

@[simp] theorem homeo_apply (h : ι.comp σ = ι₀) (p : B.Pt ι) (a : A) :
    e.homeo h p a = p (e a) := rfl

@[simp] theorem homeo_symm_apply (h : ι.comp σ = ι₀) (p : A.Pt ι₀) (a : A) :
    (e.homeo h).symm p (e a) = p a :=
  DFunLike.congr_fun ((e.homeo h).apply_symm_apply p) _

end Homeomorph

end Change
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Curves_Cover_Splitting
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

namespace IsChange

variable {f : A →+* B} (h : IsChange σ f)

theorem leftMulMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R A) (a : A) :
    Algebra.leftMulMatrix (h.basis b) (f a) = (Algebra.leftMulMatrix b a).map σ := by
  ext i j
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, h.basis_apply, ← map_mul,
    h.basis_repr, Algebra.leftMulMatrix_eq_repr_mul]

include h
variable [Module.Free R A] [Module.Finite R A]

theorem trace (a : A) : σ (Algebra.trace R A a) = Algebra.trace S B (f a) := by
  classical
  let b := Free.chooseBasis R A
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace (h.basis b),
    h.leftMulMatrix]
  simp [Matrix.trace]

end IsChange

namespace Sol

variable {I J : Type}

def evalMap (x : I → Sol σ A) : A →+* (I → S) :=
  RingHom.pi fun i => (x i).toRingHom

@[simp] theorem evalMap_apply (x : I → Sol σ A) (a : A) (i : I) :
    evalMap x a i = x i a := rfl

/-- Evaluation induces an isomorphism after scalar extension. -/
def IsSplitting (x : I → Sol σ A) : Prop := IsChange σ (evalMap x)

namespace IsSplitting

variable {x : I → Sol σ A} (h : IsSplitting x)

theorem isChange (h : IsSplitting x) : IsChange σ (evalMap x) := h

def basis (b : Basis J R A) : Basis J S (I → S) := h.isChange.basis b

@[simp] theorem basis_apply (b : Basis J R A) (j : J) (i : I) :
    h.basis b j i = x i (b j) := by simp [basis]

theorem of_basis (b : Basis J R A) (c : Basis J S (I → S))
    (hc : ∀ j i, c j i = x i (b j)) : IsSplitting x :=
  IsChange.of_basis b c (by intro; ext; exact Sol.commutes ..) (fun j => funext fun i => (hc j i).symm)

include h in
theorem injective [Nontrivial S] : Function.Injective x := by
  classical
  intro i j hij
  have H (b : I → S) : b i = b j := by
    induction b using h.isChange.induction with
    | smul => simp [hij]
    | add _ _ h₁ h₂ => simp [h₁,h₂]
  by_contra hne
  simpa [hne] using H (Pi.single j 1)

variable [Fintype I]

theorem leftMulMatrix_pi [DecidableEq I] (a : I → S) :
    Algebra.leftMulMatrix (Pi.basisFun S I) a = Matrix.diagonal a := by
  ext
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp [Pi.single_apply, Matrix.diagonal_apply]

theorem iff_isUnit_det [DecidableEq I] (b : Basis I R A) :
    IsSplitting x ↔ IsUnit (Matrix.of fun i j => x i (b j)).det := by
  let v : I → I → S := fun j i => x i (b j)
  let c := Pi.basisFun S I
  have hv : Matrix.of (fun i j => x i (b j)) = c.toMatrix v := by
    ext; simp [c, Basis.toMatrix_apply, v]
  rw [hv]
  change IsSplitting x ↔ IsUnit (c.det v)
  constructor
  · intro h'
    have : v = h'.basis b := by ext; simp [v]
    rw [this]
    exact c.isUnit_det _
  · intro h'
    obtain ⟨hl, hs⟩ := c.is_basis_iff_det.mpr h'
    exact of_basis b (.mk hl hs.ge) (by simp [v])

variable [Module.Free R A] [Module.Finite R A]
include h

theorem trace (a : A) : σ (Algebra.trace R A a) = ∑ i, x i a := by
  classical
  rw [h.isChange.trace, Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.trace_diagonal]
  rfl

theorem card [Nontrivial S] : Fintype.card I = finrank R A := by
  have : Nontrivial R := σ.domain_nontrivial
  simpa using finrank_eq_card_basis (h.basis (Module.finBasis R A))

theorem map [Nontrivial S] {T : Type} [CommRing T] (g : S →+* T) :
    IsSplitting (fun i => (x i).map g) := by
  classical
  have : Nontrivial R := σ.domain_nontrivial
  let b := (Module.finBasis R A).reindex (Fintype.equivFinOfCardEq h.card).symm
  rw [iff_isUnit_det b]
  have u := ((iff_isUnit_det b).mp h).map g
  rw [RingHom.map_det] at u
  exact u

end IsSplitting

theorem linearIndependent (b : Basis J R A) :
    LinearIndependent K (fun x : Sol τ A => (fun j => x (b j))) := by
  let := τ.toAlgebra
  change LinearIndependent K (fun x : Sol (algebraMap R K) A => (fun j => x (b j)))
  let f : (A →ₗ[R] K) →ₗ[K] J → K := ⟨⟨fun u j => u (b j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hf : Function.Injective f := fun _ _ e => b.ext (congrFun e)
  exact ((linearIndependent_algHom_toLinearMap R A K).map' f
    (LinearMap.ker_eq_bot.mpr hf)).comp equivAlgHom equivAlgHom.injective

section Field
variable [Module.Free R A] [Module.Finite R A]

namespace IsSplitting

variable {x : I → Sol τ A} [Fintype I]

theorem of_injective (hi : Function.Injective x) (hc : Fintype.card I = finrank R A) :
    IsSplitting x := by
  classical
  have : Nontrivial R := τ.domain_nontrivial
  let b := (Module.finBasis R A).reindex (Fintype.equivFinOfCardEq hc).symm
  rw [iff_isUnit_det b, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact (linearIndependent b).comp x hi

end IsSplitting

open TensorProduct

end Field
end Sol

open scoped Matrix
variable {I J : Type}

theorem Sol.IsSplitting.discr [Fintype I] [DecidableEq I]
    [Module.Free R A] [Module.Finite R A]
    {x : I → Sol σ A} (h : Sol.IsSplitting x) (v : I → A) :
    σ (Algebra.discr R v) = (Matrix.of fun i j => x i (v j)).det ^ 2 := by
  rw [Algebra.discr_def, RingHom.map_det, sq]
  let M := Matrix.of fun i j => x i (v j)
  have : σ.mapMatrix (Algebra.traceMatrix R v) = Mᵀ * M := by
    ext i j
    change σ (Algebra.traceMatrix R v i j) = _
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h.trace, Matrix.mul_apply, M]
  rw [this, Matrix.det_mul, Matrix.det_transpose]

variable [Module.Free R A] [Module.Finite R A]

theorem IsChange.norm {f : A →+* B} (h : IsChange σ f) (a : A) :
    σ (Algebra.norm R a) = Algebra.norm S (f a) := by
  classical
  let b := Free.chooseBasis R A
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det (h.basis b),
    h.leftMulMatrix, RingHom.map_det]
  rfl

namespace Sol.IsSplitting

variable {x : I → Sol σ A} (h : Sol.IsSplitting x)
include h

theorem norm [Fintype I] (a : A) : σ (Algebra.norm R a) = ∏ i, x i a := by
  classical
  rw [h.isChange.norm, Algebra.norm_eq_matrix_det (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.det_diagonal]
  rfl

end Sol.IsSplitting
end OAI.NumberTheory.Transcendence

/-! ## Specialization to covers -/
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_PrismTensor
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain
attribute [-simp] _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open NumberField Module
open OAI.NumberTheory.Transcendence Arith

abbrev Branch (p : Nat.Primes) (K : Type) [Field K] := K →+* ℂ_[p]

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

/-! ## Arithmetic embeddings -/

omit [NumberField K] in
def restriction (σ : Branch p K) : 𝓞 K →+* ℂ_[p] :=
  σ.comp (algebraMap (𝓞 K) K)

lemma branch_ext {σ τ : Branch p K} (h : ∀ x : 𝓞 K, σ x = τ x) : σ = τ :=
  IsFractionRing.ringHom_ext (A := 𝓞 K) h

variable (p K) in
lemma branch_card : Fintype.card (Branch p K) = finrank ℤ (𝓞 K) := by
  rw [RingOfIntegers.rank]
  exact NumberField.Embeddings.card ..

variable (p K) in
def arithBasis : Basis (Branch p K) ℤ (𝓞 K) :=
  (Module.finBasis ℤ (𝓞 K)).reindex (Fintype.equivFinOfCardEq (branch_card p K)).symm

lemma branch_det [DecidableEq (Branch p K)] :
    (Matrix.of fun σ τ : Branch p K => σ (arithBasis p K τ)).det ^ 2 =
      (discr K : ℂ_[p]) := by
  let s (σ : Branch p K) : Sol (Int.castRingHom ℂ_[p]) (𝓞 K) :=
    ⟨restriction σ, fun x => by rw [eq_intCast (algebraMap ℤ (𝓞 K)) x, map_intCast]; rfl⟩
  have hs : Sol.IsSplitting s := .of_injective
    (fun _ _ h => branch_ext (fun x => congrArg (fun t => t x) h)) (branch_card ..)
  exact (hs.discr (arithBasis p K)).symm.trans (by rw [discr_eq_discr]; rfl)

/-! ## Tensor extension -/

open scoped TensorProduct

variable (F : Fontaine p)

section
omit [NumberField K]

variable (K) in
abbrev R := F.A ⊗[ℤ] 𝓞 K

variable (K) in
def incl := algebraMap F.A (F.R K)

variable (K) in
def const : 𝓞 K →+* F.R K :=
  Algebra.TensorProduct.includeRight.toRingHom

variable {S : Type} [CommRing S]

def pair (f : F.A →+* S) (g : 𝓞 K →+* S) : F.R K →+* S :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom

@[simp] lemma pair_incl (f : F.A →+* S) (g : 𝓞 K →+* S) (x) :
    F.pair f g (F.incl K x) = f x := by
  change f x * g 1 = _
  simp

@[simp] lemma pair_const (f : F.A →+* S) (g : 𝓞 K →+* S) (x) :
    F.pair f g (F.const K x) = g x := by
  change f 1 * g x = _
  simp

lemma pair_ext {f g : F.R K →+* S}
    (hi : ∀ x, f (F.incl K x) = g (F.incl K x))
    (hc : ∀ x, f (F.const K x) = g (F.const K x)) : f = g :=
  Algebra.TensorProduct.ringHom_ext (RingHom.ext hi) (RingHom.ext hc)

def ev (s : ℕ) (σ : Branch p K) : F.R K →+* ℂ_[p] :=
  F.pair (F.atShift s) (restriction σ)

@[simp] lemma ev_incl (s) (σ : Branch p K) (x) :
    F.ev s σ (F.incl K x) = F.atShift s x := F.pair_incl ..

@[simp] lemma ev_const (s) (σ : Branch p K) (x) :
    F.ev s σ (F.const K x) = σ x := F.pair_const ..

end

variable (K) in
def basis : Basis (Branch p K) F.A (F.R K) :=
  (arithBasis p K).baseChange F.A

lemma basis_apply (τ : Branch p K) :
    F.basis K τ = F.const K (arithBasis p K τ) :=
  Basis.baseChange_apply ..

omit [NumberField K] in
def point (s) (σ : Branch p K) : Sol (F.atShift s) (F.R K) :=
  ⟨F.ev s σ, F.ev_incl s σ⟩

variable (K) in
lemma split (s) : Sol.IsSplitting (F.point (K := K) s) := by
  refine .of_injective ?_ (finrank_eq_card_basis (F.basis K)).symm
  intro σ τ h
  apply branch_ext
  intro x
  rw [← F.ev_const s σ, ← F.ev_const s τ]
  exact congrArg (fun t => t (F.const K x)) h

lemma norm_prod_ev (s) (x : F.R K) :
    ∏ σ, ‖F.ev s σ x‖ = ‖F.atShift s (Algebra.norm F.A x)‖ := by
  rw [(F.split K s).norm, norm_prod]
  rfl

variable (K) in
def xi (s : ℕ) := F.incl K (F.ξ s)

omit [NumberField K] in
@[simp] lemma ev_xi (s) (σ : Branch p K) : F.ev s σ (F.xi K s) = 0 := by simp [xi]

omit [NumberField K] in
lemma norm_ev_xi_succ (s) (σ : Branch p K) :
    ‖F.ev (s+1) σ (F.xi K s)‖ = ‖(p.val : ℂ_[p])‖ := by
  rw [xi, ev_incl, F.norm_succ_ξ]

lemma xi_dvd (s) (x : F.R K) (h : ∀ σ, F.ev s σ x = 0) : F.xi K s ∣ x := by
  rw [← (F.basis K).sum_repr x]
  refine Finset.dvd_sum fun τ _ => ?_
  rw [Algebra.smul_def _ ((F.basis K) τ)]
  apply dvd_mul_of_dvd_left
  apply map_dvd (F.incl K)
  apply F.dvd_of_atShift
  rw [← (F.split K s).isChange.basis_repr,
    show Sol.evalMap (F.point s) x = 0 from funext h, map_zero]
  rfl

variable (K) in
lemma xi_regular (s) : F.xi K s ∈ nonZeroDivisors _ := by
  rw [mem_nonZeroDivisors_iff_left, xi, incl]
  intro x hx
  rw [← Algebra.smul_def, smul_eq_zero] at hx
  exact hx.resolve_left (F.ξ_ne _)

lemma unit_of_prod (s) (x : F.R K) (h : 1 ≤ ∏ σ, ‖F.ev s σ x‖) : IsUnit x := by
  rw [norm_prod_ev] at h
  have hu := F.unit_atShift ((F.norm_atShift_le ..).antisymm h)
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff] at hu
  obtain ⟨y, hy⟩ := hu.2 1
  exact isUnit_iff_dvd_one.mpr ⟨y, hy.symm⟩

lemma kernel_prod_bound {s} {σ : Branch p K} {x}
    (h : F.ev s σ x = 0) : ∏ τ, ‖F.ev (s+1) τ x‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  obtain ⟨z,hz⟩ : F.ξ s ∣ Algebra.norm F.A x := by
    apply F.dvd_of_atShift
    rw [(F.split K s).norm]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) h
  rw [norm_prod_ev, hz, map_mul, norm_mul, norm_succ_ξ]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_atShift_le ..)

/-- The specialization determinant is no larger than that of the integral basis. -/
lemma ev_det_bound [DecidableEq (Branch p K)] (s) (x : Branch p K → F.R K) :
    ‖(Matrix.of fun σ τ => F.ev s σ (x τ)).det‖ ^ 2 ≤ ‖(discr K : ℂ_[p])‖ := by
  let E := Matrix.of fun σ τ : Branch p K => σ (arithBasis p K τ)
  let M := Matrix.of fun σ τ => (F.basis K).repr (x τ) σ
  have h : (Matrix.of fun σ τ => F.ev s σ (x τ)) = E * (F.atShift s).mapMatrix M := by
    ext σ τ
    rw [Matrix.of_apply, Matrix.mul_apply, ← (F.basis K).sum_repr (x τ), map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def _ (F.basis K j)]
    change F.ev _ _ (F.incl K _ * _) = _
    rw [map_mul, ev_incl, basis_apply, ev_const, mul_comm]
    rfl
  have he : E.det ^ 2 = discr K := branch_det
  rw [h, Matrix.det_mul, ← RingHom.map_det, norm_mul, mul_pow, ← norm_pow E.det, he]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (F.norm_atShift_le ..))

end Fontaine
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_PrismSeparation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

def Match (σ τ : Branch p K) :=
  ∀ x : 𝓞 K, ‖τ x - σ x ^ p.val‖ < 1

lemma residue_trans {x y z : ℂ_[p]} (hx : ‖x-y‖ < 1) (hy : ‖z-y‖ < 1) :
    ‖x-z‖ < 1 := by
  rw [show x-z = _ from (sub_add_sub_cancel x y z).symm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
    (max_lt hx ((norm_sub_rev ..).trans_lt hy))

omit [NumberField K] in
lemma Match.overlap {σ τ υ : Branch p K} (ht : Match σ τ) (hu : Match σ υ)
    (x : 𝓞 K) : ‖τ x - υ x‖ < 1 :=
  residue_trans (ht x) (hu x)

end Fontaine
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_Padic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Beal.ScaledModel

variable {K : Type}
  [Field K]
  [NumberField K]

namespace CPLift

variable {p : ℕ} [Fact p.Prime] {F : Type}

section

variable {A B : Type} [Field A] [CharZero A] [Field B] [CharZero B]

lemma mem_range [IsAlgClosed A] (g : A →+* B) {x} (hx : IsAlgebraic ℚ x) :
    x ∈ g.range := by
  let := g.toAlgebra
  have h : x ∈ algebraicClosure A B := mem_algebraicClosure_iff.mpr (hx.tower_top A)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure A B),
    IntermediateField.mem_bot] at h
  exact h

lemma map_alg (g : A →+* B) [Algebra.IsAlgebraic ℚ A] (x : A) :
    IsAlgebraic ℚ (g x) :=
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom g.toRatAlgHom

lemma factor [IsAlgClosed A] (g : A →+* B) (f : K →+* B) :
    ∃ e : K →+* A, ∀ x, g (e x) = f x := by
  let f₁ := f.codRestrict g.range fun x => mem_range _ (map_alg f x)
  let h := RingEquiv.ofLeftInverse (Function.leftInverse_invFun g.injective)
  exact ⟨h.symm.toRingHom.comp f₁, fun x => congrArg Subtype.val
    (h.apply_symm_apply (f₁ x))⟩

end

section

open IsUltrametricDist

variable [NormedField F] [IsUltrametricDist F]

lemma add_error {r : ℝ} {x y x' y' z : F}
    (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hz : ‖x + y - z‖ ≤ r) :
    ‖z - (x' + y')‖ ≤ r := by
  rw [show z - (x' + y') = -(x + y - z) + ((x - x') + (y - y')) by abel]
  exact (norm_add_le_max ..).trans (max_le ((norm_neg _).le.trans hz) ((norm_add_le_max ..).trans (max_le hx hy)))

lemma mul_error {r : ℝ} {x y x' y' z : F}
    (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hz : ‖x * y - z‖ ≤ r) (hx' : ‖x'‖ ≤ 1) (hy' : ‖y‖ ≤ 1) :
    ‖z - x' * y'‖ ≤ r := by
  rw [show z - x' * y' = -(x * y - z) + ((x - x') * y + x' * (y - y')) by ring]
  refine (norm_add_le_max ..).trans (max_le ((norm_neg _).le.trans hz) ((norm_add_le_max ..).trans
    (max_le ?_ ?_)))
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy').trans hx
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx').trans hy

lemma approx {A : Type} [Field A] (g : A →+* F)
    (hg : DenseRange g) {ε : ℝ} (he : 0 < ε) (x : F) :
    ∃ y, ‖x - g y‖ ≤ ε ∧ ‖g y‖ = ‖x‖ ∧ (∀ z, x = g z → y = z) := by
  by_cases hx : x ∈ Set.range g
  · obtain ⟨y, rfl⟩ := hx
    exact ⟨y, by simpa using he.le, rfl, fun _ h => g.injective h⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; exact hx ⟨0, map_zero _⟩)
  obtain ⟨y, hy⟩ := hg.exists_dist_lt x (lt_min he hn)
  rw [dist_eq_norm, lt_min_iff] at hy
  refine ⟨y, hy.1.le, ?_, fun z e => (hx ⟨z,e.symm⟩).elim⟩
  have : ‖x‖ = ‖-g y‖ :=
    norm_eq_of_add_norm_lt_max (by rw [← sub_eq_add_neg]; exact hy.2.trans_le (le_max_left ..))
  simpa using this.symm

end

end CPLift

end OAI.NumberTheory.Beal.ScaledModel
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Tap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile Filter

variable {K : Type} [Field K] [NumberField K]
variable {κ : ℝ}
variable (hκ : 0 < κ)
variable {k s : ℕ}

variable {t : ℝ}

lemma cast_mod {R : Type} [CommRing R] {n : ℕ} (h : (n:R) = 0) (x : ℕ) :
    ((x % n : ℕ) : R) = x := by
  simpa [h] using congrArg (Nat.cast (R := R)) (Nat.mod_add_div x n)

end OAI.NumberTheory.Beal.Jets.Build
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_WittGerm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witt vectors of germs to germs of truncated Witt vectors

Simple infrastructure for local jet coefficient maps. We use dependent
ring families (the stage ring varies).
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open Filter

variable {ι : Type}
variable (u : Filter ι) (X : ι → Type) [∀ i, CommRing (X i)]

def germIdeal : Ideal (∀ i, X i) where
  carrier := {x | ∀ᶠ i in u, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    exact (hx.and hy).mono fun i hi => by simp [hi]
  smul_mem' := by
    intro c x hx
    exact hx.mono fun i hi => by simp [hi]

def GermRing : Type :=
  (∀ i, X i) ⧸ germIdeal u X
deriving CommRing

namespace GermRing

variable {X}

def mk : (∀ i, X i) →+* GermRing u X := Ideal.Quotient.mk _

lemma surj : Function.Surjective (mk u (X := X)) :=
  Ideal.Quotient.mk_surjective

variable {u}

lemma eq_zero {x : ∀ i, X i} :
    mk u x = 0 ↔ ∀ᶠ i in u, x i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma eq {x y : ∀ i, X i} :
    mk u x = mk u y ↔ ∀ᶠ i in u, x i = y i := by
  rw [← sub_eq_zero, ← map_sub, eq_zero]
  simp [sub_eq_zero]

variable {Y : ι → Type} [∀ i, CommRing (Y i)]

def map (f : ∀ i, X i →+* Y i) : GermRing u X →+* GermRing u Y :=
  Ideal.Quotient.lift _ ((mk u).comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom X i)))
    (fun _ hx => eq_zero.mpr (hx.mono fun i hi => (congrArg (f i) hi).trans (map_zero _)))

@[simp] lemma map_mk (f : ∀ i, X i →+* Y i) (x : ∀ i, X i) :
    map f (mk u x) = mk u (fun i => f i (x i)) := by
  rw [map]
  exact Ideal.Quotient.lift_mk ..

end GermRing
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Definitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# (3,4,7): formulas

Shared definitions. Many formulas use just the raw
operations of a ring so that we can use them both for mathematics and for efficient
checking algorithms.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein

/-- Potential counterexample, with the height bound. -/
structure Solution where
  u : ℤ
  v : ℤ
  z : ℤ
  eqn : u ^ 4 + v ^ 3 = z ^ 7
  u0 : u ≠ 0
  v0 : v ≠ 0
  z0 : z ≠ 0
  gcd : Int.gcd u v = 1
  ub : (u ^ 4).natAbs ≤ 2 ^ 240
  vb : (v ^ 3).natAbs ≤ 2 ^ 240
  zb : (z ^ 7).natAbs ≤ 2 ^ 240

/-- Vector with three coordinates. -/
@[ext] structure Vec (R : Type) where
  x : R
  y : R
  z : R

/-- Matrix (by columns). -/
@[ext] structure Mat (R : Type) where
  a : Vec R
  b : Vec R
  c : Vec R

/-- Quartic tensor, storing halves for diagonal entries. -/
@[ext] structure Form (R : Type) where
  xxxx : R
  xxxy : R
  xxxz : R
  xxyy : R
  xxyz : R
  xxzz : R
  xyyy : R
  xyyz : R
  xyzz : R
  xzzz : R
  yyyy : R
  yyyz : R
  yyzz : R
  yzzz : R
  zzzz : R

/-- Invariant data at one vector. -/
@[ext] structure InvData (R : Type) where
  q : R
  h : R
  t : R
  j : R
  deriving DecidableEq

variable {R S : Type}

namespace Vec

def map (f : R → S) (v : Vec R) : Vec S := ⟨f v.x, f v.y, f v.z⟩

/-- Map into other rings. -/
def cast [IntCast R] : Vec ℤ → Vec R := map (↑)

instance instZero [Zero R] : Zero (Vec R) := ⟨⟨0,0,0⟩⟩

instance instNeg [Neg R] : Neg (Vec R) := ⟨map (-·)⟩

instance instAdd [Add R] : Add (Vec R) := ⟨fun u v => ⟨u.x+v.x, u.y+v.y, u.z+v.z⟩⟩

instance instSub [Sub R] : Sub (Vec R) := ⟨fun u v => ⟨u.x-v.x, u.y-v.y, u.z-v.z⟩⟩

def scale [Mul R] (s : R) : Vec R → Vec R := map (s * ·)

def e1 [Zero R] [One R] : Vec R := ⟨1,0,0⟩
def e2 [Zero R] [One R] : Vec R := ⟨0,1,0⟩
def e3 [Zero R] [One R] : Vec R := ⟨0,0,1⟩

def dot [Add R] [Mul R] (u v : Vec R) := u.x*v.x + u.y*v.y + u.z*v.z

def cross [Sub R] [Mul R] (u v : Vec R) : Vec R :=
  ⟨u.y*v.z - u.z*v.y, u.z*v.x - u.x*v.z, u.x*v.y - u.y*v.x⟩

def sq [Add R] [Mul R] (v : Vec R) := v.dot v

end Vec

namespace Mat

def map (f : R → S) (m : Mat R) : Mat S :=
  ⟨m.a.map f, m.b.map f, m.c.map f⟩

def cast [IntCast R] : Mat ℤ → Mat R := map (↑)

def ofSymm (xx xy xz yy yz zz : R) : Mat R :=
  ⟨⟨xx,xy,xz⟩, ⟨xy,yy,yz⟩, ⟨xz,yz,zz⟩⟩

instance instOneOfZero [Zero R] [One R] : One (Mat R) := ⟨⟨.e1, .e2, .e3⟩⟩

instance instAdd [Add R] : Add (Mat R) :=
  ⟨fun u v => ⟨u.a+v.a, u.b+v.b, u.c+v.c⟩⟩

def transpose (m : Mat R) : Mat R :=
  ⟨⟨m.a.x,m.b.x,m.c.x⟩, ⟨m.a.y,m.b.y,m.c.y⟩, ⟨m.a.z,m.b.z,m.c.z⟩⟩

variable [Mul R]

def scale (s : R) : Mat R → Mat R := map (s * ·)

def adj [Sub R] (m : Mat R) : Mat R :=
  transpose ⟨m.b.cross m.c, m.c.cross m.a, m.a.cross m.b⟩

variable [Add R]

def det [Sub R] (m : Mat R) := m.a.dot (m.b.cross m.c)

def dot (u v : Mat R) := u.a.dot v.a + u.b.dot v.b + u.c.dot v.c

/-- Matrix times column vector. -/
def mulVec (m : Mat R) (x : Vec R) :=
  m.a.scale x.x + m.b.scale x.y + m.c.scale x.z

instance instMul : Mul (Mat R) :=
  ⟨fun m n => ⟨m.mulVec n.a, m.mulVec n.b, m.mulVec n.c⟩⟩

end Mat

namespace Form

def map (f : R → S) (A : Form R) : Form S :=
  ⟨f A.xxxx, f A.xxxy, f A.xxxz, f A.xxyy, f A.xxyz, f A.xxzz,
    f A.xyyy, f A.xyyz, f A.xyzz, f A.xzzz,
    f A.yyyy, f A.yyyz, f A.yyzz, f A.yzzz, f A.zzzz⟩

def cast [IntCast R] : Form ℤ → Form R := map (↑)

variable [Mul R]

def scale (s : R) : Form R → Form R := map (s * ·)

variable [Add R] [NatCast R]

/-- Half the diagonal evaluation. -/
def q (A : Form R) (v : Vec R) : R :=
  let x := v.x; let y := v.y; let z := v.z
  let b := 2 * (A.xxxy * y + A.xxxz * z)
  let c := 3 * ((A.xxyy * y + 2 * A.xxyz * z) * y + A.xxzz * z * z)
  let d := 2 * (((A.xyyy * y + 3 * A.xyyz * z) * y + 3 * A.xyzz * z * z)
    * y + A.xzzz * z * z * z)
  let e := (((A.yyyy * y + 2 * A.yyyz * z) * y + 3 * A.yyzz * z * z)
    * y + 2 * A.yzzz * z * z * z) * y + A.zzzz * z * z * z * z
  (((A.xxxx * x + b) * x + c) * x + d) * x + e

/-- Plug in one vector. -/
def partials (A : Form R) (v : Vec R) : Vec (Mat R) :=
  let lin := fun a b c => v.dot ⟨a,b,c⟩
  let xxx := lin (2 * A.xxxx) A.xxxy A.xxxz
  let xxy := lin A.xxxy A.xxyy A.xxyz
  let xxz := lin A.xxxz A.xxyz A.xxzz
  let xyy := lin A.xxyy A.xyyy A.xyyz
  let xyz := lin A.xxyz A.xyyz A.xyzz
  let xzz := lin A.xxzz A.xyzz A.xzzz

  let yyy := lin A.xyyy (2 * A.yyyy) A.yyyz
  let yyz := lin A.xyyz A.yyyz A.yyzz
  let yzz := lin A.xyzz A.yyzz A.yzzz
  let zzz := lin A.xzzz A.yzzz (2 * A.zzzz)
  ⟨.ofSymm xxx xxy xxz xyy xyz xzz,
   .ofSymm xxy xyy xyz yyy yyz yzz,
   .ofSymm xxz xyz xzz yyz yzz zzz⟩

/-- Plug in two vectors. -/
def pair (A : Form R) (v w : Vec R) : Mat R :=
  let d := A.partials v
  d.x.scale w.x + d.y.scale w.y + d.z.scale w.z

def eval (A : Form R) (u v w x : Vec R) : R :=
  ((A.pair u v).mulVec w).dot x

def pull (A : Form R) (m : Mat R) : Form R :=
  let e := A.eval
  let x := m.a; let y := m.b; let z := m.c
  ⟨A.q x, e x x x y, e x x x z, e x x y y, e x x y z, e x x z z,
    e x y y y, e x y y z, e x y z z, e x z z z,
    A.q y, e y y y z, e y y z z, e y z z z, A.q z⟩

def M (A : Form R) (v : Vec R) : Mat R := A.pair v v

variable [Neg R] [Sub R]

/-- Volume² times h. -/
def h (A : Form R) (v : Vec R) : R := -(A.M v).det

/-- Three times volume² times g. -/
def g3 (A : Form R) (v : Vec R) : Vec R :=
  let s := (A.M v).adj.transpose
  (A.partials v).map (fun m => -(s.dot m))

/-- Nine times volume⁶ times t. -/
def t9 (A : Form R) (v : Vec R) : R :=
  (A.g3 v).dot ((A.M v).adj.mulVec (A.g3 v))

end Form

namespace InvData

def map (f : R → S) (d : InvData R) : InvData S := ⟨f d.q, f d.h, f d.t, f d.j⟩
def cast [IntCast R] : InvData ℤ → InvData R := map (↑)

variable [NatCast R] [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ]

def m (d : InvData R) := d.h^3 + 2*d.q*d.t

def n (d : InvData R) := -(52*d.h^2*d.q^2 + d.h*d.t + 216*d.q^5)

/-- RHS of syzygy, arranged as cubic in t. -/
def rhs (q h t : R) : R :=
  let a := h^7 + 938*h^5*q^3 + 9288*h^3*q^6 + 23328*h*q^9
  let b := 21*h^4*q - (612*h^2*q^4 + 3888*q^7)
  let c := 66*h*q^2
  a + (b - (c + t)*t)*t

end InvData

end OAI.NumberTheory.Beal.Klein
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Frame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frame table

Write d for the invariants at a vector; write 0,1,2,3 for the frame columns
v,k,w,l there. We give A entries on the frame, *halved* in the four diagonal cases.
Then we use two kinds of basis:

* main: v,k,rw+sl;
* side: v,w,l.

-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.InvData

variable {R : Type} [Zero R] [NatCast R] [Add R] [Neg R] [Sub R] [Mul R] [Pow R ℕ]

def f0000 (d : InvData R) : R :=
  d.q

def f0001 (d : InvData R) : R :=
  -d.h^2

def f0003 (d : InvData R) : R :=
  -126*d.h*d.q^2 - d.t

def f0011 (d : InvData R) : R :=
  -d.h*d.t

def f0013 (d : InvData R) : R :=
  37*d.h^3*d.q - 108*d.h*d.q^4

def f0022 (d : InvData R) : R :=
  d.h^3 + 2*d.q*d.t

def f0023 (d : InvData R) : R :=
  d.j

def f0033 (d : InvData R) : R :=
  d.h^4 + 7524*d.h^2*d.q^3 + 93*d.h*d.q*d.t - 1944*d.q^6

def f0111 (d : InvData R) : R :=
  43*d.h^4*d.q + 216*d.h^2*d.q^4 - 18*d.h*d.q^2*d.t - 3*d.t^2

def f0112 (d : InvData R) : R :=
  -2*d.h*d.j

def f0113 (d : InvData R) : R :=
  -2*d.h^5 + 360*d.h^3*d.q^3 + 42*d.h^2*d.q*d.t + 1944*d.h*d.q^6 - 324*d.q^4*d.t

def f0122 (d : InvData R) : R :=
  86*d.h^3*d.q^2 + 2*d.h^2*d.t + 432*d.h*d.q^5 - 36*d.q^3*d.t

def f0123 (d : InvData R) : R :=
  -18*d.j*d.q^2

def f0133 (d : InvData R) : R :=
  -1491*d.h^4*d.q^2 - 2*d.h^3*d.t + 9396*d.h^2*d.q^5 + 486*d.h*d.q^3*d.t + 9*d.q*d.t^2

def f0222 (d : InvData R) : R :=
  -4*d.j*d.q

def f0223 (d : InvData R) : R :=
  -41*d.h^4*d.q + 828*d.h^2*d.q^4 - 12*d.h*d.q^2*d.t + 3888*d.q^7 + d.t^2

def f0233 (d : InvData R) : R :=
  -78*d.h*d.j*d.q

def f0333 (d : InvData R) : R :=
  -115*d.h^5*d.q - 428976*d.h^3*d.q^4 - 6570*d.h^2*d.q^2*d.t + 326592*d.h*d.q^7 - 3*d.h*d.t^2
    + 1944*d.q^5*d.t

def f1111 (d : InvData R) : R :=
  -16*d.h^6 + 99*d.h^4*d.q^3 - 27*d.h^3*d.q*d.t + 972*d.h^2*d.q^6 - 324*d.h*d.q^4*d.t +
    27*d.q^2*d.t^2

def f1112 (d : InvData R) : R :=
  -18*d.h*d.j*d.q^2 + 3*d.j*d.t

def f1113 (d : InvData R) : R :=
  -3273*d.h^5*d.q^2 - 29*d.h^4*d.t - 16848*d.h^3*d.q^5 + 1620*d.h^2*d.q^3*d.t +
    135*d.h*d.q*d.t^2

def f1122 (d : InvData R) : R :=
  73*d.h^5*d.q + 1152*d.h^3*d.q^4 - 96*d.h^2*d.q^2*d.t + 3888*d.h*d.q^7 - 5*d.h*d.t^2 -
    648*d.q^5*d.t

def f1123 (d : InvData R) : R :=
  147*d.h^2*d.j*d.q

def f1133 (d : InvData R) : R :=
  221*d.h^6*d.q - 45846*d.h^4*d.q^4 - 3438*d.h^3*d.q^2*d.t - 250776*d.h^2*d.q^7 -
    27*d.h^2*d.t^2 + 34020*d.h*d.q^5*d.t + 162*d.q^3*d.t^2

def f1222 (d : InvData R) : R :=
  -7*d.h^2*d.j - 36*d.j*d.q^3

def f1223 (d : InvData R) : R :=
  -7*d.h^6 - 5988*d.h^4*d.q^3 - 134*d.h^3*d.q*d.t - 29808*d.h^2*d.q^6 + 2376*d.h*d.q^4*d.t +
    36*d.q^2*d.t^2

def f1233 (d : InvData R) : R :=
  -7*d.h^3*d.j + 2322*d.h*d.j*d.q^3 + 27*d.j*d.q*d.t

def f1333 (d : InvData R) : R :=
  -7*d.h^7 + 62415*d.h^5*d.q^3 + 189*d.h^4*d.q*d.t - 731916*d.h^3*d.q^6 -
    101412*d.h^2*d.q^4*d.t - 524880*d.h*d.q^9 - 2781*d.h*d.q^2*d.t^2 - 34992*d.q^7*d.t -
    18*d.t^3

def f2222 (d : InvData R) : R :=
  237*d.h^4*d.q^2 + 3*d.h^3*d.t + 1908*d.h^2*d.q^5 + 24*d.h*d.q^3*d.t + 3888*d.q^8 -
    3*d.q*d.t^2

def f2223 (d : InvData R) : R :=
  258*d.h*d.j*d.q^2 - d.j*d.t

def f2233 (d : InvData R) : R :=
  1411*d.h^5*d.q^2 - 8*d.h^4*d.t - 105948*d.h^3*d.q^5 - 5688*d.h^2*d.q^3*d.t -
    501552*d.h*d.q^8 - 135*d.h*d.q*d.t^2 + 3888*d.q^6*d.t

def f2333 (d : InvData R) : R :=
  3933*d.h^2*d.j*d.q^2 - 15*d.h*d.j*d.t + 4860*d.j*d.q^5

def f3333 (d : InvData R) : R :=
  3912*d.h^6*d.q^2 - 11*d.h^5*d.t + 11398887*d.h^4*d.q^5 + 191349*d.h^3*d.q^3*d.t -
    20951460*d.h^2*d.q^8 + 72*d.h^2*d.q*d.t^2 - 367416*d.h*d.q^6*d.t - 6613488*d.q^11 -
    2673*d.q^4*d.t^2

def mainForm (d : InvData R) (r s : R) : Form R :=
  ⟨d.f0000,
   d.f0001,
   s*d.f0003,
   d.f0011,
   s*d.f0013,
   r^2*d.f0022+2*r*s*d.f0023+s^2*d.f0033,
   d.f0111,
   r*d.f0112+s*d.f0113,
   r^2*d.f0122+2*r*s*d.f0123+s^2*d.f0133,
   r^3*d.f0222+3*r^2*s*d.f0223+3*r*s^2*d.f0233+s^3*d.f0333,
   d.f1111,
   r*d.f1112+s*d.f1113,
   r^2*d.f1122+2*r*s*d.f1123+s^2*d.f1133,
   r^3*d.f1222+3*r^2*s*d.f1223+3*r*s^2*d.f1233+s^3*d.f1333,
   r^4*d.f2222+2*r^3*s*d.f2223+3*r^2*s^2*d.f2233+2*r*s^3*d.f2333+s^4*d.f3333⟩

def sideForm (d : InvData R) : Form R :=
  ⟨d.f0000,
   0,
   d.f0003,
   d.f0022,
   d.f0023,
   d.f0033,
   d.f0222,
   d.f0223,
   d.f0233,
   d.f0333,
   d.f2222,
   d.f2223,
   d.f2233,
   d.f2333,
   d.f3333⟩

end OAI.NumberTheory.Beal.Klein.InvData
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Params
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite tables and sieve goals in the Klein argument

As usual with data tables in a formal proof, only their proven properties can be used;
there's no trust in how they were generated.

* Masks: residue tests for (q,h,t) on primitive vectors, mod (4,4,4), (5,5,5),
  (9,9,3). A bit set means **allowed**.
* Candidates (large table): survivors on sieving the syzygy with bounds and masks,
  apart from a few exceptions.
* Boxes: models for the final searches, one per relevant reduced basis model.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein

def mask4 : ℕ := 72067042966079609
def mask5 : ℕ := 32715609663771707207601901298897088882
def mask9 : ℕ := 3206961962364114064731936086575730199031616873490923339280036401035417757

def residue (n : ℕ) (x : ℤ) : ℕ := (x % (n:ℤ)).toNat

def maskTest (n k mask : ℕ) (q h t : ℤ) : Bool :=
  mask.testBit ((residue n q * n + residue n h) * k + residue k t)

def allowed (q h t : ℤ) : Prop :=
  maskTest 4 4 mask4 q h t = true ∧
  maskTest 5 5 mask5 q h t = true ∧
  maskTest 9 3 mask9 q h t = true

def exceptions : List (InvData ℤ) :=
  [⟨-1,-2,-4,0⟩, ⟨-1,2,4,0⟩,
   ⟨-4,-16,-512,0⟩, ⟨-4,16,512,0⟩,
   ⟨3,-54,26244,0⟩, ⟨3,54,-26244,0⟩]

structure Box where
  A : Form ℤ
  g : ℤ
  d : ℤ

def boxes : List Box :=
  [⟨⟨0,0,-3,0,0,0,-3,0,0,0,0,0,0,-6,0⟩, 1, 1⟩,
   ⟨⟨0,0,-2,0,0,0,-3,0,0,0,0,0,0,-9,0⟩, 1, 1⟩,
   ⟨⟨0,0,-1,0,0,0,-3,0,0,0,0,0,0,-18,0⟩, 1, 1⟩,
   ⟨⟨1,-1,-1,0,0,0,-1,2,-1,-1,0,-3,0,0,3⟩, 3, 3⟩,
   ⟨⟨-1,-2,-2,2,-1,0,-1,0,-2,-2,-2,-4,0,-2,-4⟩, 1, 1⟩,
   ⟨⟨0,-1,-1,0,0,2,0,1,-1,3,-2,-1,2,12,6⟩, 1, 1⟩,
   ⟨⟨0,-3,0,3,0,-3,-3,0,0,0,0,0,3,0,3⟩, 1, 1⟩,
   ⟨⟨0,0,-1,1,0,-1,-3,-1,-1,0,-3,-5,1,-9,-8⟩, 1, 1⟩,
   ⟨⟨0,0,-2,2,0,2,-3,-1,-1,0,0,-2,5,-3,-3⟩, 1, 1⟩,
   ⟨⟨0,-1,0,0,0,2,0,-1,0,0,-2,0,0,-7,0⟩, 2, 2⟩,
   ⟨⟨-1,0,-2,2,-1,3,-2,0,-1,-1,0,-2,4,-3,-2⟩, 1, 1⟩,
   ⟨⟨-1,-2,0,0,-1,0,-1,-1,-1,-5,-2,-3,2,-2,-3⟩, 1, 1⟩,
   ⟨⟨0,-1,0,1,0,-3,-1,0,0,0,0,0,3,0,9⟩, 3, 3⟩,
   ⟨⟨0,-1,0,0,0,0,0,0,0,-9,0,-6,0,0,0⟩, 1, 1⟩,
   ⟨⟨0,-1,0,0,0,0,0,0,0,-6,0,-9,0,0,0⟩, 1, 1⟩,
   ⟨⟨0,-1,0,0,0,0,0,0,0,-9,0,-3,0,0,0⟩, 2, 2⟩,
   ⟨⟨0,0,-1,0,0,0,-3,0,0,0,0,0,0,-9,0⟩, 2, 2⟩,
   ⟨⟨0,0,-3,0,0,0,-2,0,0,0,0,0,0,-9,0⟩, 1, 1⟩,
   ⟨⟨0,-1,0,0,0,0,0,0,0,-18,0,-3,0,0,0⟩, 1, 1⟩,
   ⟨⟨0,-1,0,0,0,4,0,-1,0,0,-1,0,0,-14,0⟩, 1, 1⟩,
   ⟨⟨1,-1,-1,1,0,-3,0,1,-2,5,0,-3,4,-7,-8⟩, 1, 1⟩]

def Vec.content (v : Vec ℤ) : ℕ := Nat.gcd (Int.gcd v.x v.y) v.z.natAbs

def BoxGoal : Prop :=
  ∀ b ∈ boxes, ∀ (s : Solution) (v : Vec ℤ),
    v.x.natAbs ≤ 100 → v.y.natAbs ≤ 100 → v.z.natAbs ≤ 100 →
    (v.content : ℤ) ∣ b.d →
    b.A.q v = 0 →
    b.A.h v * b.d ^ 2 = s.z * b.g ^ 3 →
    b.A.t9 v * b.d ^ 6 = 9 * s.v * b.g ^ 8 →
    False

inductive Tree (α : Type)
  | leaf (a : α)
  | node (l r : Tree α)

def Tree.has {α : Type} : Tree α → α → Prop
  | .leaf x, a => a = x
  | .node l r, a => l.has a ∨ r.has a

instance instMembershipTree {α : Type} : Membership α (Tree α) := ⟨Tree.has⟩

section
open Lean

-- Read candidate data as a balanced tree.


set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1000000 in
noncomputable def candidates : Tree (InvData ℤ) := (let cse_0 := @OAI.NumberTheory.Beal.Klein.Tree.leaf (OAI.NumberTheory.Beal.Klein.InvData Int);
let cse_1 := @OAI.NumberTheory.Beal.Klein.Tree.node (OAI.NumberTheory.Beal.Klein.InvData Int);
let cse_2 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.negSucc (nat_lit 5));
let cse_3 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.negSucc (nat_lit 2));
let cse_4 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.ofNat (nat_lit 5));
let cse_5 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.negSucc (nat_lit 4));
let cse_6 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.negSucc (nat_lit 0));
let cse_7 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.ofNat (nat_lit 3));
let cse_8 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.ofNat (nat_lit 4));
let cse_9 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.ofNat (nat_lit 6));
let cse_10 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.negSucc (nat_lit 1));
let cse_11 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.ofNat (nat_lit 1));
let cse_12 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.ofNat (nat_lit 2));
let cse_13 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.negSucc (nat_lit 3));
let cse_14 := @OAI.NumberTheory.Beal.Klein.InvData.mk Int (Int.ofNat (nat_lit 0));
let cse_15 := cse_9 (Int.ofNat (nat_lit 89));
let cse_16 := cse_11 (Int.negSucc (nat_lit 79));
let cse_17 := cse_7 (Int.negSucc (nat_lit 21));
let cse_18 := cse_8 (Int.ofNat (nat_lit 76));
let cse_19 := cse_13 (Int.negSucc (nat_lit 99));
let cse_20 := cse_12 (Int.ofNat (nat_lit 25));
let cse_21 := cse_14 (Int.ofNat (nat_lit 89));
let cse_22 := cse_6 (Int.negSucc (nat_lit 65));
let cse_23 := cse_14 (Int.ofNat (nat_lit 0));
let cse_24 := cse_13 (Int.negSucc (nat_lit 15));
let cse_25 := cse_7 (Int.ofNat (nat_lit 82));
let cse_26 := cse_11 (Int.ofNat (nat_lit 4));
let cse_27 := cse_9 (Int.ofNat (nat_lit 25));
let cse_28 := cse_5 (Int.negSucc (nat_lit 13));
let cse_29 := cse_14 (Int.ofNat (nat_lit 44));
let cse_30 := cse_6 (Int.ofNat (nat_lit 34));
let cse_31 := cse_13 (Int.negSucc (nat_lit 27));
let cse_32 := cse_2 (Int.ofNat (nat_lit 17));
let cse_33 := cse_13 (Int.ofNat (nat_lit 52));
let cse_34 := cse_3 (Int.ofNat (nat_lit 36));
let cse_35 := cse_14 (Int.ofNat (nat_lit 36));
let cse_36 := cse_14 (Int.ofNat (nat_lit 113));
let cse_37 := cse_7 (Int.ofNat (nat_lit 10));
let cse_38 := cse_14 (Int.negSucc (nat_lit 10));
let cse_39 := cse_14 (Int.ofNat (nat_lit 28));
let cse_40 := cse_11 (Int.ofNat (nat_lit 76));
let cse_41 := cse_14 (Int.ofNat (nat_lit 37));
let cse_42 := cse_6 (Int.negSucc (nat_lit 113));
let cse_43 := cse_14 (Int.ofNat (nat_lit 1));
let cse_44 := cse_8 (Int.ofNat (nat_lit 17));
let cse_45 := cse_14 (Int.ofNat (nat_lit 17));
let cse_46 := cse_8 (Int.ofNat (nat_lit 8));
let cse_47 := cse_14 (Int.ofNat (nat_lit 56));
let cse_48 := cse_14 (Int.ofNat (nat_lit 73));
let cse_49 := cse_14 (Int.ofNat (nat_lit 108));
let cse_50 := cse_8 (Int.ofNat (nat_lit 88));
let cse_51 := cse_13 (Int.ofNat (nat_lit 32));
let cse_52 := cse_8 (Int.ofNat (nat_lit 32));
let cse_53 := cse_5 (Int.negSucc (nat_lit 37));
let cse_54 := cse_14 (Int.ofNat (nat_lit 24));
let cse_55 := cse_14 (Int.negSucc (nat_lit 46));
let cse_56 := cse_14 (Int.ofNat (nat_lit 63));
let cse_57 := cse_3 (Int.ofNat (nat_lit 28));
let cse_58 := cse_10 (Int.ofNat (nat_lit 89));
let cse_59 := cse_7 (Int.ofNat (nat_lit 46));
let cse_60 := cse_11 (Int.negSucc (nat_lit 59));
let cse_61 := cse_5 (Int.negSucc (nat_lit 25));
let cse_62 := cse_5 (Int.ofNat (nat_lit 22));
let cse_63 := cse_12 (Int.negSucc (nat_lit 6));
let cse_64 := cse_8 (Int.ofNat (nat_lit 96));
let cse_65 := cse_6 (Int.ofNat (nat_lit 14));
let cse_66 := cse_13 (Int.ofNat (nat_lit 75));
let cse_67 := cse_8 (Int.ofNat (nat_lit 73));
let cse_68 := cse_7 (Int.negSucc (nat_lit 13));
let cse_69 := cse_3 (Int.negSucc (nat_lit 79));
let cse_70 := cse_14 (Int.ofNat (nat_lit 72));
let cse_71 := cse_7 (Int.ofNat (nat_lit 18));
let cse_72 := cse_8 (Int.ofNat (nat_lit 36));
let cse_73 := cse_14 (Int.ofNat (nat_lit 64));
let cse_74 := cse_7 (Int.ofNat (nat_lit 26));
let cse_75 := cse_14 (Int.negSucc (nat_lit 52));
let cse_76 := cse_7 (Int.negSucc (nat_lit 53));
let cse_77 := cse_8 (Int.ofNat (nat_lit 68));
let cse_78 := cse_14 (Int.negSucc (nat_lit 27));
let cse_79 := cse_14 (Int.negSucc (nat_lit 115));
let cse_80 := cse_3 (Int.ofNat (nat_lit 0));
let cse_81 := cse_2 (Int.negSucc (nat_lit 26));
let cse_82 := cse_6 (Int.ofNat (nat_lit 82));
let cse_83 := cse_7 (Int.negSucc (nat_lit 1));
let cse_84 := cse_10 (Int.negSucc (nat_lit 85));
let cse_85 := cse_7 (Int.ofNat (nat_lit 110));
let cse_86 := cse_14 (Int.negSucc (nat_lit 75));
let cse_87 := cse_7 (Int.ofNat (nat_lit 54));
let cse_88 := cse_14 (Int.negSucc (nat_lit 25));
let cse_89 := cse_3 (Int.ofNat (nat_lit 108));
let cse_90 := cse_13 (Int.negSucc (nat_lit 62));
let cse_91 := cse_7 (Int.ofNat (nat_lit 62));
let cse_92 := cse_14 (Int.negSucc (nat_lit 71));
let cse_93 := cse_6 (Int.negSucc (nat_lit 1));
let cse_94 := cse_11 (Int.ofNat (nat_lit 8));
let cse_95 := cse_3 (Int.negSucc (nat_lit 11));
let cse_96 := cse_7 (Int.ofNat (nat_lit 34));
let cse_97 := cse_3 (Int.ofNat (nat_lit 64));
let cse_98 := cse_14 (Int.negSucc (nat_lit 3));
let cse_99 := cse_6 (Int.negSucc (nat_lit 57));
let cse_100 := cse_14 (Int.ofNat (nat_lit 8));
let cse_101 := cse_10 (Int.negSucc (nat_lit 1));
let cse_102 := cse_8 (Int.ofNat (nat_lit 64));
let cse_103 := cse_4 (Int.negSucc (nat_lit 15));
let cse_104 := cse_9 (Int.ofNat (nat_lit 81));
let cse_105 := cse_7 (Int.ofNat (nat_lit 74));
let cse_106 := cse_5 (Int.negSucc (nat_lit 21));
let cse_107 := cse_14 (Int.negSucc (nat_lit 6));
let cse_108 := cse_6 (Int.ofNat (nat_lit 22));
let cse_109 := cse_13 (Int.negSucc (nat_lit 1));
let cse_110 := cse_14 (Int.ofNat (nat_lit 9));
let cse_111 := cse_6 (Int.ofNat (nat_lit 62));
let cse_112 := cse_8 (Int.ofNat (nat_lit 112));
let cse_113 := cse_13 (Int.ofNat (nat_lit 112));
let cse_114 := cse_4 (Int.ofNat (nat_lit 28));
let cse_115 := cse_8 (Int.ofNat (nat_lit 57));
let cse_116 := cse_13 (Int.ofNat (nat_lit 16));
let cse_117 := cse_13 (Int.ofNat (nat_lit 33));
let cse_118 := cse_5 (Int.negSucc (nat_lit 57));
let cse_119 := cse_7 (Int.ofNat (nat_lit 22));
let cse_120 := cse_7 (Int.ofNat (nat_lit 86));
let cse_121 := cse_12 (Int.ofNat (nat_lit 1));
let cse_122 := cse_6 (Int.ofNat (nat_lit 2));
let cse_123 := cse_7 (Int.negSucc (nat_lit 9));
let cse_124 := cse_13 (Int.negSucc (nat_lit 79));
cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_2 (Int.negSucc (nat_lit 107)) (Int.ofNat (nat_lit 22599)) (Int.ofNat (nat_lit 42810525)))) (cse_0 (cse_2 (Int.negSucc (nat_lit 78)) (Int.ofNat (nat_lit 5731)) (Int.ofNat (nat_lit 19101574))))) (cse_1 (cse_0 (cse_2 (Int.negSucc (nat_lit 62)) (Int.ofNat (nat_lit 13284)) (Int.ofNat (nat_lit 8598555)))) (cse_0 (cse_2 (Int.negSucc (nat_lit 53)) (Int.negSucc (nat_lit 29888)) (Int.ofNat (nat_lit 15687351)))))) (cse_1 (cse_1 (cse_0 (cse_2 (Int.negSucc (nat_lit 45)) (Int.negSucc (nat_lit 69600)) (Int.ofNat (nat_lit 30933543)))) (cse_0 (cse_2 (Int.negSucc (nat_lit 34)) (Int.ofNat (nat_lit 82315)) (Int.ofNat (nat_lit 0))))) (cse_1 (cse_0 (cse_81 (Int.negSucc (nat_lit 15308)) (Int.ofNat (nat_lit 3542940)))) (cse_1 (cse_0 (cse_81 (Int.negSucc (nat_lit 3644)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_81 (Int.ofNat (nat_lit 28431)) (Int.ofNat (nat_lit 6495390)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_2 (Int.negSucc (nat_lit 23)) (Int.negSucc (nat_lit 18288)) (Int.ofNat (nat_lit 3958039)))) (cse_0 (cse_2 (Int.negSucc (nat_lit 17)) (Int.ofNat (nat_lit 29079)) (Int.ofNat (nat_lit 6119955))))) (cse_1 (cse_0 (cse_2 (Int.negSucc (nat_lit 6)) (Int.negSucc (nat_lit 33103)) (Int.ofNat (nat_lit 4612085)))) (cse_1 (cse_0 (cse_2 (Int.negSucc (nat_lit 5)) (Int.negSucc (nat_lit 29160)) (Int.ofNat (nat_lit 2708803)))) (cse_0 (cse_32 (Int.negSucc (nat_lit 56664)) (Int.ofNat (nat_lit 1417020))))))) (cse_1 (cse_1 (cse_0 (cse_32
    (Int.ofNat (nat_lit 2999)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_32 (Int.ofNat (nat_lit 5824)) (Int.ofNat (nat_lit 1104575))))) (cse_1 (cse_0 (cse_32 (Int.ofNat (nat_lit 10424)) (Int.ofNat (nat_lit 1081575)))) (cse_1 (cse_0 (cse_2 (Int.ofNat (nat_lit 54)) (Int.negSucc (nat_lit 111536)) (Int.ofNat (nat_lit 3365793)))) (cse_0 (cse_5 (Int.negSucc (nat_lit 65)) (Int.ofNat (nat_lit 75212)) (Int.ofNat (nat_lit 6396416))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_118 (Int.negSucc (nat_lit 140931)) (Int.ofNat (nat_lit 71098624)))) (cse_0 (cse_118 (Int.negSucc (nat_lit 121415)) (Int.ofNat (nat_lit 59273832))))) (cse_1 (cse_0 (cse_118 (Int.negSucc (nat_lit 11811)) (Int.ofNat (nat_lit 9472256)))) (cse_0 (cse_118 (Int.negSucc (nat_lit 35)) (Int.ofNat (nat_lit 7011072)))))) (cse_1 (cse_1 (cse_0 (cse_118 (Int.ofNat (nat_lit 12828)) (Int.ofNat (nat_lit 5904384)))) (cse_0 (cse_118 (Int.ofNat (nat_lit 17148)) (Int.ofNat (nat_lit 5911296))))) (cse_1 (cse_0 (cse_118 (Int.ofNat (nat_lit 44028)) (Int.ofNat (nat_lit 7324416)))) (cse_1 (cse_0 (cse_118 (Int.ofNat (nat_lit 74492)) (Int.ofNat (nat_lit 2241280)))) (cse_0 (cse_5 (Int.negSucc (nat_lit 45)) (Int.ofNat (nat_lit 5780)) (Int.ofNat (nat_lit 2895872)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_53 (Int.negSucc (nat_lit 8475)) (Int.ofNat (nat_lit 3467008)))) (cse_0 (cse_53 (Int.ofNat (nat_lit 9428)) (Int.ofNat (nat_lit 1808704))))) (cse_1 (cse_0 (cse_61 (Int.negSucc (nat_lit 42867)) (Int.ofNat (nat_lit 12559936)))) (cse_1 (cse_0 (cse_61 (Int.negSucc
    (nat_lit 5319)) (Int.ofNat (nat_lit 1182632)))) (cse_0 (cse_106 (Int.negSucc (nat_lit 4347)) (Int.ofNat (nat_lit 646912))))))) (cse_1 (cse_1 (cse_0 (cse_106 (Int.negSucc (nat_lit 1307)) (Int.ofNat (nat_lit 14592)))) (cse_0 (cse_106 (Int.negSucc (nat_lit 1211)) (Int.ofNat (nat_lit 0))))) (cse_1 (cse_0 (cse_106 (Int.ofNat (nat_lit 15716)) (Int.ofNat (nat_lit 2573056)))) (cse_1 (cse_0 (cse_28 (Int.negSucc (nat_lit 47439)) (Int.ofNat (nat_lit 12181736)))) (cse_0 (cse_28 (Int.negSucc (nat_lit 6779)) (Int.ofNat (nat_lit 390336)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_28 (Int.negSucc (nat_lit 1643)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_28 (Int.ofNat (nat_lit 1428)) (Int.ofNat (nat_lit 817152))))) (cse_1 (cse_0 (cse_28 (Int.ofNat (nat_lit 25748)) (Int.ofNat (nat_lit 2081792)))) (cse_0 (cse_5 (Int.negSucc (nat_lit 9)) (Int.negSucc (nat_lit 13155)) (Int.ofNat (nat_lit 1405696)))))) (cse_1 (cse_1 (cse_0 (cse_5 (Int.negSucc (nat_lit 1)) (Int.negSucc (nat_lit 20931)) (Int.ofNat (nat_lit 2093120)))) (cse_0 (cse_5 (Int.ofNat (nat_lit 6)) (Int.negSucc (nat_lit 32163)) (Int.ofNat (nat_lit 3669760))))) (cse_1 (cse_0 (cse_5 (Int.ofNat (nat_lit 14)) (Int.ofNat (nat_lit 1644)) (Int.ofNat (nat_lit 0)))) (cse_1 (cse_0 (cse_62 (Int.negSucc (nat_lit 49571)) (Int.ofNat (nat_lit 5281536)))) (cse_0 (cse_62 (Int.ofNat (nat_lit 1212)) (Int.ofNat (nat_lit 0)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_62 (Int.ofNat (nat_lit 1244)) (Int.ofNat (nat_lit 3328)))) (cse_0 (cse_5 (Int.ofNat (nat_lit 54))
    (Int.negSucc (nat_lit 110595)) (Int.ofNat (nat_lit 20477440))))) (cse_1 (cse_0 (cse_13 (Int.negSucc (nat_lit 123)) (Int.ofNat (nat_lit 33904)) (Int.ofNat (nat_lit 24414912)))) (cse_1 (cse_0 (cse_13 (Int.negSucc (nat_lit 120)) (Int.ofNat (nat_lit 58359)) (Int.ofNat (nat_lit 12888694)))) (cse_0 (cse_13 (Int.negSucc (nat_lit 118)) (Int.ofNat (nat_lit 60670)) (Int.ofNat (nat_lit 10852595))))))) (cse_1 (cse_1 (cse_0 (cse_13 (Int.negSucc (nat_lit 112)) (Int.ofNat (nat_lit 67291)) (Int.ofNat (nat_lit 517204)))) (cse_0 (cse_19 (Int.negSucc (nat_lit 154595)) (Int.ofNat (nat_lit 90622952))))) (cse_1 (cse_0 (cse_19 (Int.negSucc (nat_lit 65807)) (Int.ofNat (nat_lit 43091776)))) (cse_1 (cse_0 (cse_19 (Int.ofNat (nat_lit 51519)) (Int.ofNat (nat_lit 9810017)))) (cse_0 (cse_13 (Int.negSucc (nat_lit 95)) (Int.negSucc (nat_lit 11775)) (Int.ofNat (nat_lit 22298624))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_13 (Int.negSucc (nat_lit 94)) (Int.ofNat (nat_lit 50206)) (Int.ofNat (nat_lit 8813161)))) (cse_0 (cse_13 (Int.negSucc (nat_lit 84)) (Int.ofNat (nat_lit 28215)) (Int.ofNat (nat_lit 10324700))))) (cse_1 (cse_0 (cse_124 (Int.negSucc (nat_lit 37375)) (Int.ofNat (nat_lit 22151168)))) (cse_1 (cse_0 (cse_124 (Int.ofNat (nat_lit 42496)) (Int.ofNat (nat_lit 6815744)))) (cse_0 (cse_124 (Int.ofNat (nat_lit 46336)) (Int.ofNat (nat_lit 5976064))))))) (cse_1 (cse_1 (cse_0 (cse_13 (Int.negSucc (nat_lit 64)) (Int.ofNat (nat_lit 48635)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_90 (Int.negSucc (nat_lit 5211))
    (Int.ofNat (nat_lit 7633223))))) (cse_1 (cse_0 (cse_90 (Int.ofNat (nat_lit 46676)) (Int.ofNat (nat_lit 1395289)))) (cse_1 (cse_0 (cse_13 (Int.negSucc (nat_lit 59)) (Int.ofNat (nat_lit 45824)) (Int.ofNat (nat_lit 203392)))) (cse_0 (cse_13 (Int.negSucc (nat_lit 51)) (Int.ofNat (nat_lit 23292)) (Int.ofNat (nat_lit 3351176)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_13 (Int.negSucc (nat_lit 43)) (Int.ofNat (nat_lit 20320)) (Int.ofNat (nat_lit 2477440)))) (cse_0 (cse_13 (Int.negSucc (nat_lit 42)) (Int.negSucc (nat_lit 1906)) (Int.ofNat (nat_lit 2634822))))) (cse_1 (cse_0 (cse_31 (Int.negSucc (nat_lit 45071)) (Int.ofNat (nat_lit 12529088)))) (cse_1 (cse_0 (cse_31 (Int.negSucc (nat_lit 5603)) (Int.ofNat (nat_lit 1442584)))) (cse_0 (cse_13 (Int.negSucc (nat_lit 23)) (Int.negSucc (nat_lit 63)) (Int.ofNat (nat_lit 312832))))))) (cse_1 (cse_1 (cse_0 (cse_13 (Int.negSucc (nat_lit 22)) (Int.ofNat (nat_lit 4990)) (Int.ofNat (nat_lit 572957)))) (cse_0 (cse_13 (Int.negSucc (nat_lit 21)) (Int.ofNat (nat_lit 2367)) (Int.ofNat (nat_lit 279199))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 163555)) (Int.ofNat (nat_lit 69456744)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 162704)) (Int.ofNat (nat_lit 68932025)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 161855)) (Int.ofNat (nat_lit 68409856))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 161008)) (Int.ofNat (nat_lit 67890231)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 160163)) (Int.ofNat (nat_lit 67373144)))))
    (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 159320)) (Int.ofNat (nat_lit 66858589)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 158479)) (Int.ofNat (nat_lit 66346560)))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 157640)) (Int.ofNat (nat_lit 65837051)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 156803)) (Int.ofNat (nat_lit 65330056))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 155968)) (Int.ofNat (nat_lit 64825569)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 155135)) (Int.ofNat (nat_lit 64323584)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 154304)) (Int.ofNat (nat_lit 63824095)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 153475)) (Int.ofNat (nat_lit 63327096)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 152648)) (Int.ofNat (nat_lit 62832581))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 151823)) (Int.ofNat (nat_lit 62340544)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 151000)) (Int.ofNat (nat_lit 61850979)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 150179)) (Int.ofNat (nat_lit 61363880))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 149360)) (Int.ofNat (nat_lit 60879241)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 148543)) (Int.ofNat (nat_lit 60397056))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 147728)) (Int.ofNat (nat_lit 59917319)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 146915)) (Int.ofNat (nat_lit 59440024)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 146104)) (Int.ofNat (nat_lit 58965165))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24
    (Int.negSucc (nat_lit 145295)) (Int.ofNat (nat_lit 58492736)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 144488)) (Int.ofNat (nat_lit 58022731))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 143683)) (Int.ofNat (nat_lit 57555144)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 142880)) (Int.ofNat (nat_lit 57089969)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 142079)) (Int.ofNat (nat_lit 56627200))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 141280)) (Int.ofNat (nat_lit 56166831)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 140483)) (Int.ofNat (nat_lit 55708856))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 139688)) (Int.ofNat (nat_lit 55253269)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 138895)) (Int.ofNat (nat_lit 54800064)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 138104)) (Int.ofNat (nat_lit 54349235)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 137315)) (Int.ofNat (nat_lit 53900776)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 136528)) (Int.ofNat (nat_lit 53454681))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 135743)) (Int.ofNat (nat_lit 53010944)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 134960)) (Int.ofNat (nat_lit 52569559)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 134179)) (Int.ofNat (nat_lit 52130520))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 133400)) (Int.ofNat (nat_lit 51693821)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 132623)) (Int.ofNat (nat_lit 51259456))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 131848)) (Int.ofNat (nat_lit 50827419))))
    (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 131075)) (Int.ofNat (nat_lit 50397704)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 130304)) (Int.ofNat (nat_lit 49970305)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 129535)) (Int.ofNat (nat_lit 49545216)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 128768)) (Int.ofNat (nat_lit 49122431))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 128003)) (Int.ofNat (nat_lit 48701944)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 127240)) (Int.ofNat (nat_lit 48283749)))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 126479)) (Int.ofNat (nat_lit 47867840)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 125720)) (Int.ofNat (nat_lit 47454211))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 124963)) (Int.ofNat (nat_lit 47042856)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 124208)) (Int.ofNat (nat_lit 46633769)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 123455)) (Int.ofNat (nat_lit 46226944)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 122704)) (Int.ofNat (nat_lit 45822375)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 121955)) (Int.ofNat (nat_lit 45420056))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 121208)) (Int.ofNat (nat_lit 45019981)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 120463)) (Int.ofNat (nat_lit 44622144)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 119720)) (Int.ofNat (nat_lit 44226539))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 118979)) (Int.ofNat (nat_lit 43833160)))) (cse_0 (cse_24
    (Int.negSucc (nat_lit 118240)) (Int.ofNat (nat_lit 43442001))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 117503)) (Int.ofNat (nat_lit 43053056)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 116768)) (Int.ofNat (nat_lit 42666319)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 116035)) (Int.ofNat (nat_lit 42281784))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 115304)) (Int.ofNat (nat_lit 41899445)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 114575)) (Int.ofNat (nat_lit 41519296))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 113848)) (Int.ofNat (nat_lit 41141331)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 113123)) (Int.ofNat (nat_lit 40765544)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 112400)) (Int.ofNat (nat_lit 40391929))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 111679)) (Int.ofNat (nat_lit 40020480)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 110960)) (Int.ofNat (nat_lit 39651191))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 110243)) (Int.ofNat (nat_lit 39284056)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 109528)) (Int.ofNat (nat_lit 38919069)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 108815)) (Int.ofNat (nat_lit 38556224)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 108104)) (Int.ofNat (nat_lit 38195515)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 107395)) (Int.ofNat (nat_lit 37836936))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 106688)) (Int.ofNat (nat_lit 37480481)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 105983))
    (Int.ofNat (nat_lit 37126144)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 105280)) (Int.ofNat (nat_lit 36773919))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 104579)) (Int.ofNat (nat_lit 36423800)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 103880)) (Int.ofNat (nat_lit 36075781))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 103183)) (Int.ofNat (nat_lit 35729856)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 102488)) (Int.ofNat (nat_lit 35386019)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 101795)) (Int.ofNat (nat_lit 35044264)))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 101104)) (Int.ofNat (nat_lit 34704585)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 100415)) (Int.ofNat (nat_lit 34366976))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 99728)) (Int.ofNat (nat_lit 34031431)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 99043)) (Int.ofNat (nat_lit 33697944)))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 98360)) (Int.ofNat (nat_lit 33366509)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 97679)) (Int.ofNat (nat_lit 33037120))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 97000)) (Int.ofNat (nat_lit 32709771)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 96323)) (Int.ofNat (nat_lit 32384456)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 95648)) (Int.ofNat (nat_lit 32061169)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 94975)) (Int.ofNat (nat_lit 31739904)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 94304)) (Int.ofNat (nat_lit 31420655)))))
    (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 93635)) (Int.ofNat (nat_lit 31103416)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 92968)) (Int.ofNat (nat_lit 30788181)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 92303)) (Int.ofNat (nat_lit 30474944))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 91640)) (Int.ofNat (nat_lit 30163699)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 90979)) (Int.ofNat (nat_lit 29854440))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 90320)) (Int.ofNat (nat_lit 29547161)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 89663)) (Int.ofNat (nat_lit 29241856)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 89008)) (Int.ofNat (nat_lit 28938519))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 88355)) (Int.ofNat (nat_lit 28637144)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 87704)) (Int.ofNat (nat_lit 28337725))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 87055)) (Int.ofNat (nat_lit 28040256)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 86408)) (Int.ofNat (nat_lit 27744731)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 85763)) (Int.ofNat (nat_lit 27451144))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 85120)) (Int.ofNat (nat_lit 27159489)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 84479)) (Int.ofNat (nat_lit 26869760))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 83840)) (Int.ofNat (nat_lit 26581951)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 83203)) (Int.ofNat (nat_lit 26296056)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 82568)) (Int.ofNat
    (nat_lit 26012069)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 81935)) (Int.ofNat (nat_lit 25729984)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 81304)) (Int.ofNat (nat_lit 25449795))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 80675)) (Int.ofNat (nat_lit 25171496)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 80048)) (Int.ofNat (nat_lit 24895081)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 79423)) (Int.ofNat (nat_lit 24620544))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 78800)) (Int.ofNat (nat_lit 24347879)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 78179)) (Int.ofNat (nat_lit 24077080))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 77560)) (Int.ofNat (nat_lit 23808141)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 76943)) (Int.ofNat (nat_lit 23541056)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 76328)) (Int.ofNat (nat_lit 23275819)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 75715)) (Int.ofNat (nat_lit 23012424)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 75104)) (Int.ofNat (nat_lit 22750865))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 74495)) (Int.ofNat (nat_lit 22491136)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 73888)) (Int.ofNat (nat_lit 22233231)))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 73283)) (Int.ofNat (nat_lit 21977144)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 72680)) (Int.ofNat (nat_lit 21722869))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 72079)) (Int.ofNat (nat_lit 21470400)))) (cse_1 (cse_0
    (cse_24 (Int.negSucc (nat_lit 71480)) (Int.ofNat (nat_lit 21219731)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 70883)) (Int.ofNat (nat_lit 20970856)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 70288)) (Int.ofNat (nat_lit 20723769)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 69695)) (Int.ofNat (nat_lit 20478464))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 69104)) (Int.ofNat (nat_lit 20234935)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 68515)) (Int.ofNat (nat_lit 19993176)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 67928)) (Int.ofNat (nat_lit 19753181))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 67343)) (Int.ofNat (nat_lit 19514944)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 66760)) (Int.ofNat (nat_lit 19278459))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 66179)) (Int.ofNat (nat_lit 19043720)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 65600)) (Int.ofNat (nat_lit 18810721)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 65023)) (Int.ofNat (nat_lit 18579456))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 64448)) (Int.ofNat (nat_lit 18349919)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 63875)) (Int.ofNat (nat_lit 18122104))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 63304)) (Int.ofNat (nat_lit 17896005)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 62735)) (Int.ofNat (nat_lit 17671616)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 62168)) (Int.ofNat (nat_lit 17448931))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 61603))
    (Int.ofNat (nat_lit 17227944)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 61040)) (Int.ofNat (nat_lit 17008649))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 60479)) (Int.ofNat (nat_lit 16791040)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 59920)) (Int.ofNat (nat_lit 16575111)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 59363)) (Int.ofNat (nat_lit 16360856)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 58808)) (Int.ofNat (nat_lit 16148269)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 58255)) (Int.ofNat (nat_lit 15937344))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 57704)) (Int.ofNat (nat_lit 15728075)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 57155)) (Int.ofNat (nat_lit 15520456)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 56608)) (Int.ofNat (nat_lit 15314481))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 56063)) (Int.ofNat (nat_lit 15110144)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 55520)) (Int.ofNat (nat_lit 14907439))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 54979)) (Int.ofNat (nat_lit 14706360)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 54440)) (Int.ofNat (nat_lit 14506901)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 53903)) (Int.ofNat (nat_lit 14309056))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 53368)) (Int.ofNat (nat_lit 14112819)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 52835)) (Int.ofNat (nat_lit 13918184))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 52304)) (Int.ofNat (nat_lit 13725145))))
    (cse_0 (cse_24 (Int.negSucc (nat_lit 51775)) (Int.ofNat (nat_lit 13533696)))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 51248)) (Int.ofNat (nat_lit 13343831)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 50723)) (Int.ofNat (nat_lit 13155544))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 50200)) (Int.ofNat (nat_lit 12968829)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 49679)) (Int.ofNat (nat_lit 12783680)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 49160)) (Int.ofNat (nat_lit 12600091)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 48643)) (Int.ofNat (nat_lit 12418056)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 48128)) (Int.ofNat (nat_lit 12237569))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 47615)) (Int.ofNat (nat_lit 12058624)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 47104)) (Int.ofNat (nat_lit 11881215)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 46595)) (Int.ofNat (nat_lit 11705336))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 46088)) (Int.ofNat (nat_lit 11530981)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 45583)) (Int.ofNat (nat_lit 11358144))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 45080)) (Int.ofNat (nat_lit 11186819)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 44579)) (Int.ofNat (nat_lit 11017000)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 44080)) (Int.ofNat (nat_lit 10848681))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 43583)) (Int.ofNat (nat_lit 10681856)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 43088))
    (Int.ofNat (nat_lit 10516519))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 42595)) (Int.ofNat (nat_lit 10352664)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 42104)) (Int.ofNat (nat_lit 10190285)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 41615)) (Int.ofNat (nat_lit 10029376))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 41128)) (Int.ofNat (nat_lit 9869931)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 40643)) (Int.ofNat (nat_lit 9711944))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 40160)) (Int.ofNat (nat_lit 9555409)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 39679)) (Int.ofNat (nat_lit 9400320)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 39200)) (Int.ofNat (nat_lit 9246671)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 38723)) (Int.ofNat (nat_lit 9094456)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 38248)) (Int.ofNat (nat_lit 8943669))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 37775)) (Int.ofNat (nat_lit 8794304)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 37304)) (Int.ofNat (nat_lit 8646355)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 36835)) (Int.ofNat (nat_lit 8499816))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 36368)) (Int.ofNat (nat_lit 8354681)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 35903)) (Int.ofNat (nat_lit 8210944))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 35440)) (Int.ofNat (nat_lit 8068599)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 34979)) (Int.ofNat (nat_lit 7927640)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 34520))
    (Int.ofNat (nat_lit 7788061)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 34063)) (Int.ofNat (nat_lit 7649856)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 33608)) (Int.ofNat (nat_lit 7513019))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 33155)) (Int.ofNat (nat_lit 7377544)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 32704)) (Int.ofNat (nat_lit 7243425)))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 32255)) (Int.ofNat (nat_lit 7110656)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 31808)) (Int.ofNat (nat_lit 6979231))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 31363)) (Int.ofNat (nat_lit 6849144)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 30920)) (Int.ofNat (nat_lit 6720389)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 30479)) (Int.ofNat (nat_lit 6592960)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 30040)) (Int.ofNat (nat_lit 6466851)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 29603)) (Int.ofNat (nat_lit 6342056))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 29168)) (Int.ofNat (nat_lit 6218569)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 28735)) (Int.ofNat (nat_lit 6096384)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 28304)) (Int.ofNat (nat_lit 5975495))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 27875)) (Int.ofNat (nat_lit 5855896)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 27448)) (Int.ofNat (nat_lit 5737581))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 27023)) (Int.ofNat (nat_lit 5620544)))) (cse_1 (cse_0 (cse_24
    (Int.negSucc (nat_lit 26600)) (Int.ofNat (nat_lit 5504779)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 26179)) (Int.ofNat (nat_lit 5390280))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 25760)) (Int.ofNat (nat_lit 5277041)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 25343)) (Int.ofNat (nat_lit 5165056))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 24928)) (Int.ofNat (nat_lit 5054319)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 24515)) (Int.ofNat (nat_lit 4944824)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 24104)) (Int.ofNat (nat_lit 4836565))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 23695)) (Int.ofNat (nat_lit 4729536)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 23288)) (Int.ofNat (nat_lit 4623731))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 22883)) (Int.ofNat (nat_lit 4519144)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 22480)) (Int.ofNat (nat_lit 4415769)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 22079)) (Int.ofNat (nat_lit 4313600)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 21680)) (Int.ofNat (nat_lit 4212631)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 21283)) (Int.ofNat (nat_lit 4112856))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 20888)) (Int.ofNat (nat_lit 4014269)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 20495)) (Int.ofNat (nat_lit 3916864)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 20104)) (Int.ofNat (nat_lit 3820635))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 19715)) (Int.ofNat (nat_lit 3725576))))
    (cse_0 (cse_24 (Int.negSucc (nat_lit 19328)) (Int.ofNat (nat_lit 3631681))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 18943)) (Int.ofNat (nat_lit 3538944)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 18560)) (Int.ofNat (nat_lit 3447359)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 18179)) (Int.ofNat (nat_lit 3356920))))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 17800)) (Int.ofNat (nat_lit 3267621)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 17423)) (Int.ofNat (nat_lit 3179456))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 17048)) (Int.ofNat (nat_lit 3092419)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 16675)) (Int.ofNat (nat_lit 3006504)))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 16304)) (Int.ofNat (nat_lit 2921705)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 15935)) (Int.ofNat (nat_lit 2838016))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 15568)) (Int.ofNat (nat_lit 2755431)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 15203)) (Int.ofNat (nat_lit 2673944)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 14840)) (Int.ofNat (nat_lit 2593549)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 14479)) (Int.ofNat (nat_lit 2514240)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 14120)) (Int.ofNat (nat_lit 2436011))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 13763)) (Int.ofNat (nat_lit 2358856)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 13408)) (Int.ofNat (nat_lit 2282769)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 13055))
    (Int.ofNat (nat_lit 2207744))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 12704)) (Int.ofNat (nat_lit 2133775)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 12355)) (Int.ofNat (nat_lit 2060856))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 12008)) (Int.ofNat (nat_lit 1988981)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 11663)) (Int.ofNat (nat_lit 1918144)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 11320)) (Int.ofNat (nat_lit 1848339))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 10979)) (Int.ofNat (nat_lit 1779560)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 10640)) (Int.ofNat (nat_lit 1711801))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 10303)) (Int.ofNat (nat_lit 1645056)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 9968)) (Int.ofNat (nat_lit 1579319)))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 9635)) (Int.ofNat (nat_lit 1514584)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 9304)) (Int.ofNat (nat_lit 1450845))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 8975)) (Int.ofNat (nat_lit 1388096)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 8648)) (Int.ofNat (nat_lit 1326331)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 8323)) (Int.ofNat (nat_lit 1265544)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 8000)) (Int.ofNat (nat_lit 1205729)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 7679)) (Int.ofNat (nat_lit 1146880))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 7360)) (Int.ofNat (nat_lit 1088991)))) (cse_1 (cse_0 (cse_24 (Int.negSucc
    (nat_lit 7043)) (Int.ofNat (nat_lit 1032056)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 6728)) (Int.ofNat (nat_lit 976069))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 6415)) (Int.ofNat (nat_lit 921024)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 6104)) (Int.ofNat (nat_lit 866915))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 5795)) (Int.ofNat (nat_lit 813736)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 5488)) (Int.ofNat (nat_lit 761481)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 5183)) (Int.ofNat (nat_lit 710144)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 4880)) (Int.ofNat (nat_lit 659719)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 4579)) (Int.ofNat (nat_lit 610200))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 4280)) (Int.ofNat (nat_lit 561581)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 3983)) (Int.ofNat (nat_lit 513856)))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 3688)) (Int.ofNat (nat_lit 467019)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 3395)) (Int.ofNat (nat_lit 421064))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 3104)) (Int.ofNat (nat_lit 375985)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 2815)) (Int.ofNat (nat_lit 331776)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 2528)) (Int.ofNat (nat_lit 288431)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 2243)) (Int.ofNat (nat_lit 245944)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 1960)) (Int.ofNat (nat_lit 204309))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 1679))
    (Int.ofNat (nat_lit 163520)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 1400)) (Int.ofNat (nat_lit 123571)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 1123)) (Int.ofNat (nat_lit 84456))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 848)) (Int.ofNat (nat_lit 46169)))) (cse_0 (cse_24 (Int.negSucc (nat_lit 575)) (Int.ofNat (nat_lit 8704))))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 304)) (Int.ofNat (nat_lit 27945)))) (cse_1 (cse_0 (cse_24 (Int.negSucc (nat_lit 35)) (Int.ofNat (nat_lit 63784)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 231)) (Int.ofNat (nat_lit 98819))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 496)) (Int.ofNat (nat_lit 133056)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 759)) (Int.ofNat (nat_lit 166501))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 1020)) (Int.ofNat (nat_lit 199160)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 1279)) (Int.ofNat (nat_lit 231039)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 1536)) (Int.ofNat (nat_lit 262144))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 1791)) (Int.ofNat (nat_lit 292481)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 2044)) (Int.ofNat (nat_lit 322056))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 2295)) (Int.ofNat (nat_lit 350875)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 2544)) (Int.ofNat (nat_lit 378944)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 2791)) (Int.ofNat (nat_lit 406269)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 3036)) (Int.ofNat (nat_lit 432856)))) (cse_0 (cse_24
    (Int.ofNat (nat_lit 3279)) (Int.ofNat (nat_lit 458711))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 3520)) (Int.ofNat (nat_lit 483840)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 3759)) (Int.ofNat (nat_lit 508249)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 3996)) (Int.ofNat (nat_lit 531944))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 4231)) (Int.ofNat (nat_lit 554931)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 4464)) (Int.ofNat (nat_lit 577216))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 4695)) (Int.ofNat (nat_lit 598805)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 4924)) (Int.ofNat (nat_lit 619704)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 5151)) (Int.ofNat (nat_lit 639919))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 5376)) (Int.ofNat (nat_lit 659456)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 5599)) (Int.ofNat (nat_lit 678321))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 5820)) (Int.ofNat (nat_lit 696520)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 6039)) (Int.ofNat (nat_lit 714059)))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 6256)) (Int.ofNat (nat_lit 730944)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 6471)) (Int.ofNat (nat_lit 747181))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 6684)) (Int.ofNat (nat_lit 762776)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 6895)) (Int.ofNat (nat_lit 777735)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 7104)) (Int.ofNat (nat_lit 792064)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 7311))
    (Int.ofNat (nat_lit 805769)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 7516)) (Int.ofNat (nat_lit 818856))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 7719)) (Int.ofNat (nat_lit 831331)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 7920)) (Int.ofNat (nat_lit 843200)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 8119)) (Int.ofNat (nat_lit 854469))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 8316)) (Int.ofNat (nat_lit 865144)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 8511)) (Int.ofNat (nat_lit 875231))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 8704)) (Int.ofNat (nat_lit 884736)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 8895)) (Int.ofNat (nat_lit 893665)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 9084)) (Int.ofNat (nat_lit 902024))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 9271)) (Int.ofNat (nat_lit 909819)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 9456)) (Int.ofNat (nat_lit 917056))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 9639)) (Int.ofNat (nat_lit 923741)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 9820)) (Int.ofNat (nat_lit 929880)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 9999)) (Int.ofNat (nat_lit 935479))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 10176)) (Int.ofNat (nat_lit 940544)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 10351)) (Int.ofNat (nat_lit 945081))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 10524)) (Int.ofNat (nat_lit 949096)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 10695)) (Int.ofNat (nat_lit 952595)))) (cse_0 (cse_24 (Int.ofNat
    (nat_lit 10864)) (Int.ofNat (nat_lit 955584)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 11031)) (Int.ofNat (nat_lit 958069)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 11196)) (Int.ofNat (nat_lit 960056))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 11359)) (Int.ofNat (nat_lit 961551)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 11520)) (Int.ofNat (nat_lit 962560)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 11679)) (Int.ofNat (nat_lit 963089))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 11836)) (Int.ofNat (nat_lit 963144)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 11991)) (Int.ofNat (nat_lit 962731))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 12144)) (Int.ofNat (nat_lit 961856)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 12295)) (Int.ofNat (nat_lit 960525)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 12444)) (Int.ofNat (nat_lit 958744)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 12591)) (Int.ofNat (nat_lit 956519)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 12736)) (Int.ofNat (nat_lit 953856))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 12879)) (Int.ofNat (nat_lit 950761)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 13020)) (Int.ofNat (nat_lit 947240)))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 13159)) (Int.ofNat (nat_lit 943299)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 13296)) (Int.ofNat (nat_lit 938944))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 13431)) (Int.ofNat (nat_lit 934181)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 13564))
    (Int.ofNat (nat_lit 929016)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 13695)) (Int.ofNat (nat_lit 923455)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 13824)) (Int.ofNat (nat_lit 917504)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 13951)) (Int.ofNat (nat_lit 911169))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 14076)) (Int.ofNat (nat_lit 904456)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 14199)) (Int.ofNat (nat_lit 897371)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 14320)) (Int.ofNat (nat_lit 889920))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 14439)) (Int.ofNat (nat_lit 882109)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 14556)) (Int.ofNat (nat_lit 873944))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 14671)) (Int.ofNat (nat_lit 865431)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 14784)) (Int.ofNat (nat_lit 856576)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 14895)) (Int.ofNat (nat_lit 847385))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 15004)) (Int.ofNat (nat_lit 837864)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 15111)) (Int.ofNat (nat_lit 828019))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 15216)) (Int.ofNat (nat_lit 817856)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 15319)) (Int.ofNat (nat_lit 807381)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 15420)) (Int.ofNat (nat_lit 796600))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 15519)) (Int.ofNat (nat_lit 785519)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 15616)) (Int.ofNat (nat_lit 774144)))))
    (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 15711)) (Int.ofNat (nat_lit 762481)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 15804)) (Int.ofNat (nat_lit 750536)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 15895)) (Int.ofNat (nat_lit 738315)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 15984)) (Int.ofNat (nat_lit 725824)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 16071)) (Int.ofNat (nat_lit 713069))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 16156)) (Int.ofNat (nat_lit 700056)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 16239)) (Int.ofNat (nat_lit 686791)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 16320)) (Int.ofNat (nat_lit 673280))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 16399)) (Int.ofNat (nat_lit 659529)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 16476)) (Int.ofNat (nat_lit 645544))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 16551)) (Int.ofNat (nat_lit 631331)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 16624)) (Int.ofNat (nat_lit 616896)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 16695)) (Int.ofNat (nat_lit 602245)))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 16764)) (Int.ofNat (nat_lit 587384)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 16831)) (Int.ofNat (nat_lit 572319))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 16896)) (Int.ofNat (nat_lit 557056)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 16959)) (Int.ofNat (nat_lit 541601)))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17020)) (Int.ofNat (nat_lit 525960)))) (cse_0
    (cse_24 (Int.ofNat (nat_lit 17079)) (Int.ofNat (nat_lit 510139))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17136)) (Int.ofNat (nat_lit 494144)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17191)) (Int.ofNat (nat_lit 477981)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 17244)) (Int.ofNat (nat_lit 461656)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17295)) (Int.ofNat (nat_lit 445175)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 17344)) (Int.ofNat (nat_lit 428544))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17391)) (Int.ofNat (nat_lit 411769)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17436)) (Int.ofNat (nat_lit 394856)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 17479)) (Int.ofNat (nat_lit 377811))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17520)) (Int.ofNat (nat_lit 360640)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 17559)) (Int.ofNat (nat_lit 343349))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17596)) (Int.ofNat (nat_lit 325944)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17631)) (Int.ofNat (nat_lit 308431)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 17664)) (Int.ofNat (nat_lit 290816))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17695)) (Int.ofNat (nat_lit 273105)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 17724)) (Int.ofNat (nat_lit 255304))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17751)) (Int.ofNat (nat_lit 237419)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17776)) (Int.ofNat (nat_lit 219456)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 17799))
    (Int.ofNat (nat_lit 201421))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17820)) (Int.ofNat (nat_lit 183320)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 17839)) (Int.ofNat (nat_lit 165159))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17856)) (Int.ofNat (nat_lit 146944)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17871)) (Int.ofNat (nat_lit 128681)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 17884)) (Int.ofNat (nat_lit 110376)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17895)) (Int.ofNat (nat_lit 92035)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 17904)) (Int.ofNat (nat_lit 73664))))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17911)) (Int.ofNat (nat_lit 55269)))) (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17916)) (Int.ofNat (nat_lit 36856)))) (cse_0 (cse_24 (Int.ofNat (nat_lit 17919)) (Int.ofNat (nat_lit 18431))))))) (cse_1 (cse_1 (cse_0 (cse_24 (Int.ofNat (nat_lit 17920)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_13 (Int.negSucc (nat_lit 14)) (Int.negSucc (nat_lit 2106)) (Int.ofNat (nat_lit 193492))))) (cse_1 (cse_0 (cse_13 (Int.negSucc (nat_lit 10)) (Int.negSucc (nat_lit 774)) (Int.ofNat (nat_lit 0)))) (cse_1 (cse_0 (cse_109 (Int.negSucc (nat_lit 71344)) (Int.ofNat (nat_lit 19220201)))) (cse_0 (cse_109 (Int.negSucc (nat_lit 19152)) (Int.ofNat (nat_lit 2569959)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_109 (Int.negSucc (nat_lit 0)) (Int.ofNat (nat_lit 108927)))) (cse_0 (cse_13 (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 512)) (Int.ofNat (nat_lit 180224)))))
    (cse_1 (cse_0 (cse_13 (Int.ofNat (nat_lit 11)) (Int.ofNat (nat_lit 775)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 163080)) (Int.ofNat (nat_lit 62328933)))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 162319)) (Int.ofNat (nat_lit 61876160)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 161560)) (Int.ofNat (nat_lit 61425667))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 160803)) (Int.ofNat (nat_lit 60977448)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 160048)) (Int.ofNat (nat_lit 60531497)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 159295)) (Int.ofNat (nat_lit 60087808)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 158544)) (Int.ofNat (nat_lit 59646375)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 157795)) (Int.ofNat (nat_lit 59207192))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 157048)) (Int.ofNat (nat_lit 58770253)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 156303)) (Int.ofNat (nat_lit 58335552)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 155560)) (Int.ofNat (nat_lit 57903083))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 154819)) (Int.ofNat (nat_lit 57472840)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 154080)) (Int.ofNat (nat_lit 57044817))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 153343)) (Int.ofNat (nat_lit 56619008)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 152608)) (Int.ofNat (nat_lit 56195407)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 151875)) (Int.ofNat (nat_lit 55774008))))))))) (cse_1 (cse_1
    (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 151144)) (Int.ofNat (nat_lit 55354805)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 150415)) (Int.ofNat (nat_lit 54937792))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 149688)) (Int.ofNat (nat_lit 54522963)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 148963)) (Int.ofNat (nat_lit 54110312)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 148240)) (Int.ofNat (nat_lit 53699833))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 147519)) (Int.ofNat (nat_lit 53291520)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 146800)) (Int.ofNat (nat_lit 52885367))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 146083)) (Int.ofNat (nat_lit 52481368)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 145368)) (Int.ofNat (nat_lit 52079517)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 144655)) (Int.ofNat (nat_lit 51679808)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 143944)) (Int.ofNat (nat_lit 51282235)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 143235)) (Int.ofNat (nat_lit 50886792))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 142528)) (Int.ofNat (nat_lit 50493473)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 141823)) (Int.ofNat (nat_lit 50102272)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 141120)) (Int.ofNat (nat_lit 49713183))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 140419)) (Int.ofNat (nat_lit 49326200)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 139720)) (Int.ofNat (nat_lit 48941317))))) (cse_1 (cse_0 (cse_116
    (Int.negSucc (nat_lit 139023)) (Int.ofNat (nat_lit 48558528)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 138328)) (Int.ofNat (nat_lit 48177827)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 137635)) (Int.ofNat (nat_lit 47799208))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 136944)) (Int.ofNat (nat_lit 47422665)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 136255)) (Int.ofNat (nat_lit 47048192))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 135568)) (Int.ofNat (nat_lit 46675783)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 134883)) (Int.ofNat (nat_lit 46305432)))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 134200)) (Int.ofNat (nat_lit 45937133)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 133519)) (Int.ofNat (nat_lit 45570880))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 132840)) (Int.ofNat (nat_lit 45206667)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 132163)) (Int.ofNat (nat_lit 44844488)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 131488)) (Int.ofNat (nat_lit 44484337)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 130815)) (Int.ofNat (nat_lit 44126208)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 130144)) (Int.ofNat (nat_lit 43770095))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 129475)) (Int.ofNat (nat_lit 43415992)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 128808)) (Int.ofNat (nat_lit 43063893)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 128143)) (Int.ofNat (nat_lit 42713792))))))) (cse_1 (cse_1 (cse_0
    (cse_116 (Int.negSucc (nat_lit 127480)) (Int.ofNat (nat_lit 42365683)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 126819)) (Int.ofNat (nat_lit 42019560))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 126160)) (Int.ofNat (nat_lit 41675417)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 125503)) (Int.ofNat (nat_lit 41333248)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 124848)) (Int.ofNat (nat_lit 40993047))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 124195)) (Int.ofNat (nat_lit 40654808)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 123544)) (Int.ofNat (nat_lit 40318525))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 122895)) (Int.ofNat (nat_lit 39984192)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 122248)) (Int.ofNat (nat_lit 39651803)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 121603)) (Int.ofNat (nat_lit 39321352))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 120960)) (Int.ofNat (nat_lit 38992833)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 120319)) (Int.ofNat (nat_lit 38666240))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 119680)) (Int.ofNat (nat_lit 38341567)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 119043)) (Int.ofNat (nat_lit 38018808)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 118408)) (Int.ofNat (nat_lit 37697957)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 117775)) (Int.ofNat (nat_lit 37379008)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 117144)) (Int.ofNat (nat_lit 37061955))))) (cse_1 (cse_0 (cse_116 (Int.negSucc
    (nat_lit 116515)) (Int.ofNat (nat_lit 36746792)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 115888)) (Int.ofNat (nat_lit 36433513)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 115263)) (Int.ofNat (nat_lit 36122112))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 114640)) (Int.ofNat (nat_lit 35812583)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 114019)) (Int.ofNat (nat_lit 35504920))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 113400)) (Int.ofNat (nat_lit 35199117)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 112783)) (Int.ofNat (nat_lit 34895168)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 112168)) (Int.ofNat (nat_lit 34593067)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 111555)) (Int.ofNat (nat_lit 34292808)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 110944)) (Int.ofNat (nat_lit 33994385))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 110335)) (Int.ofNat (nat_lit 33697792)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 109728)) (Int.ofNat (nat_lit 33403023)))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 109123)) (Int.ofNat (nat_lit 33110072)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 108520)) (Int.ofNat (nat_lit 32818933))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 107919)) (Int.ofNat (nat_lit 32529600)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 107320)) (Int.ofNat (nat_lit 32242067)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 106723)) (Int.ofNat (nat_lit 31956328)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc
    (nat_lit 106128)) (Int.ofNat (nat_lit 31672377)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 105535)) (Int.ofNat (nat_lit 31390208))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 104944)) (Int.ofNat (nat_lit 31109815)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 104355)) (Int.ofNat (nat_lit 30831192)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 103768)) (Int.ofNat (nat_lit 30554333))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 103183)) (Int.ofNat (nat_lit 30279232)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 102600)) (Int.ofNat (nat_lit 30005883))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 102019)) (Int.ofNat (nat_lit 29734280)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 101440)) (Int.ofNat (nat_lit 29464417)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 100863)) (Int.ofNat (nat_lit 29196288))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 100288)) (Int.ofNat (nat_lit 28929887)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 99715)) (Int.ofNat (nat_lit 28665208))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 99144)) (Int.ofNat (nat_lit 28402245)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 98575)) (Int.ofNat (nat_lit 28140992)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 98008)) (Int.ofNat (nat_lit 27881443))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 97443)) (Int.ofNat (nat_lit 27623592)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 96880)) (Int.ofNat (nat_lit 27367433))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 96319)) (Int.ofNat
    (nat_lit 27112960)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 95760)) (Int.ofNat (nat_lit 26860167)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 95203)) (Int.ofNat (nat_lit 26609048)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 94648)) (Int.ofNat (nat_lit 26359597)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 94095)) (Int.ofNat (nat_lit 26111808))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 93544)) (Int.ofNat (nat_lit 25865675)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 92995)) (Int.ofNat (nat_lit 25621192)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 92448)) (Int.ofNat (nat_lit 25378353))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 91903)) (Int.ofNat (nat_lit 25137152)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 91360)) (Int.ofNat (nat_lit 24897583))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 90819)) (Int.ofNat (nat_lit 24659640)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 90280)) (Int.ofNat (nat_lit 24423317)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 89743)) (Int.ofNat (nat_lit 24188608)))))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 89208)) (Int.ofNat (nat_lit 23955507)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 88675)) (Int.ofNat (nat_lit 23724008))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 88144)) (Int.ofNat (nat_lit 23494105)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 87615)) (Int.ofNat (nat_lit 23265792)))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 87088))
    (Int.ofNat (nat_lit 23039063)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 86563)) (Int.ofNat (nat_lit 22813912))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 86040)) (Int.ofNat (nat_lit 22590333)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 85519)) (Int.ofNat (nat_lit 22368320)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 85000)) (Int.ofNat (nat_lit 22147867)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 84483)) (Int.ofNat (nat_lit 21928968)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 83968)) (Int.ofNat (nat_lit 21711617))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 83455)) (Int.ofNat (nat_lit 21495808)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 82944)) (Int.ofNat (nat_lit 21281535)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 82435)) (Int.ofNat (nat_lit 21068792))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 81928)) (Int.ofNat (nat_lit 20857573)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 81423)) (Int.ofNat (nat_lit 20647872))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 80920)) (Int.ofNat (nat_lit 20439683)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 80419)) (Int.ofNat (nat_lit 20233000)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 79920)) (Int.ofNat (nat_lit 20027817))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 79423)) (Int.ofNat (nat_lit 19824128)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 78928)) (Int.ofNat (nat_lit 19621927))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 78435)) (Int.ofNat (nat_lit 19421208))))
    (cse_0 (cse_116 (Int.negSucc (nat_lit 77944)) (Int.ofNat (nat_lit 19221965)))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 77455)) (Int.ofNat (nat_lit 19024192)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 76968)) (Int.ofNat (nat_lit 18827883))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 76483)) (Int.ofNat (nat_lit 18633032)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 76000)) (Int.ofNat (nat_lit 18439633)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 75519)) (Int.ofNat (nat_lit 18247680)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 75040)) (Int.ofNat (nat_lit 18057167)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 74563)) (Int.ofNat (nat_lit 17868088))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 74088)) (Int.ofNat (nat_lit 17680437)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 73615)) (Int.ofNat (nat_lit 17494208)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 73144)) (Int.ofNat (nat_lit 17309395))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 72675)) (Int.ofNat (nat_lit 17125992)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 72208)) (Int.ofNat (nat_lit 16943993))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 71743)) (Int.ofNat (nat_lit 16763392)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 71280)) (Int.ofNat (nat_lit 16584183)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 70819)) (Int.ofNat (nat_lit 16406360)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 70360)) (Int.ofNat (nat_lit 16229917)))) (cse_0 (cse_116
    (Int.negSucc (nat_lit 69903)) (Int.ofNat (nat_lit 16054848))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 69448)) (Int.ofNat (nat_lit 15881147)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 68995)) (Int.ofNat (nat_lit 15708808)))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 68544)) (Int.ofNat (nat_lit 15537825)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 68095)) (Int.ofNat (nat_lit 15368192))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 67648)) (Int.ofNat (nat_lit 15199903)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 67203)) (Int.ofNat (nat_lit 15032952)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 66760)) (Int.ofNat (nat_lit 14867333)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 66319)) (Int.ofNat (nat_lit 14703040)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 65880)) (Int.ofNat (nat_lit 14540067))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 65443)) (Int.ofNat (nat_lit 14378408)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 65008)) (Int.ofNat (nat_lit 14218057)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 64575)) (Int.ofNat (nat_lit 14059008))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 64144)) (Int.ofNat (nat_lit 13901255)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 63715)) (Int.ofNat (nat_lit 13744792))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 63288)) (Int.ofNat (nat_lit 13589613)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 62863)) (Int.ofNat (nat_lit 13435712)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 62440)) (Int.ofNat (nat_lit 13283083)))))))))
    (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 62019)) (Int.ofNat (nat_lit 13131720)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 61600)) (Int.ofNat (nat_lit 12981617))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 61183)) (Int.ofNat (nat_lit 12832768)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 60768)) (Int.ofNat (nat_lit 12685167)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 60355)) (Int.ofNat (nat_lit 12538808))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 59944)) (Int.ofNat (nat_lit 12393685)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 59535)) (Int.ofNat (nat_lit 12249792))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 59128)) (Int.ofNat (nat_lit 12107123)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 58723)) (Int.ofNat (nat_lit 11965672)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 58320)) (Int.ofNat (nat_lit 11825433)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 57919)) (Int.ofNat (nat_lit 11686400)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 57520)) (Int.ofNat (nat_lit 11548567))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 57123)) (Int.ofNat (nat_lit 11411928)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 56728)) (Int.ofNat (nat_lit 11276477)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 56335)) (Int.ofNat (nat_lit 11142208))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 55944)) (Int.ofNat (nat_lit 11009115)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 55555)) (Int.ofNat (nat_lit 10877192))))) (cse_1 (cse_0 (cse_116 (Int.negSucc
    (nat_lit 55168)) (Int.ofNat (nat_lit 10746433)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 54783)) (Int.ofNat (nat_lit 10616832)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 54400)) (Int.ofNat (nat_lit 10488383))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 54019)) (Int.ofNat (nat_lit 10361080)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 53640)) (Int.ofNat (nat_lit 10234917))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 53263)) (Int.ofNat (nat_lit 10109888)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 52888)) (Int.ofNat (nat_lit 9985987)))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 52515)) (Int.ofNat (nat_lit 9863208)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 52144)) (Int.ofNat (nat_lit 9741545))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 51775)) (Int.ofNat (nat_lit 9620992)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 51408)) (Int.ofNat (nat_lit 9501543)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 51043)) (Int.ofNat (nat_lit 9383192)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 50680)) (Int.ofNat (nat_lit 9265933)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 50319)) (Int.ofNat (nat_lit 9149760))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 49960)) (Int.ofNat (nat_lit 9034667)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 49603)) (Int.ofNat (nat_lit 8920648)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 49248)) (Int.ofNat (nat_lit 8807697))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 48895))
    (Int.ofNat (nat_lit 8695808)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 48544)) (Int.ofNat (nat_lit 8584975))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 48195)) (Int.ofNat (nat_lit 8475192)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 47848)) (Int.ofNat (nat_lit 8366453)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 47503)) (Int.ofNat (nat_lit 8258752))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 47160)) (Int.ofNat (nat_lit 8152083)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 46819)) (Int.ofNat (nat_lit 8046440))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 46480)) (Int.ofNat (nat_lit 7941817)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 46143)) (Int.ofNat (nat_lit 7838208)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 45808)) (Int.ofNat (nat_lit 7735607))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 45475)) (Int.ofNat (nat_lit 7634008)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 45144)) (Int.ofNat (nat_lit 7533405))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 44815)) (Int.ofNat (nat_lit 7433792)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 44488)) (Int.ofNat (nat_lit 7335163)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 44163)) (Int.ofNat (nat_lit 7237512)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 43840)) (Int.ofNat (nat_lit 7140833)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 43519)) (Int.ofNat (nat_lit 7045120))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 43200)) (Int.ofNat (nat_lit 6950367)))) (cse_1 (cse_0 (cse_116
    (Int.negSucc (nat_lit 42883)) (Int.ofNat (nat_lit 6856568)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 42568)) (Int.ofNat (nat_lit 6763717))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 42255)) (Int.ofNat (nat_lit 6671808)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 41944)) (Int.ofNat (nat_lit 6580835))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 41635)) (Int.ofNat (nat_lit 6490792)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 41328)) (Int.ofNat (nat_lit 6401673)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 41023)) (Int.ofNat (nat_lit 6313472)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 40720)) (Int.ofNat (nat_lit 6226183)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 40419)) (Int.ofNat (nat_lit 6139800))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 40120)) (Int.ofNat (nat_lit 6054317)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 39823)) (Int.ofNat (nat_lit 5969728)))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 39528)) (Int.ofNat (nat_lit 5886027)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 39235)) (Int.ofNat (nat_lit 5803208))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 38944)) (Int.ofNat (nat_lit 5721265)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 38655)) (Int.ofNat (nat_lit 5640192)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 38368)) (Int.ofNat (nat_lit 5559983)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 38083)) (Int.ofNat (nat_lit 5480632)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 37800)) (Int.ofNat
    (nat_lit 5402133))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 37519)) (Int.ofNat (nat_lit 5324480)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 37240)) (Int.ofNat (nat_lit 5247667)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 36963)) (Int.ofNat (nat_lit 5171688))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 36688)) (Int.ofNat (nat_lit 5096537)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 36415)) (Int.ofNat (nat_lit 5022208))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 36144)) (Int.ofNat (nat_lit 4948695)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 35875)) (Int.ofNat (nat_lit 4875992)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 35608)) (Int.ofNat (nat_lit 4804093))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 35343)) (Int.ofNat (nat_lit 4732992)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 35080)) (Int.ofNat (nat_lit 4662683))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 34819)) (Int.ofNat (nat_lit 4593160)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 34560)) (Int.ofNat (nat_lit 4524417)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 34303)) (Int.ofNat (nat_lit 4456448))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 34048)) (Int.ofNat (nat_lit 4389247)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 33795)) (Int.ofNat (nat_lit 4322808))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 33544)) (Int.ofNat (nat_lit 4257125)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 33295)) (Int.ofNat (nat_lit 4192192)))) (cse_0 (cse_116 (Int.negSucc
    (nat_lit 33048)) (Int.ofNat (nat_lit 4128003)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 32803)) (Int.ofNat (nat_lit 4064552)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 32560)) (Int.ofNat (nat_lit 4001833))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 32319)) (Int.ofNat (nat_lit 3939840)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 32080)) (Int.ofNat (nat_lit 3878567)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 31843)) (Int.ofNat (nat_lit 3818008))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 31608)) (Int.ofNat (nat_lit 3758157)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 31375)) (Int.ofNat (nat_lit 3699008))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 31144)) (Int.ofNat (nat_lit 3640555)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 30915)) (Int.ofNat (nat_lit 3582792)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 30688)) (Int.ofNat (nat_lit 3525713)))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 30463)) (Int.ofNat (nat_lit 3469312)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 30240)) (Int.ofNat (nat_lit 3413583))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 30019)) (Int.ofNat (nat_lit 3358520)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 29800)) (Int.ofNat (nat_lit 3304117)))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 29583)) (Int.ofNat (nat_lit 3250368)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 29368)) (Int.ofNat (nat_lit 3197267))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 29155))
    (Int.ofNat (nat_lit 3144808)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 28944)) (Int.ofNat (nat_lit 3092985)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 28735)) (Int.ofNat (nat_lit 3041792)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 28528)) (Int.ofNat (nat_lit 2991223)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 28323)) (Int.ofNat (nat_lit 2941272))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 28120)) (Int.ofNat (nat_lit 2891933)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 27919)) (Int.ofNat (nat_lit 2843200)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 27720)) (Int.ofNat (nat_lit 2795067))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 27523)) (Int.ofNat (nat_lit 2747528)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 27328)) (Int.ofNat (nat_lit 2700577))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 27135)) (Int.ofNat (nat_lit 2654208)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 26944)) (Int.ofNat (nat_lit 2608415)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 26755)) (Int.ofNat (nat_lit 2563192))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 26568)) (Int.ofNat (nat_lit 2518533)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 26383)) (Int.ofNat (nat_lit 2474432))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 26200)) (Int.ofNat (nat_lit 2430883)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 26019)) (Int.ofNat (nat_lit 2387880)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 25840)) (Int.ofNat (nat_lit 2345417))))))) (cse_1 (cse_1
    (cse_0 (cse_116 (Int.negSucc (nat_lit 25663)) (Int.ofNat (nat_lit 2303488)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 25488)) (Int.ofNat (nat_lit 2262087))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 25315)) (Int.ofNat (nat_lit 2221208)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 25144)) (Int.ofNat (nat_lit 2180845)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 24975)) (Int.ofNat (nat_lit 2140992)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 24808)) (Int.ofNat (nat_lit 2101643)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 24643)) (Int.ofNat (nat_lit 2062792))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 24480)) (Int.ofNat (nat_lit 2024433)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 24319)) (Int.ofNat (nat_lit 1986560)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 24160)) (Int.ofNat (nat_lit 1949167))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 24003)) (Int.ofNat (nat_lit 1912248)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 23848)) (Int.ofNat (nat_lit 1875797))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 23695)) (Int.ofNat (nat_lit 1839808)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 23544)) (Int.ofNat (nat_lit 1804275)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 23395)) (Int.ofNat (nat_lit 1769192)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 23248)) (Int.ofNat (nat_lit 1734553)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 23103)) (Int.ofNat (nat_lit 1700352))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 22960))
    (Int.ofNat (nat_lit 1666583)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 22819)) (Int.ofNat (nat_lit 1633240)))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 22680)) (Int.ofNat (nat_lit 1600317)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 22543)) (Int.ofNat (nat_lit 1567808))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 22408)) (Int.ofNat (nat_lit 1535707)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 22275)) (Int.ofNat (nat_lit 1504008)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 22144)) (Int.ofNat (nat_lit 1472705)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 22015)) (Int.ofNat (nat_lit 1441792)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 21888)) (Int.ofNat (nat_lit 1411263))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 21763)) (Int.ofNat (nat_lit 1381112)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 21640)) (Int.ofNat (nat_lit 1351333)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 21519)) (Int.ofNat (nat_lit 1321920))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 21400)) (Int.ofNat (nat_lit 1292867)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 21283)) (Int.ofNat (nat_lit 1264168))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 21168)) (Int.ofNat (nat_lit 1235817)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 21055)) (Int.ofNat (nat_lit 1207808)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 20944)) (Int.ofNat (nat_lit 1180135))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 20835)) (Int.ofNat (nat_lit 1152792)))) (cse_0
    (cse_116 (Int.negSucc (nat_lit 20728)) (Int.ofNat (nat_lit 1125773))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 20623)) (Int.ofNat (nat_lit 1099072)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 20520)) (Int.ofNat (nat_lit 1072683)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 20419)) (Int.ofNat (nat_lit 1046600))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 20320)) (Int.ofNat (nat_lit 1020817)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 20223)) (Int.ofNat (nat_lit 995328))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 20128)) (Int.ofNat (nat_lit 970127)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 20035)) (Int.ofNat (nat_lit 945208)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 19944)) (Int.ofNat (nat_lit 920565)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 19855)) (Int.ofNat (nat_lit 896192)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 19768)) (Int.ofNat (nat_lit 872083))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 19683)) (Int.ofNat (nat_lit 848232)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 19600)) (Int.ofNat (nat_lit 824633)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 19519)) (Int.ofNat (nat_lit 801280))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 19440)) (Int.ofNat (nat_lit 778167)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 19363)) (Int.ofNat (nat_lit 755288))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 19288)) (Int.ofNat (nat_lit 732637)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 19215)) (Int.ofNat (nat_lit 710208))))
    (cse_0 (cse_116 (Int.negSucc (nat_lit 19144)) (Int.ofNat (nat_lit 687995))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 19075)) (Int.ofNat (nat_lit 665992)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 19008)) (Int.ofNat (nat_lit 644193))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18943)) (Int.ofNat (nat_lit 622592)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 18880)) (Int.ofNat (nat_lit 601183)))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18819)) (Int.ofNat (nat_lit 579960)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 18760)) (Int.ofNat (nat_lit 558917))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18703)) (Int.ofNat (nat_lit 538048)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18648)) (Int.ofNat (nat_lit 517347)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 18595)) (Int.ofNat (nat_lit 496808)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18544)) (Int.ofNat (nat_lit 476425)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 18495)) (Int.ofNat (nat_lit 456192))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18448)) (Int.ofNat (nat_lit 436103)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18403)) (Int.ofNat (nat_lit 416152)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 18360)) (Int.ofNat (nat_lit 396333))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18319)) (Int.ofNat (nat_lit 376640)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 18280)) (Int.ofNat (nat_lit 357067))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18243))
    (Int.ofNat (nat_lit 337608)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18208)) (Int.ofNat (nat_lit 318257)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 18175)) (Int.ofNat (nat_lit 299008))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18144)) (Int.ofNat (nat_lit 279855)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 18115)) (Int.ofNat (nat_lit 260792))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18088)) (Int.ofNat (nat_lit 241813)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18063)) (Int.ofNat (nat_lit 222912)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 18040)) (Int.ofNat (nat_lit 204083))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 18019)) (Int.ofNat (nat_lit 185320)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 18000)) (Int.ofNat (nat_lit 166617))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 17983)) (Int.ofNat (nat_lit 147968)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 17968)) (Int.ofNat (nat_lit 129367)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 17955)) (Int.ofNat (nat_lit 110808)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 17944)) (Int.ofNat (nat_lit 92285)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 17935)) (Int.ofNat (nat_lit 73792))))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 17928)) (Int.ofNat (nat_lit 55323)))) (cse_1 (cse_0 (cse_116 (Int.negSucc (nat_lit 17923)) (Int.ofNat (nat_lit 36872)))) (cse_0 (cse_116 (Int.negSucc (nat_lit 17920)) (Int.ofNat (nat_lit 18433))))))) (cse_1 (cse_1 (cse_0 (cse_116 (Int.negSucc
    (nat_lit 17919)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_13 (Int.ofNat (nat_lit 20)) (Int.negSucc (nat_lit 20831)) (Int.ofNat (nat_lit 353152))))) (cse_1 (cse_0 (cse_13 (Int.ofNat (nat_lit 25)) (Int.negSucc (nat_lit 36673)) (Int.ofNat (nat_lit 4017221)))) (cse_1 (cse_0 (cse_51 (Int.negSucc (nat_lit 75263)) (Int.ofNat (nat_lit 15745024)))) (cse_0 (cse_51 (Int.negSucc (nat_lit 30719)) (Int.ofNat (nat_lit 1359872)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_117 (Int.negSucc (nat_lit 88074)) (Int.ofNat (nat_lit 20735036)))) (cse_0 (cse_117 (Int.negSucc (nat_lit 42735)) (Int.ofNat (nat_lit 4700143))))) (cse_1 (cse_0 (cse_13 (Int.ofNat (nat_lit 35)) (Int.negSucc (nat_lit 30476)) (Int.ofNat (nat_lit 237158)))) (cse_0 (cse_33 (Int.negSucc (nat_lit 74376)) (Int.ofNat (nat_lit 12781467)))))) (cse_1 (cse_1 (cse_0 (cse_33 (Int.negSucc (nat_lit 64159)) (Int.ofNat (nat_lit 9154432)))) (cse_0 (cse_33 (Int.negSucc (nat_lit 42399)) (Int.ofNat (nat_lit 1429632))))) (cse_1 (cse_0 (cse_13 (Int.ofNat (nat_lit 65)) (Int.negSucc (nat_lit 48634)) (Int.ofNat (nat_lit 0)))) (cse_1 (cse_0 (cse_13 (Int.ofNat (nat_lit 68)) (Int.negSucc (nat_lit 61439)) (Int.ofNat (nat_lit 6541696)))) (cse_0 (cse_13 (Int.ofNat (nat_lit 70)) (Int.negSucc (nat_lit 63432)) (Int.ofNat (nat_lit 7096059)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_66 (Int.negSucc (nat_lit 99624)) (Int.ofNat (nat_lit 20867140)))) (cse_0 (cse_66 (Int.negSucc (nat_lit 69048)) (Int.ofNat (nat_lit 8834896))))) (cse_1 (cse_0 (cse_13 (Int.ofNat (nat_lit 80))
    (Int.negSucc (nat_lit 69119)) (Int.ofNat (nat_lit 8519680)))) (cse_1 (cse_0 (cse_13 (Int.ofNat (nat_lit 92)) (Int.negSucc (nat_lit 114703)) (Int.ofNat (nat_lit 27480384)))) (cse_0 (cse_13 (Int.ofNat (nat_lit 93)) (Int.negSucc (nat_lit 62814)) (Int.ofNat (nat_lit 2956096))))))) (cse_1 (cse_1 (cse_0 (cse_13 (Int.ofNat (nat_lit 100)) (Int.negSucc (nat_lit 77311)) (Int.ofNat (nat_lit 11560832)))) (cse_0 (cse_113 (Int.negSucc (nat_lit 135679)) (Int.ofNat (nat_lit 39845888))))) (cse_1 (cse_0 (cse_113 (Int.negSucc (nat_lit 77311)) (Int.ofNat (nat_lit 11829248)))) (cse_1 (cse_0 (cse_3 (Int.negSucc (nat_lit 107)) (Int.negSucc (nat_lit 5831)) (Int.ofNat (nat_lit 15746400)))) (cse_0 (cse_3 (Int.negSucc (nat_lit 95)) (Int.ofNat (nat_lit 25088)) (Int.ofNat (nat_lit 140192))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_69 (Int.negSucc (nat_lit 44963)) (Int.ofNat (nat_lit 19377280)))) (cse_0 (cse_69 (Int.ofNat (nat_lit 25180)) (Int.ofNat (nat_lit 0))))) (cse_1 (cse_0 (cse_3 (Int.negSucc (nat_lit 47)) (Int.ofNat (nat_lit 14048)) (Int.ofNat (nat_lit 1345600)))) (cse_1 (cse_0 (cse_3 (Int.negSucc (nat_lit 27)) (Int.ofNat (nat_lit 13016)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_3 (Int.negSucc (nat_lit 23)) (Int.ofNat (nat_lit 10112)) (Int.ofNat (nat_lit 352304))))))) (cse_1 (cse_1 (cse_0 (cse_95 (Int.ofNat (nat_lit 188)) (Int.ofNat (nat_lit 18224)))) (cse_0 (cse_95 (Int.ofNat (nat_lit 4472)) (Int.ofNat (nat_lit 231200))))) (cse_1 (cse_0 (cse_3 (Int.negSucc (nat_lit 7)) (Int.negSucc (nat_lit 283))
    (Int.ofNat (nat_lit 0)))) (cse_1 (cse_0 (cse_80 (Int.negSucc (nat_lit 2915)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_80 (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_80 (Int.ofNat (nat_lit 2916)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_3 (Int.ofNat (nat_lit 8)) (Int.ofNat (nat_lit 284)) (Int.ofNat (nat_lit 0))))) (cse_1 (cse_0 (cse_57 (Int.negSucc (nat_lit 19307)) (Int.ofNat (nat_lit 1430000)))) (cse_1 (cse_0 (cse_57 (Int.negSucc (nat_lit 13015)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_3 (Int.ofNat (nat_lit 32)) (Int.negSucc (nat_lit 25987)) (Int.ofNat (nat_lit 2630752))))))) (cse_1 (cse_1 (cse_0 (cse_34 (Int.negSucc (nat_lit 84887)) (Int.ofNat (nat_lit 21683376)))) (cse_0 (cse_34 (Int.negSucc (nat_lit 31427)) (Int.ofNat (nat_lit 3720816))))) (cse_1 (cse_0 (cse_34 (Int.negSucc (nat_lit 17963)) (Int.ofNat (nat_lit 803088)))) (cse_1 (cse_0 (cse_34 (Int.negSucc (nat_lit 15875)) (Int.ofNat (nat_lit 151632)))) (cse_0 (cse_3 (Int.ofNat (nat_lit 44)) (Int.negSucc (nat_lit 30891)) (Int.ofNat (nat_lit 3351792))))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_97 (Int.negSucc (nat_lit 65135)) (Int.ofNat (nat_lit 13248784)))) (cse_0 (cse_97 (Int.negSucc (nat_lit 24091)) (Int.ofNat (nat_lit 1009728))))) (cse_1 (cse_0 (cse_3 (Int.ofNat (nat_lit 72)) (Int.negSucc (nat_lit 32399)) (Int.ofNat (nat_lit 3942432)))) (cse_0 (cse_3 (Int.ofNat (nat_lit 80)) (Int.negSucc (nat_lit 25179)) (Int.ofNat (nat_lit 0)))))) (cse_1 (cse_1 (cse_0
    (cse_89 (Int.negSucc (nat_lit 148715)) (Int.ofNat (nat_lit 55112400)))) (cse_0 (cse_89 (Int.negSucc (nat_lit 102059)) (Int.ofNat (nat_lit 33697296))))) (cse_1 (cse_0 (cse_10 (Int.negSucc (nat_lit 102)) (Int.negSucc (nat_lit 61263)) (Int.ofNat (nat_lit 24316523)))) (cse_1 (cse_0 (cse_10 (Int.negSucc (nat_lit 94)) (Int.negSucc (nat_lit 3404)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_84 (Int.negSucc (nat_lit 143496)) (Int.ofNat (nat_lit 61338701)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_84 (Int.negSucc (nat_lit 8)) (Int.ofNat (nat_lit 390285)))) (cse_0 (cse_10 (Int.negSucc (nat_lit 63)) (Int.negSucc (nat_lit 6480)) (Int.ofNat (nat_lit 3051175))))) (cse_1 (cse_0 (cse_10 (Int.negSucc (nat_lit 58)) (Int.negSucc (nat_lit 3920)) (Int.ofNat (nat_lit 2276340)))) (cse_1 (cse_0 (cse_10 (Int.negSucc (nat_lit 57)) (Int.ofNat (nat_lit 3015)) (Int.ofNat (nat_lit 1087653)))) (cse_0 (cse_10 (Int.negSucc (nat_lit 22)) (Int.negSucc (nat_lit 603)) (Int.ofNat (nat_lit 224273))))))) (cse_1 (cse_1 (cse_0 (cse_10 (Int.negSucc (nat_lit 15)) (Int.ofNat (nat_lit 383)) (Int.ofNat (nat_lit 64001)))) (cse_0 (cse_10 (Int.negSucc (nat_lit 13)) (Int.ofNat (nat_lit 639)) (Int.ofNat (nat_lit 42135))))) (cse_1 (cse_0 (cse_10 (Int.negSucc (nat_lit 10)) (Int.ofNat (nat_lit 1067)) (Int.ofNat (nat_lit 35090)))) (cse_1 (cse_0 (cse_10 (Int.negSucc (nat_lit 6)) (Int.ofNat (nat_lit 599)) (Int.ofNat (nat_lit 20086)))) (cse_0 (cse_10 (Int.negSucc (nat_lit 5)) (Int.ofNat (nat_lit 71)) (Int.ofNat (nat_lit 3925))))))))) (cse_1 (cse_1
    (cse_1 (cse_1 (cse_0 (cse_10 (Int.negSucc (nat_lit 3)) (Int.negSucc (nat_lit 192)) (Int.ofNat (nat_lit 433)))) (cse_0 (cse_10 (Int.negSucc (nat_lit 2)) (Int.ofNat (nat_lit 551)) (Int.ofNat (nat_lit 17848))))) (cse_1 (cse_0 (cse_101 (Int.negSucc (nat_lit 25824)) (Int.ofNat (nat_lit 4190921)))) (cse_1 (cse_0 (cse_101 (Int.ofNat (nat_lit 215)) (Int.ofNat (nat_lit 11501)))) (cse_0 (cse_10 (Int.ofNat (nat_lit 4)) (Int.ofNat (nat_lit 71)) (Int.ofNat (nat_lit 605))))))) (cse_1 (cse_1 (cse_0 (cse_10 (Int.ofNat (nat_lit 5)) (Int.ofNat (nat_lit 63)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_10 (Int.ofNat (nat_lit 76)) (Int.negSucc (nat_lit 39240)) (Int.ofNat (nat_lit 9088085))))) (cse_1 (cse_0 (cse_10 (Int.ofNat (nat_lit 81)) (Int.negSucc (nat_lit 19395)) (Int.ofNat (nat_lit 5708125)))) (cse_1 (cse_0 (cse_58 (Int.negSucc (nat_lit 30843)) (Int.ofNat (nat_lit 9664025)))) (cse_0 (cse_58 (Int.negSucc (nat_lit 7176)) (Int.ofNat (nat_lit 4622954)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_42 (Int.negSucc (nat_lit 104163)) (Int.ofNat (nat_lit 36741376)))) (cse_0 (cse_42 (Int.negSucc (nat_lit 65187)) (Int.ofNat (nat_lit 17565184))))) (cse_1 (cse_0 (cse_6 (Int.negSucc (nat_lit 109)) (Int.negSucc (nat_lit 37659)) (Int.ofNat (nat_lit 0)))) (cse_1 (cse_0 (cse_6 (Int.negSucc (nat_lit 93)) (Int.negSucc (nat_lit 33083)) (Int.ofNat (nat_lit 6281216)))) (cse_0 (cse_22 (Int.negSucc (nat_lit 101655)) (Int.ofNat (nat_lit 33645448))))))) (cse_1 (cse_1 (cse_0 (cse_22 (Int.negSucc (nat_lit 8835)) (Int.ofNat (nat_lit 539648))))
    (cse_0 (cse_99 (Int.negSucc (nat_lit 51299)) (Int.ofNat (nat_lit 12481280))))) (cse_1 (cse_0 (cse_99 (Int.negSucc (nat_lit 7283)) (Int.ofNat (nat_lit 861056)))) (cse_1 (cse_0 (cse_6 (Int.negSucc (nat_lit 21)) (Int.negSucc (nat_lit 2363)) (Int.ofNat (nat_lit 189440)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 163075)) (Int.ofNat (nat_lit 65881088)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 161463)) (Int.ofNat (nat_lit 64906920)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 159859)) (Int.ofNat (nat_lit 63942400))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 158263)) (Int.ofNat (nat_lit 62987480)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 156675)) (Int.ofNat (nat_lit 62042112)))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 155095)) (Int.ofNat (nat_lit 61106248)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 153523)) (Int.ofNat (nat_lit 60179840))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 151959)) (Int.ofNat (nat_lit 59262840)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 150403)) (Int.ofNat (nat_lit 58355200)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 148855)) (Int.ofNat (nat_lit 57456872)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 147315)) (Int.ofNat (nat_lit 56567808)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 145783)) (Int.ofNat (nat_lit 55687960))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 144259)) (Int.ofNat (nat_lit 54817280)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 142743)) (Int.ofNat (nat_lit 53955720)))) (cse_0
    (cse_93 (Int.negSucc (nat_lit 141235)) (Int.ofNat (nat_lit 53103232))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 139735)) (Int.ofNat (nat_lit 52259768)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 138243)) (Int.ofNat (nat_lit 51425280))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 136759)) (Int.ofNat (nat_lit 50599720)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 135283)) (Int.ofNat (nat_lit 49783040)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 133815)) (Int.ofNat (nat_lit 48975192))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 132355)) (Int.ofNat (nat_lit 48176128)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 130903)) (Int.ofNat (nat_lit 47385800))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 129459)) (Int.ofNat (nat_lit 46604160)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 128023)) (Int.ofNat (nat_lit 45831160)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 126595)) (Int.ofNat (nat_lit 45066752))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 125175)) (Int.ofNat (nat_lit 44310888)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 123763)) (Int.ofNat (nat_lit 43563520))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 122359)) (Int.ofNat (nat_lit 42824600)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 120963)) (Int.ofNat (nat_lit 42094080)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 119575)) (Int.ofNat (nat_lit 41371912)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 118195)) (Int.ofNat (nat_lit 40658048)))) (cse_0 (cse_93 (Int.negSucc
    (nat_lit 116823)) (Int.ofNat (nat_lit 39952440))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 115459)) (Int.ofNat (nat_lit 39255040)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 114103)) (Int.ofNat (nat_lit 38565800)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 112755)) (Int.ofNat (nat_lit 37884672))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 111415)) (Int.ofNat (nat_lit 37211608)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 110083)) (Int.ofNat (nat_lit 36546560))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 108759)) (Int.ofNat (nat_lit 35889480)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 107443)) (Int.ofNat (nat_lit 35240320)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 106135)) (Int.ofNat (nat_lit 34599032))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 104835)) (Int.ofNat (nat_lit 33965568)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 103543)) (Int.ofNat (nat_lit 33339880))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 102259)) (Int.ofNat (nat_lit 32721920)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 100983)) (Int.ofNat (nat_lit 32111640)))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 99715)) (Int.ofNat (nat_lit 31508992)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 98455)) (Int.ofNat (nat_lit 30913928))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 97203)) (Int.ofNat (nat_lit 30326400)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 95959)) (Int.ofNat (nat_lit 29746360)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 94723)) (Int.ofNat
    (nat_lit 29173760)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 93495)) (Int.ofNat (nat_lit 28608552)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 92275)) (Int.ofNat (nat_lit 28050688))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 91063)) (Int.ofNat (nat_lit 27500120)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 89859)) (Int.ofNat (nat_lit 26956800)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 88663)) (Int.ofNat (nat_lit 26420680))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 87475)) (Int.ofNat (nat_lit 25891712)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 86295)) (Int.ofNat (nat_lit 25369848))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 85123)) (Int.ofNat (nat_lit 24855040)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 83959)) (Int.ofNat (nat_lit 24347240)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 82803)) (Int.ofNat (nat_lit 23846400))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 81655)) (Int.ofNat (nat_lit 23352472)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 80515)) (Int.ofNat (nat_lit 22865408))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 79383)) (Int.ofNat (nat_lit 22385160)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 78259)) (Int.ofNat (nat_lit 21911680)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 77143)) (Int.ofNat (nat_lit 21444920))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 76035)) (Int.ofNat (nat_lit 20984832)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 74935)) (Int.ofNat (nat_lit 20531368))))) (cse_1 (cse_0 (cse_93
    (Int.negSucc (nat_lit 73843)) (Int.ofNat (nat_lit 20084480)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 72759)) (Int.ofNat (nat_lit 19644120)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 71683)) (Int.ofNat (nat_lit 19210240)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 70615)) (Int.ofNat (nat_lit 18782792)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 69555)) (Int.ofNat (nat_lit 18361728))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 68503)) (Int.ofNat (nat_lit 17947000)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 67459)) (Int.ofNat (nat_lit 17538560)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 66423)) (Int.ofNat (nat_lit 17136360))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 65395)) (Int.ofNat (nat_lit 16740352)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 64375)) (Int.ofNat (nat_lit 16350488))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 63363)) (Int.ofNat (nat_lit 15966720)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 62359)) (Int.ofNat (nat_lit 15589000)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 61363)) (Int.ofNat (nat_lit 15217280)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 60375)) (Int.ofNat (nat_lit 14851512)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 59395)) (Int.ofNat (nat_lit 14491648))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 58423)) (Int.ofNat (nat_lit 14137640)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 57459)) (Int.ofNat (nat_lit 13789440)))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 56503)) (Int.ofNat
    (nat_lit 13447000)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 55555)) (Int.ofNat (nat_lit 13110272))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 54615)) (Int.ofNat (nat_lit 12779208)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 53683)) (Int.ofNat (nat_lit 12453760)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 52759)) (Int.ofNat (nat_lit 12133880)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 51843)) (Int.ofNat (nat_lit 11819520)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 50935)) (Int.ofNat (nat_lit 11510632))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 50035)) (Int.ofNat (nat_lit 11207168)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 49143)) (Int.ofNat (nat_lit 10909080)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 48259)) (Int.ofNat (nat_lit 10616320))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 47383)) (Int.ofNat (nat_lit 10328840)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 46515)) (Int.ofNat (nat_lit 10046592))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 45655)) (Int.ofNat (nat_lit 9769528)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 44803)) (Int.ofNat (nat_lit 9497600)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 43959)) (Int.ofNat (nat_lit 9230760))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 43123)) (Int.ofNat (nat_lit 8968960)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 42295)) (Int.ofNat (nat_lit 8712152))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 41475)) (Int.ofNat (nat_lit 8460288)))) (cse_1 (cse_0 (cse_93 (Int.negSucc
    (nat_lit 40663)) (Int.ofNat (nat_lit 8213320)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 39859)) (Int.ofNat (nat_lit 7971200))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 39063)) (Int.ofNat (nat_lit 7733880)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 38275)) (Int.ofNat (nat_lit 7501312))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 37495)) (Int.ofNat (nat_lit 7273448)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 36723)) (Int.ofNat (nat_lit 7050240)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 35959)) (Int.ofNat (nat_lit 6831640)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 35203)) (Int.ofNat (nat_lit 6617600)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 34455)) (Int.ofNat (nat_lit 6408072))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 33715)) (Int.ofNat (nat_lit 6203008)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 32983)) (Int.ofNat (nat_lit 6002360)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 32259)) (Int.ofNat (nat_lit 5806080))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 31543)) (Int.ofNat (nat_lit 5614120)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 30835)) (Int.ofNat (nat_lit 5426432))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 30135)) (Int.ofNat (nat_lit 5242968)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 29443)) (Int.ofNat (nat_lit 5063680)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 28759)) (Int.ofNat (nat_lit 4888520)))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 28083)) (Int.ofNat (nat_lit 4717440))))
    (cse_0 (cse_93 (Int.negSucc (nat_lit 27415)) (Int.ofNat (nat_lit 4550392))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 26755)) (Int.ofNat (nat_lit 4387328)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 26103)) (Int.ofNat (nat_lit 4228200)))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 25459)) (Int.ofNat (nat_lit 4072960)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 24823)) (Int.ofNat (nat_lit 3921560))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 24195)) (Int.ofNat (nat_lit 3773952)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 23575)) (Int.ofNat (nat_lit 3630088)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 22963)) (Int.ofNat (nat_lit 3489920)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 22359)) (Int.ofNat (nat_lit 3353400)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 21763)) (Int.ofNat (nat_lit 3220480))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 21175)) (Int.ofNat (nat_lit 3091112)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 20595)) (Int.ofNat (nat_lit 2965248)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 20023)) (Int.ofNat (nat_lit 2842840))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 19459)) (Int.ofNat (nat_lit 2723840)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 18903)) (Int.ofNat (nat_lit 2608200))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 18355)) (Int.ofNat (nat_lit 2495872)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 17815)) (Int.ofNat (nat_lit 2386808)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 17283)) (Int.ofNat (nat_lit 2280960)))))))))
    (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 16759)) (Int.ofNat (nat_lit 2178280)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 16243)) (Int.ofNat (nat_lit 2078720))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 15735)) (Int.ofNat (nat_lit 1982232)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 15235)) (Int.ofNat (nat_lit 1888768)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 14743)) (Int.ofNat (nat_lit 1798280))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 14259)) (Int.ofNat (nat_lit 1710720)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 13783)) (Int.ofNat (nat_lit 1626040))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 13315)) (Int.ofNat (nat_lit 1544192)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 12855)) (Int.ofNat (nat_lit 1465128)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 12403)) (Int.ofNat (nat_lit 1388800)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 11959)) (Int.ofNat (nat_lit 1315160)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 11523)) (Int.ofNat (nat_lit 1244160))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 11095)) (Int.ofNat (nat_lit 1175752)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 10675)) (Int.ofNat (nat_lit 1109888)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 10263)) (Int.ofNat (nat_lit 1046520))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 9859)) (Int.ofNat (nat_lit 985600)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 9463)) (Int.ofNat (nat_lit 927080))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 9075)) (Int.ofNat (nat_lit 870912))))
    (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 8695)) (Int.ofNat (nat_lit 817048)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 8323)) (Int.ofNat (nat_lit 765440)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 7959)) (Int.ofNat (nat_lit 716040)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 7603)) (Int.ofNat (nat_lit 668800))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 7255)) (Int.ofNat (nat_lit 623672)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 6915)) (Int.ofNat (nat_lit 580608)))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 6583)) (Int.ofNat (nat_lit 539560)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 6259)) (Int.ofNat (nat_lit 500480))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 5943)) (Int.ofNat (nat_lit 463320)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 5635)) (Int.ofNat (nat_lit 428032)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 5335)) (Int.ofNat (nat_lit 394568)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 5043)) (Int.ofNat (nat_lit 362880)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 4759)) (Int.ofNat (nat_lit 332920))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 4483)) (Int.ofNat (nat_lit 304640)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 4215)) (Int.ofNat (nat_lit 277992)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 3955)) (Int.ofNat (nat_lit 252928))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 3703)) (Int.ofNat (nat_lit 229400)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 3459)) (Int.ofNat (nat_lit 207360))))) (cse_1
    (cse_0 (cse_93 (Int.negSucc (nat_lit 3223)) (Int.ofNat (nat_lit 186760)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 2995)) (Int.ofNat (nat_lit 167552)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 2775)) (Int.ofNat (nat_lit 149688))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 2563)) (Int.ofNat (nat_lit 133120)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 2359)) (Int.ofNat (nat_lit 117800))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 2163)) (Int.ofNat (nat_lit 103680)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 1975)) (Int.ofNat (nat_lit 90712)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 1795)) (Int.ofNat (nat_lit 78848))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 1623)) (Int.ofNat (nat_lit 68040)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 1459)) (Int.ofNat (nat_lit 58240))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 1303)) (Int.ofNat (nat_lit 49400)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 1155)) (Int.ofNat (nat_lit 41472)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 1015)) (Int.ofNat (nat_lit 34408)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 883)) (Int.ofNat (nat_lit 28160)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 759)) (Int.ofNat (nat_lit 22680))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 643)) (Int.ofNat (nat_lit 17920)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 535)) (Int.ofNat (nat_lit 13832)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 435)) (Int.ofNat (nat_lit 10368))))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.negSucc
    (nat_lit 343)) (Int.ofNat (nat_lit 7480)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 259)) (Int.ofNat (nat_lit 5120))))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 183)) (Int.ofNat (nat_lit 3240)))) (cse_1 (cse_0 (cse_93 (Int.negSucc (nat_lit 115)) (Int.ofNat (nat_lit 1792)))) (cse_0 (cse_93 (Int.negSucc (nat_lit 55)) (Int.ofNat (nat_lit 728))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_93 (Int.ofNat (nat_lit 40)) (Int.ofNat (nat_lit 440)))) (cse_0 (cse_93 (Int.ofNat (nat_lit 76)) (Int.ofNat (nat_lit 640))))) (cse_1 (cse_0 (cse_93 (Int.ofNat (nat_lit 104)) (Int.ofNat (nat_lit 648)))) (cse_0 (cse_93 (Int.ofNat (nat_lit 124)) (Int.ofNat (nat_lit 512)))))) (cse_1 (cse_1 (cse_0 (cse_93 (Int.ofNat (nat_lit 136)) (Int.ofNat (nat_lit 280)))) (cse_0 (cse_93 (Int.ofNat (nat_lit 140)) (Int.ofNat (nat_lit 0))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 163355)) (Int.ofNat (nat_lit 65997440)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 161743)) (Int.ofNat (nat_lit 65022696)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 160139)) (Int.ofNat (nat_lit 64057600)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 158543)) (Int.ofNat (nat_lit 63102104)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 156955)) (Int.ofNat (nat_lit 62156160))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 155375)) (Int.ofNat (nat_lit 61219720)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 153803)) (Int.ofNat (nat_lit 60292736)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 152239)) (Int.ofNat
    (nat_lit 59375160))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 150683)) (Int.ofNat (nat_lit 58466944)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 149135)) (Int.ofNat (nat_lit 57568040))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 147595)) (Int.ofNat (nat_lit 56678400)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 146063)) (Int.ofNat (nat_lit 55797976)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 144539)) (Int.ofNat (nat_lit 54926720))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 143023)) (Int.ofNat (nat_lit 54064584)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 141515)) (Int.ofNat (nat_lit 53211520))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 140015)) (Int.ofNat (nat_lit 52367480)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 138523)) (Int.ofNat (nat_lit 51532416)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 137039)) (Int.ofNat (nat_lit 50706280))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 135563)) (Int.ofNat (nat_lit 49889024)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 134095)) (Int.ofNat (nat_lit 49080600))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 132635)) (Int.ofNat (nat_lit 48280960)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 131183)) (Int.ofNat (nat_lit 47490056)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 129739)) (Int.ofNat (nat_lit 46707840)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 128303)) (Int.ofNat (nat_lit 45934264)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 126875)) (Int.ofNat (nat_lit 45169280)))))
    (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 125455)) (Int.ofNat (nat_lit 44412840)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 124043)) (Int.ofNat (nat_lit 43664896)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 122639)) (Int.ofNat (nat_lit 42925400))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 121243)) (Int.ofNat (nat_lit 42194304)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 119855)) (Int.ofNat (nat_lit 41471560))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 118475)) (Int.ofNat (nat_lit 40757120)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 117103)) (Int.ofNat (nat_lit 40050936)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 115739)) (Int.ofNat (nat_lit 39352960)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 114383)) (Int.ofNat (nat_lit 38663144)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 113035)) (Int.ofNat (nat_lit 37981440))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 111695)) (Int.ofNat (nat_lit 37307800)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 110363)) (Int.ofNat (nat_lit 36642176)))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 109039)) (Int.ofNat (nat_lit 35984520)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 107723)) (Int.ofNat (nat_lit 35334784))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 106415)) (Int.ofNat (nat_lit 34692920)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 105115)) (Int.ofNat (nat_lit 34058880)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 103823)) (Int.ofNat (nat_lit 33432616)))))))) (cse_1 (cse_1
    (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 102539)) (Int.ofNat (nat_lit 32814080)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 101263)) (Int.ofNat (nat_lit 32203224))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 99995)) (Int.ofNat (nat_lit 31600000)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 98735)) (Int.ofNat (nat_lit 31004360)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 97483)) (Int.ofNat (nat_lit 30416256))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 96239)) (Int.ofNat (nat_lit 29835640)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 95003)) (Int.ofNat (nat_lit 29262464))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 93775)) (Int.ofNat (nat_lit 28696680)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 92555)) (Int.ofNat (nat_lit 28138240)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 91343)) (Int.ofNat (nat_lit 27587096))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 90139)) (Int.ofNat (nat_lit 27043200)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 88943)) (Int.ofNat (nat_lit 26506504))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 87755)) (Int.ofNat (nat_lit 25976960)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 86575)) (Int.ofNat (nat_lit 25454520)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 85403)) (Int.ofNat (nat_lit 24939136))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 84239)) (Int.ofNat (nat_lit 24430760)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 83083)) (Int.ofNat (nat_lit 23929344))))) (cse_1 (cse_0 (cse_122 (Int.negSucc
    (nat_lit 81935)) (Int.ofNat (nat_lit 23434840)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 80795)) (Int.ofNat (nat_lit 22947200)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 79663)) (Int.ofNat (nat_lit 22466376)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 78539)) (Int.ofNat (nat_lit 21992320)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 77423)) (Int.ofNat (nat_lit 21524984))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 76315)) (Int.ofNat (nat_lit 21064320)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 75215)) (Int.ofNat (nat_lit 20610280)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 74123)) (Int.ofNat (nat_lit 20162816))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 73039)) (Int.ofNat (nat_lit 19721880)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 71963)) (Int.ofNat (nat_lit 19287424))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 70895)) (Int.ofNat (nat_lit 18859400)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 69835)) (Int.ofNat (nat_lit 18437760)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 68783)) (Int.ofNat (nat_lit 18022456))))))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 67739)) (Int.ofNat (nat_lit 17613440)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 66703)) (Int.ofNat (nat_lit 17210664))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 65675)) (Int.ofNat (nat_lit 16814080)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 64655)) (Int.ofNat (nat_lit 16423640)))))) (cse_1 (cse_1 (cse_0
    (cse_122 (Int.negSucc (nat_lit 63643)) (Int.ofNat (nat_lit 16039296)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 62639)) (Int.ofNat (nat_lit 15661000))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 61643)) (Int.ofNat (nat_lit 15288704)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 60655)) (Int.ofNat (nat_lit 14922360)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 59675)) (Int.ofNat (nat_lit 14561920)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 58703)) (Int.ofNat (nat_lit 14207336)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 57739)) (Int.ofNat (nat_lit 13858560))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 56783)) (Int.ofNat (nat_lit 13515544)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 55835)) (Int.ofNat (nat_lit 13178240)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 54895)) (Int.ofNat (nat_lit 12846600))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 53963)) (Int.ofNat (nat_lit 12520576)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 53039)) (Int.ofNat (nat_lit 12200120))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 52123)) (Int.ofNat (nat_lit 11885184)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 51215)) (Int.ofNat (nat_lit 11575720)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 50315)) (Int.ofNat (nat_lit 11271680))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 49423)) (Int.ofNat (nat_lit 10973016)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 48539)) (Int.ofNat (nat_lit 10679680))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 47663))
    (Int.ofNat (nat_lit 10391624)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 46795)) (Int.ofNat (nat_lit 10108800)))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 45935)) (Int.ofNat (nat_lit 9831160)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 45083)) (Int.ofNat (nat_lit 9558656))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 44239)) (Int.ofNat (nat_lit 9291240)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 43403)) (Int.ofNat (nat_lit 9028864)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 42575)) (Int.ofNat (nat_lit 8771480)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 41755)) (Int.ofNat (nat_lit 8519040)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 40943)) (Int.ofNat (nat_lit 8271496))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 40139)) (Int.ofNat (nat_lit 8028800)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 39343)) (Int.ofNat (nat_lit 7790904)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 38555)) (Int.ofNat (nat_lit 7557760))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 37775)) (Int.ofNat (nat_lit 7329320)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 37003)) (Int.ofNat (nat_lit 7105536))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 36239)) (Int.ofNat (nat_lit 6886360)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 35483)) (Int.ofNat (nat_lit 6671744)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 34735)) (Int.ofNat (nat_lit 6461640)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 33995)) (Int.ofNat (nat_lit 6256000))))
    (cse_0 (cse_122 (Int.negSucc (nat_lit 33263)) (Int.ofNat (nat_lit 6054776))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 32539)) (Int.ofNat (nat_lit 5857920)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 31823)) (Int.ofNat (nat_lit 5665384)))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 31115)) (Int.ofNat (nat_lit 5477120)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 30415)) (Int.ofNat (nat_lit 5293080))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 29723)) (Int.ofNat (nat_lit 5113216)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 29039)) (Int.ofNat (nat_lit 4937480)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 28363)) (Int.ofNat (nat_lit 4765824)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 27695)) (Int.ofNat (nat_lit 4598200)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 27035)) (Int.ofNat (nat_lit 4434560))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 26383)) (Int.ofNat (nat_lit 4274856)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 25739)) (Int.ofNat (nat_lit 4119040)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 25103)) (Int.ofNat (nat_lit 3967064))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 24475)) (Int.ofNat (nat_lit 3818880)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 23855)) (Int.ofNat (nat_lit 3674440))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 23243)) (Int.ofNat (nat_lit 3533696)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 22639)) (Int.ofNat (nat_lit 3396600)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 22043)) (Int.ofNat (nat_lit 3263104)))))))))
    (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 21455)) (Int.ofNat (nat_lit 3133160)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 20875)) (Int.ofNat (nat_lit 3006720))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 20303)) (Int.ofNat (nat_lit 2883736)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 19739)) (Int.ofNat (nat_lit 2764160)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 19183)) (Int.ofNat (nat_lit 2647944))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 18635)) (Int.ofNat (nat_lit 2535040)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 18095)) (Int.ofNat (nat_lit 2425400))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 17563)) (Int.ofNat (nat_lit 2318976)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 17039)) (Int.ofNat (nat_lit 2215720)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 16523)) (Int.ofNat (nat_lit 2115584)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 16015)) (Int.ofNat (nat_lit 2018520)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 15515)) (Int.ofNat (nat_lit 1924480))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 15023)) (Int.ofNat (nat_lit 1833416)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 14539)) (Int.ofNat (nat_lit 1745280)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 14063)) (Int.ofNat (nat_lit 1660024))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 13595)) (Int.ofNat (nat_lit 1577600)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 13135)) (Int.ofNat (nat_lit 1497960))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 12683))
    (Int.ofNat (nat_lit 1421056)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 12239)) (Int.ofNat (nat_lit 1346840)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 11803)) (Int.ofNat (nat_lit 1275264))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 11375)) (Int.ofNat (nat_lit 1206280)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 10955)) (Int.ofNat (nat_lit 1139840))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 10543)) (Int.ofNat (nat_lit 1075896)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 10139)) (Int.ofNat (nat_lit 1014400)))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 9743)) (Int.ofNat (nat_lit 955304)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 9355)) (Int.ofNat (nat_lit 898560))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 8975)) (Int.ofNat (nat_lit 844120)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 8603)) (Int.ofNat (nat_lit 791936)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 8239)) (Int.ofNat (nat_lit 741960)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 7883)) (Int.ofNat (nat_lit 694144)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 7535)) (Int.ofNat (nat_lit 648440))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 7195)) (Int.ofNat (nat_lit 604800)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 6863)) (Int.ofNat (nat_lit 563176)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 6539)) (Int.ofNat (nat_lit 523520))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 6223)) (Int.ofNat (nat_lit 485784)))) (cse_0 (cse_122
    (Int.negSucc (nat_lit 5915)) (Int.ofNat (nat_lit 449920))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 5615)) (Int.ofNat (nat_lit 415880)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 5323)) (Int.ofNat (nat_lit 383616)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 5039)) (Int.ofNat (nat_lit 353080))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 4763)) (Int.ofNat (nat_lit 324224)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 4495)) (Int.ofNat (nat_lit 297000))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 4235)) (Int.ofNat (nat_lit 271360)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 3983)) (Int.ofNat (nat_lit 247256)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 3739)) (Int.ofNat (nat_lit 224640))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 3503)) (Int.ofNat (nat_lit 203464)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 3275)) (Int.ofNat (nat_lit 183680))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 3055)) (Int.ofNat (nat_lit 165240)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 2843)) (Int.ofNat (nat_lit 148096)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 2639)) (Int.ofNat (nat_lit 132200)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 2443)) (Int.ofNat (nat_lit 117504)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 2255)) (Int.ofNat (nat_lit 103960))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 2075)) (Int.ofNat (nat_lit 91520)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 1903)) (Int.ofNat (nat_lit 80136)))) (cse_0 (cse_122
    (Int.negSucc (nat_lit 1739)) (Int.ofNat (nat_lit 69760))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 1583)) (Int.ofNat (nat_lit 60344)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 1435)) (Int.ofNat (nat_lit 51840))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 1295)) (Int.ofNat (nat_lit 44200)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 1163)) (Int.ofNat (nat_lit 37376)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 1039)) (Int.ofNat (nat_lit 31320)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 923)) (Int.ofNat (nat_lit 25984)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 815)) (Int.ofNat (nat_lit 21320))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 715)) (Int.ofNat (nat_lit 17280)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 623)) (Int.ofNat (nat_lit 13816)))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 539)) (Int.ofNat (nat_lit 10880)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 463)) (Int.ofNat (nat_lit 8424))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 395)) (Int.ofNat (nat_lit 6400)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 335)) (Int.ofNat (nat_lit 4760)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 283)) (Int.ofNat (nat_lit 3456)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 239)) (Int.ofNat (nat_lit 2440)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 203)) (Int.ofNat (nat_lit 1664))))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 175)) (Int.ofNat (nat_lit 1080)))) (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 155))
    (Int.ofNat (nat_lit 640)))) (cse_0 (cse_122 (Int.negSucc (nat_lit 143)) (Int.ofNat (nat_lit 296))))))) (cse_1 (cse_1 (cse_0 (cse_122 (Int.negSucc (nat_lit 139)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_65 (Int.negSucc (nat_lit 3491)) (Int.ofNat (nat_lit 184832))))) (cse_1 (cse_0 (cse_65 (Int.negSucc (nat_lit 995)) (Int.ofNat (nat_lit 24832)))) (cse_1 (cse_0 (cse_6 (Int.ofNat (nat_lit 18)) (Int.negSucc (nat_lit 795)) (Int.ofNat (nat_lit 23552)))) (cse_0 (cse_108 (Int.negSucc (nat_lit 9475)) (Int.ofNat (nat_lit 876160))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_108 (Int.negSucc (nat_lit 595)) (Int.ofNat (nat_lit 23680)))) (cse_0 (cse_30 (Int.negSucc (nat_lit 139611)) (Int.ofNat (nat_lit 51783552))))) (cse_1 (cse_0 (cse_30 (Int.negSucc (nat_lit 14475)) (Int.ofNat (nat_lit 1729152)))) (cse_1 (cse_0 (cse_30 (Int.negSucc (nat_lit 8155)) (Int.ofNat (nat_lit 798848)))) (cse_0 (cse_30 (Int.negSucc (nat_lit 5691)) (Int.ofNat (nat_lit 534528))))))) (cse_1 (cse_1 (cse_0 (cse_30 (Int.negSucc (nat_lit 571)) (Int.ofNat (nat_lit 161792)))) (cse_0 (cse_30 (Int.negSucc (nat_lit 331)) (Int.ofNat (nat_lit 140032))))) (cse_1 (cse_0 (cse_6 (Int.ofNat (nat_lit 54)) (Int.negSucc (nat_lit 9411)) (Int.ofNat (nat_lit 1767808)))) (cse_1 (cse_0 (cse_111 (Int.negSucc (nat_lit 38915)) (Int.ofNat (nat_lit 8220160)))) (cse_0 (cse_111 (Int.negSucc (nat_lit 6275)) (Int.ofNat (nat_lit 2170880)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_111 (Int.negSucc (nat_lit 2435)) (Int.ofNat (nat_lit 1848320)))) (cse_0 (cse_82
    (Int.negSucc (nat_lit 23215)) (Int.ofNat (nat_lit 7293160))))) (cse_1 (cse_0 (cse_82 (Int.ofNat (nat_lit 2404)) (Int.ofNat (nat_lit 4372480)))) (cse_1 (cse_0 (cse_6 (Int.ofNat (nat_lit 86)) (Int.ofNat (nat_lit 11436)) (Int.ofNat (nat_lit 3867776)))) (cse_0 (cse_6 (Int.ofNat (nat_lit 102)) (Int.ofNat (nat_lit 28364)) (Int.ofNat (nat_lit 3410560))))))) (cse_1 (cse_1 (cse_0 (cse_6 (Int.ofNat (nat_lit 110)) (Int.ofNat (nat_lit 37660)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_6 (Int.ofNat (nat_lit 118)) (Int.ofNat (nat_lit 7660)) (Int.ofNat (nat_lit 16277120))))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 123)) (Int.negSucc (nat_lit 76879)) (Int.ofNat (nat_lit 1906624)))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 120)) (Int.negSucc (nat_lit 73204)) (Int.ofNat (nat_lit 3543122)))) (cse_0 (cse_79 (Int.negSucc (nat_lit 80735)) (Int.ofNat (nat_lit 15608960)))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_79 (Int.negSucc (nat_lit 67279)) (Int.ofNat (nat_lit 4682688)))) (cse_0 (cse_14 (Int.negSucc (nat_lit 111)) (Int.negSucc (nat_lit 100351)) (Int.ofNat (nat_lit 28098560))))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 108)) (Int.negSucc (nat_lit 59404)) (Int.ofNat (nat_lit 5180116)))) (cse_0 (cse_14 (Int.negSucc (nat_lit 103)) (Int.negSucc (nat_lit 97343)) (Int.ofNat (nat_lit 28121600)))))) (cse_1 (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 88)) (Int.negSucc (nat_lit 39604)) (Int.ofNat (nat_lit 4229814)))) (cse_0 (cse_14 (Int.negSucc (nat_lit 83)) (Int.negSucc (nat_lit 36063))
    (Int.ofNat (nat_lit 4170880))))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 80)) (Int.negSucc (nat_lit 85292)) (Int.ofNat (nat_lit 24446286)))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 78)) (Int.negSucc (nat_lit 124819)) (Int.ofNat (nat_lit 43880471)))) (cse_0 (cse_86 (Int.negSucc (nat_lit 28879)) (Int.ofNat (nat_lit 3072832)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_86 (Int.negSucc (nat_lit 24547)) (Int.ofNat (nat_lit 384104)))) (cse_0 (cse_92 (Int.negSucc (nat_lit 42767)) (Int.ofNat (nat_lit 8258112))))) (cse_1 (cse_0 (cse_92 (Int.negSucc (nat_lit 31103)) (Int.ofNat (nat_lit 4478976)))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 70)) (Int.negSucc (nat_lit 40327)) (Int.ofNat (nat_lit 7516131)))) (cse_0 (cse_14 (Int.negSucc (nat_lit 66)) (Int.negSucc (nat_lit 103246)) (Int.ofNat (nat_lit 33083930))))))) (cse_1 (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 63)) (Int.negSucc (nat_lit 16383)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_14 (Int.negSucc (nat_lit 62)) (Int.negSucc (nat_lit 15875)) (Int.ofNat (nat_lit 250047))))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 60)) (Int.negSucc (nat_lit 18604)) (Int.ofNat (nat_lit 1815848)))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 55)) (Int.negSucc (nat_lit 56447)) (Int.ofNat (nat_lit 13346816)))) (cse_0 (cse_75 (Int.negSucc (nat_lit 81460)) (Int.ofNat (nat_lit 23224812))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_75 (Int.negSucc (nat_lit 25280)) (Int.ofNat (nat_lit 3870802)))) (cse_0 (cse_14 (Int.negSucc (nat_lit 48)) (Int.negSucc (nat_lit 156064))
    (Int.ofNat (nat_lit 61648076))))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 47)) (Int.negSucc (nat_lit 18687)) (Int.ofNat (nat_lit 2437120)))) (cse_1 (cse_0 (cse_55 (Int.negSucc (nat_lit 139166)) (Int.ofNat (nat_lit 51911500)))) (cse_0 (cse_55 (Int.negSucc (nat_lit 26507)) (Int.ofNat (nat_lit 4256743))))))) (cse_1 (cse_1 (cse_0 (cse_55 (Int.negSucc (nat_lit 13253)) (Int.ofNat (nat_lit 1349699)))) (cse_0 (cse_14 (Int.negSucc (nat_lit 43)) (Int.negSucc (nat_lit 9679)) (Int.ofNat (nat_lit 766656))))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 38)) (Int.negSucc (nat_lit 7266)) (Int.ofNat (nat_lit 496522)))) (cse_1 (cse_0 (cse_78 (Int.negSucc (nat_lit 29007)) (Int.ofNat (nat_lit 4939200)))) (cse_0 (cse_78 (Int.negSucc (nat_lit 6271)) (Int.ofNat (nat_lit 482944)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_78 (Int.negSucc (nat_lit 3135)) (Int.ofNat (nat_lit 131712)))) (cse_0 (cse_14 (Int.negSucc (nat_lit 26)) (Int.negSucc (nat_lit 2186)) (Int.ofNat (nat_lit 0))))) (cse_1 (cse_0 (cse_88 (Int.negSucc (nat_lit 119144)) (Int.ofNat (nat_lit 41125643)))) (cse_1 (cse_0 (cse_88 (Int.negSucc (nat_lit 2872)) (Int.ofNat (nat_lit 125229)))) (cse_0 (cse_14 (Int.negSucc (nat_lit 22)) (Int.negSucc (nat_lit 1586)) (Int.ofNat (nat_lit 24334))))))) (cse_1 (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 20)) (Int.negSucc (nat_lit 1812)) (Int.ofNat (nat_lit 64484)))) (cse_0 (cse_14 (Int.negSucc (nat_lit 18)) (Int.negSucc (nat_lit 2526)) (Int.ofNat (nat_lit 123462))))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 17))
    (Int.negSucc (nat_lit 4616)) (Int.ofNat (nat_lit 312741)))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 12)) (Int.negSucc (nat_lit 2872)) (Int.ofNat (nat_lit 153790)))) (cse_0 (cse_38 (Int.negSucc (nat_lit 1814)) (Int.ofNat (nat_lit 77198)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_38 (Int.negSucc (nat_lit 362)) (Int.ofNat (nat_lit 5324)))) (cse_0 (cse_14 (Int.negSucc (nat_lit 7)) (Int.negSucc (nat_lit 127)) (Int.ofNat (nat_lit 0))))) (cse_1 (cse_0 (cse_107 (Int.negSucc (nat_lit 1567)) (Int.ofNat (nat_lit 62083)))) (cse_0 (cse_107 (Int.negSucc (nat_lit 97)) (Int.ofNat (nat_lit 343)))))) (cse_1 (cse_1 (cse_0 (cse_98 (Int.negSucc (nat_lit 79)) (Int.ofNat (nat_lit 704)))) (cse_0 (cse_98 (Int.negSucc (nat_lit 31)) (Int.ofNat (nat_lit 128))))) (cse_1 (cse_0 (cse_14 (Int.negSucc (nat_lit 0)) (Int.negSucc (nat_lit 0)) (Int.ofNat (nat_lit 0)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 163215)) (Int.ofNat (nat_lit 65939264)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 162408)) (Int.ofNat (nat_lit 65450827)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 161603)) (Int.ofNat (nat_lit 64964808)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 160800)) (Int.ofNat (nat_lit 64481201))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 159200)) (Int.ofNat (nat_lit 63521199)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 158403)) (Int.ofNat (nat_lit 63044792)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 157608)) (Int.ofNat (nat_lit 62570773))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc
    (nat_lit 156815)) (Int.ofNat (nat_lit 62099136)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 155235)) (Int.ofNat (nat_lit 61162984))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 154448)) (Int.ofNat (nat_lit 60698457)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 153663)) (Int.ofNat (nat_lit 60236288)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 152880)) (Int.ofNat (nat_lit 59776471))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 151320)) (Int.ofNat (nat_lit 58863869)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 150543)) (Int.ofNat (nat_lit 58411072))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 149768)) (Int.ofNat (nat_lit 57960603)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 148995)) (Int.ofNat (nat_lit 57512456)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 147455)) (Int.ofNat (nat_lit 56623104))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 146688)) (Int.ofNat (nat_lit 56181887)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 145923)) (Int.ofNat (nat_lit 55742968))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 145160)) (Int.ofNat (nat_lit 55306341)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 143640)) (Int.ofNat (nat_lit 54439939)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 142883)) (Int.ofNat (nat_lit 54010152)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 142128)) (Int.ofNat (nat_lit 53582633)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 141375)) (Int.ofNat (nat_lit 53157376))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 139875)) (Int.ofNat (nat_lit 52313624))))
    (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 139128)) (Int.ofNat (nat_lit 51895117)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 138383)) (Int.ofNat (nat_lit 51478848))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 137640)) (Int.ofNat (nat_lit 51064811)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 136160)) (Int.ofNat (nat_lit 50243409))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 135423)) (Int.ofNat (nat_lit 49836032)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 134688)) (Int.ofNat (nat_lit 49430863)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 133955)) (Int.ofNat (nat_lit 49027896))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 132495)) (Int.ofNat (nat_lit 48228544)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 131768)) (Int.ofNat (nat_lit 47832147))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 131043)) (Int.ofNat (nat_lit 47437928)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 130320)) (Int.ofNat (nat_lit 47045881)))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 128880)) (Int.ofNat (nat_lit 46268279)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 128163)) (Int.ofNat (nat_lit 45882712))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 127448)) (Int.ofNat (nat_lit 45499293)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 126735)) (Int.ofNat (nat_lit 45118016)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 125315)) (Int.ofNat (nat_lit 44361864)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 124608)) (Int.ofNat (nat_lit 43986977)))) (cse_0
    (cse_23 (Int.negSucc (nat_lit 123903)) (Int.ofNat (nat_lit 43614208))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 123200)) (Int.ofNat (nat_lit 43243551)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 121800)) (Int.ofNat (nat_lit 42508549)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 121103)) (Int.ofNat (nat_lit 42144192))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 120408)) (Int.ofNat (nat_lit 41781923)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 119715)) (Int.ofNat (nat_lit 41421736))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 118335)) (Int.ofNat (nat_lit 40707584)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 117648)) (Int.ofNat (nat_lit 40353607)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 116963)) (Int.ofNat (nat_lit 40001688))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 116280)) (Int.ofNat (nat_lit 39651821)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 114920)) (Int.ofNat (nat_lit 38958219))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 114243)) (Int.ofNat (nat_lit 38614472)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 113568)) (Int.ofNat (nat_lit 38272753)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 112895)) (Int.ofNat (nat_lit 37933056))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 111555)) (Int.ofNat (nat_lit 37259704)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 110888)) (Int.ofNat (nat_lit 36926037))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 110223)) (Int.ofNat (nat_lit 36594368)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 109560))
    (Int.ofNat (nat_lit 36264691)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 108240)) (Int.ofNat (nat_lit 35611289)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 107583)) (Int.ofNat (nat_lit 35287552)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 106928)) (Int.ofNat (nat_lit 34965783))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 106275)) (Int.ofNat (nat_lit 34645976)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 104975)) (Int.ofNat (nat_lit 34012224)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 104328)) (Int.ofNat (nat_lit 33698267))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 103683)) (Int.ofNat (nat_lit 33386248)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 103040)) (Int.ofNat (nat_lit 33076161))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 101760)) (Int.ofNat (nat_lit 32461759)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 101123)) (Int.ofNat (nat_lit 32157432)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 100488)) (Int.ofNat (nat_lit 31855013)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 99855)) (Int.ofNat (nat_lit 31554496)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 98595)) (Int.ofNat (nat_lit 30959144))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 97968)) (Int.ofNat (nat_lit 30664297)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 97343)) (Int.ofNat (nat_lit 30371328)))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 96720)) (Int.ofNat (nat_lit 30080231)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 95480)) (Int.ofNat (nat_lit 29503629)))))
    (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 94863)) (Int.ofNat (nat_lit 29218112)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 94248)) (Int.ofNat (nat_lit 28934443)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 93635)) (Int.ofNat (nat_lit 28652616)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 92415)) (Int.ofNat (nat_lit 28094464)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 91808)) (Int.ofNat (nat_lit 27818127))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 91203)) (Int.ofNat (nat_lit 27543608)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 90600)) (Int.ofNat (nat_lit 27270901)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 89400)) (Int.ofNat (nat_lit 26730899))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 88803)) (Int.ofNat (nat_lit 26463592)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 88208)) (Int.ofNat (nat_lit 26198073))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 87615)) (Int.ofNat (nat_lit 25934336)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 86435)) (Int.ofNat (nat_lit 25412184)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 85848)) (Int.ofNat (nat_lit 25153757))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 85263)) (Int.ofNat (nat_lit 24897088)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 84680)) (Int.ofNat (nat_lit 24642171))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 83520)) (Int.ofNat (nat_lit 24137569)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 82943)) (Int.ofNat (nat_lit 23887872)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 82368))
    (Int.ofNat (nat_lit 23639903))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 81795)) (Int.ofNat (nat_lit 23393656)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 80655)) (Int.ofNat (nat_lit 22906304))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 80088)) (Int.ofNat (nat_lit 22665187)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 79523)) (Int.ofNat (nat_lit 22425768)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 78960)) (Int.ofNat (nat_lit 22188041)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 77840)) (Int.ofNat (nat_lit 21717639)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 77283)) (Int.ofNat (nat_lit 21484952))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 76728)) (Int.ofNat (nat_lit 21253933)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 76175)) (Int.ofNat (nat_lit 21024576)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 75075)) (Int.ofNat (nat_lit 20570824))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 74528)) (Int.ofNat (nat_lit 20346417)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 73983)) (Int.ofNat (nat_lit 20123648))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 73440)) (Int.ofNat (nat_lit 19902511)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 72360)) (Int.ofNat (nat_lit 19465109)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 71823)) (Int.ofNat (nat_lit 19248832))))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 71288)) (Int.ofNat (nat_lit 19034163)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 70755)) (Int.ofNat
    (nat_lit 18821096))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 69695)) (Int.ofNat (nat_lit 18399744)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 69168)) (Int.ofNat (nat_lit 18191447)))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 68643)) (Int.ofNat (nat_lit 17984728)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 68120)) (Int.ofNat (nat_lit 17779581))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 67080)) (Int.ofNat (nat_lit 17373979)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 66563)) (Int.ofNat (nat_lit 17173512)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 66048)) (Int.ofNat (nat_lit 16974593)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 65535)) (Int.ofNat (nat_lit 16777216)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 64515)) (Int.ofNat (nat_lit 16387064))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 64008)) (Int.ofNat (nat_lit 16194277)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 63503)) (Int.ofNat (nat_lit 16003008)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 63000)) (Int.ofNat (nat_lit 15813251))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 62000)) (Int.ofNat (nat_lit 15438249)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 61503)) (Int.ofNat (nat_lit 15252992))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 61008)) (Int.ofNat (nat_lit 15069223)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 60515)) (Int.ofNat (nat_lit 14886936)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 59535)) (Int.ofNat (nat_lit 14526784))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23
    (Int.negSucc (nat_lit 59048)) (Int.ofNat (nat_lit 14348907)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 58563)) (Int.ofNat (nat_lit 14172488))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 58080)) (Int.ofNat (nat_lit 13997521)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 57120)) (Int.ofNat (nat_lit 13651919)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 56643)) (Int.ofNat (nat_lit 13481272))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 56168)) (Int.ofNat (nat_lit 13312053)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 55695)) (Int.ofNat (nat_lit 13144256))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 54755)) (Int.ofNat (nat_lit 12812904)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 54288)) (Int.ofNat (nat_lit 12649337)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 53823)) (Int.ofNat (nat_lit 12487168)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 53360)) (Int.ofNat (nat_lit 12326391)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 52440)) (Int.ofNat (nat_lit 12008989))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 51983)) (Int.ofNat (nat_lit 11852352)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 51528)) (Int.ofNat (nat_lit 11697083)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 51075)) (Int.ofNat (nat_lit 11543176))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 50175)) (Int.ofNat (nat_lit 11239424)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 49728)) (Int.ofNat (nat_lit 11089567))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 49283)) (Int.ofNat (nat_lit 10941048))))
    (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 48840)) (Int.ofNat (nat_lit 10793861)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 47960)) (Int.ofNat (nat_lit 10503459)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 47523)) (Int.ofNat (nat_lit 10360232)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 47088)) (Int.ofNat (nat_lit 10218313))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 46655)) (Int.ofNat (nat_lit 10077696)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 45795)) (Int.ofNat (nat_lit 9800344)))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 45368)) (Int.ofNat (nat_lit 9663597)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 44943)) (Int.ofNat (nat_lit 9528128))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 44520)) (Int.ofNat (nat_lit 9393931)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 43680)) (Int.ofNat (nat_lit 9129329)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 43263)) (Int.ofNat (nat_lit 8998912)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 42848)) (Int.ofNat (nat_lit 8869743)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 42435)) (Int.ofNat (nat_lit 8741816))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 41615)) (Int.ofNat (nat_lit 8489664)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 41208)) (Int.ofNat (nat_lit 8365427)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 40803)) (Int.ofNat (nat_lit 8242408))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 40400)) (Int.ofNat (nat_lit 8120601)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 39600))
    (Int.ofNat (nat_lit 7880599))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 39203)) (Int.ofNat (nat_lit 7762392)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 38808)) (Int.ofNat (nat_lit 7645373)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 38415)) (Int.ofNat (nat_lit 7529536))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 37635)) (Int.ofNat (nat_lit 7301384)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 37248)) (Int.ofNat (nat_lit 7189057))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 36863)) (Int.ofNat (nat_lit 7077888)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 36480)) (Int.ofNat (nat_lit 6967871)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 35720)) (Int.ofNat (nat_lit 6751269))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 35343)) (Int.ofNat (nat_lit 6644672)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 34968)) (Int.ofNat (nat_lit 6539203))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 34595)) (Int.ofNat (nat_lit 6434856)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 33855)) (Int.ofNat (nat_lit 6229504)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 33488)) (Int.ofNat (nat_lit 6128487)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 33123)) (Int.ofNat (nat_lit 6028568)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 32760)) (Int.ofNat (nat_lit 5929741))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 32040)) (Int.ofNat (nat_lit 5735339)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 31683)) (Int.ofNat (nat_lit 5639752)))) (cse_0 (cse_23 (Int.negSucc
    (nat_lit 31328)) (Int.ofNat (nat_lit 5545233))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 30975)) (Int.ofNat (nat_lit 5451776)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 30275)) (Int.ofNat (nat_lit 5268024))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 29928)) (Int.ofNat (nat_lit 5177717)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 29583)) (Int.ofNat (nat_lit 5088448)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 29240)) (Int.ofNat (nat_lit 5000211))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 28560)) (Int.ofNat (nat_lit 4826809)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 28223)) (Int.ofNat (nat_lit 4741632))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 27888)) (Int.ofNat (nat_lit 4657463)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 27555)) (Int.ofNat (nat_lit 4574296)))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 26895)) (Int.ofNat (nat_lit 4410944)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 26568)) (Int.ofNat (nat_lit 4330747))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 26243)) (Int.ofNat (nat_lit 4251528)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 25920)) (Int.ofNat (nat_lit 4173281)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 25280)) (Int.ofNat (nat_lit 4019679)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 24963)) (Int.ofNat (nat_lit 3944312)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 24648)) (Int.ofNat (nat_lit 3869893))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 24335)) (Int.ofNat (nat_lit 3796416))))
    (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 23715)) (Int.ofNat (nat_lit 3652264)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 23408)) (Int.ofNat (nat_lit 3581577))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 23103)) (Int.ofNat (nat_lit 3511808)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 22800)) (Int.ofNat (nat_lit 3442951))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 22200)) (Int.ofNat (nat_lit 3307949)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 21903)) (Int.ofNat (nat_lit 3241792)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 21608)) (Int.ofNat (nat_lit 3176523))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 21315)) (Int.ofNat (nat_lit 3112136)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 20735)) (Int.ofNat (nat_lit 2985984))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 20448)) (Int.ofNat (nat_lit 2924207)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 20163)) (Int.ofNat (nat_lit 2863288)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 19880)) (Int.ofNat (nat_lit 2803221))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 19320)) (Int.ofNat (nat_lit 2685619)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 19043)) (Int.ofNat (nat_lit 2628072))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 18768)) (Int.ofNat (nat_lit 2571353)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 18495)) (Int.ofNat (nat_lit 2515456)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 17955)) (Int.ofNat (nat_lit 2406104)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 17688)) (Int.ofNat
    (nat_lit 2352637)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 17423)) (Int.ofNat (nat_lit 2299968))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 17160)) (Int.ofNat (nat_lit 2248091)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 16640)) (Int.ofNat (nat_lit 2146689)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 16383)) (Int.ofNat (nat_lit 2097152))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 16128)) (Int.ofNat (nat_lit 2048383)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 15875)) (Int.ofNat (nat_lit 2000376))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 15375)) (Int.ofNat (nat_lit 1906624)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 15128)) (Int.ofNat (nat_lit 1860867)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 14883)) (Int.ofNat (nat_lit 1815848)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 14640)) (Int.ofNat (nat_lit 1771561)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 14160)) (Int.ofNat (nat_lit 1685159))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 13923)) (Int.ofNat (nat_lit 1643032)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 13688)) (Int.ofNat (nat_lit 1601613)))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 13455)) (Int.ofNat (nat_lit 1560896)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 12995)) (Int.ofNat (nat_lit 1481544))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 12768)) (Int.ofNat (nat_lit 1442897)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 12543)) (Int.ofNat (nat_lit 1404928)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 12320))
    (Int.ofNat (nat_lit 1367631)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 11880)) (Int.ofNat (nat_lit 1295029)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 11663)) (Int.ofNat (nat_lit 1259712))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 11448)) (Int.ofNat (nat_lit 1225043)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 11235)) (Int.ofNat (nat_lit 1191016)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 10815)) (Int.ofNat (nat_lit 1124864))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 10608)) (Int.ofNat (nat_lit 1092727)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 10403)) (Int.ofNat (nat_lit 1061208))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 10200)) (Int.ofNat (nat_lit 1030301)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 9800)) (Int.ofNat (nat_lit 970299)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 9603)) (Int.ofNat (nat_lit 941192))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 9408)) (Int.ofNat (nat_lit 912673)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 9215)) (Int.ofNat (nat_lit 884736))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 8835)) (Int.ofNat (nat_lit 830584)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 8648)) (Int.ofNat (nat_lit 804357)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 8463)) (Int.ofNat (nat_lit 778688))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 8280)) (Int.ofNat (nat_lit 753571)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 7920)) (Int.ofNat (nat_lit 704969))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 7743))
    (Int.ofNat (nat_lit 681472)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 7568)) (Int.ofNat (nat_lit 658503)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 7395)) (Int.ofNat (nat_lit 636056)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 7055)) (Int.ofNat (nat_lit 592704)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 6888)) (Int.ofNat (nat_lit 571787))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 6723)) (Int.ofNat (nat_lit 551368)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 6560)) (Int.ofNat (nat_lit 531441)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 6240)) (Int.ofNat (nat_lit 493039))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 6083)) (Int.ofNat (nat_lit 474552)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 5928)) (Int.ofNat (nat_lit 456533))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 5775)) (Int.ofNat (nat_lit 438976)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 5475)) (Int.ofNat (nat_lit 405224)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 5328)) (Int.ofNat (nat_lit 389017)))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 5183)) (Int.ofNat (nat_lit 373248)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 5040)) (Int.ofNat (nat_lit 357911))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 4760)) (Int.ofNat (nat_lit 328509)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 4623)) (Int.ofNat (nat_lit 314432)))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 4488)) (Int.ofNat (nat_lit 300763)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 4355))
    (Int.ofNat (nat_lit 287496))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 4095)) (Int.ofNat (nat_lit 262144)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 3968)) (Int.ofNat (nat_lit 250047)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 3843)) (Int.ofNat (nat_lit 238328)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 3720)) (Int.ofNat (nat_lit 226981)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 3480)) (Int.ofNat (nat_lit 205379))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 3363)) (Int.ofNat (nat_lit 195112)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 3248)) (Int.ofNat (nat_lit 185193)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 3135)) (Int.ofNat (nat_lit 175616))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 2915)) (Int.ofNat (nat_lit 157464)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 2808)) (Int.ofNat (nat_lit 148877))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 2703)) (Int.ofNat (nat_lit 140608)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 2600)) (Int.ofNat (nat_lit 132651)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 2400)) (Int.ofNat (nat_lit 117649))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 2303)) (Int.ofNat (nat_lit 110592)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 2208)) (Int.ofNat (nat_lit 103823))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 2115)) (Int.ofNat (nat_lit 97336)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 1935)) (Int.ofNat (nat_lit 85184)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 1848)) (Int.ofNat (nat_lit 79507)))))))
    (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 1763)) (Int.ofNat (nat_lit 74088)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 1680)) (Int.ofNat (nat_lit 68921))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 1520)) (Int.ofNat (nat_lit 59319)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 1443)) (Int.ofNat (nat_lit 54872)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 1368)) (Int.ofNat (nat_lit 50653)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 1295)) (Int.ofNat (nat_lit 46656)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 1155)) (Int.ofNat (nat_lit 39304))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 1088)) (Int.ofNat (nat_lit 35937)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 1023)) (Int.ofNat (nat_lit 32768)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 960)) (Int.ofNat (nat_lit 29791))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 840)) (Int.ofNat (nat_lit 24389)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 783)) (Int.ofNat (nat_lit 21952))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 728)) (Int.ofNat (nat_lit 19683)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 675)) (Int.ofNat (nat_lit 17576)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 575)) (Int.ofNat (nat_lit 13824)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 528)) (Int.ofNat (nat_lit 12167)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 483)) (Int.ofNat (nat_lit 10648))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 440)) (Int.ofNat (nat_lit 9261)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 360))
    (Int.ofNat (nat_lit 6859)))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 323)) (Int.ofNat (nat_lit 5832)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 288)) (Int.ofNat (nat_lit 4913))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 255)) (Int.ofNat (nat_lit 4096)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 195)) (Int.ofNat (nat_lit 2744)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 168)) (Int.ofNat (nat_lit 2197)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 143)) (Int.ofNat (nat_lit 1728)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 120)) (Int.ofNat (nat_lit 1331))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 80)) (Int.ofNat (nat_lit 729)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 63)) (Int.ofNat (nat_lit 512)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 48)) (Int.ofNat (nat_lit 343))))))) (cse_1 (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 35)) (Int.ofNat (nat_lit 216)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 15)) (Int.ofNat (nat_lit 64))))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 8)) (Int.ofNat (nat_lit 27)))) (cse_1 (cse_0 (cse_23 (Int.negSucc (nat_lit 3)) (Int.ofNat (nat_lit 8)))) (cse_0 (cse_23 (Int.negSucc (nat_lit 0)) (Int.ofNat (nat_lit 1))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_43 (Int.negSucc (nat_lit 1)) (Int.ofNat (nat_lit 3)))) (cse_0 (cse_43 (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 1))))) (cse_1 (cse_0 (cse_43 (Int.ofNat (nat_lit 1)) (Int.ofNat (nat_lit 0)))) (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 2)) (Int.negSucc (nat_lit 16)) (Int.ofNat
    (nat_lit 71)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 4)) (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 128))))))) (cse_1 (cse_1 (cse_0 (cse_100 (Int.negSucc (nat_lit 2943)) (Int.ofNat (nat_lit 159744)))) (cse_0 (cse_100 (Int.negSucc (nat_lit 127)) (Int.ofNat (nat_lit 2048))))) (cse_1 (cse_0 (cse_100 (Int.negSucc (nat_lit 63)) (Int.ofNat (nat_lit 1536)))) (cse_1 (cse_0 (cse_100 (Int.ofNat (nat_lit 112)) (Int.ofNat (nat_lit 832)))) (cse_0 (cse_100 (Int.ofNat (nat_lit 128)) (Int.ofNat (nat_lit 0)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_110 (Int.negSucc (nat_lit 3239)) (Int.ofNat (nat_lit 184437)))) (cse_0 (cse_110 (Int.negSucc (nat_lit 485)) (Int.ofNat (nat_lit 10935))))) (cse_1 (cse_0 (cse_110 (Int.negSucc (nat_lit 242)) (Int.ofNat (nat_lit 4374)))) (cse_1 (cse_0 (cse_110 (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 2187)))) (cse_0 (cse_110 (Int.ofNat (nat_lit 162)) (Int.ofNat (nat_lit 729))))))) (cse_1 (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 16)) (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 16384)))) (cse_0 (cse_45 (Int.negSucc (nat_lit 76270)) (Int.ofNat (nat_lit 21063928))))) (cse_1 (cse_0 (cse_45 (Int.negSucc (nat_lit 15027)) (Int.ofNat (nat_lit 1842375)))) (cse_1 (cse_0 (cse_45 (Int.negSucc (nat_lit 12426)) (Int.ofNat (nat_lit 1385466)))) (cse_0 (cse_45 (Int.negSucc (nat_lit 2311)) (Int.ofNat (nat_lit 112999))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_45 (Int.negSucc (nat_lit 1155)) (Int.ofNat (nat_lit 44217)))) (cse_0 (cse_45 (Int.negSucc (nat_lit 577)) (Int.ofNat
    (nat_lit 24565))))) (cse_1 (cse_0 (cse_45 (Int.ofNat (nat_lit 289)) (Int.ofNat (nat_lit 19652)))) (cse_0 (cse_45 (Int.ofNat (nat_lit 578)) (Int.ofNat (nat_lit 14739)))))) (cse_1 (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 19)) (Int.negSucc (nat_lit 1804)) (Int.ofNat (nat_lit 82308)))) (cse_0 (cse_54 (Int.negSucc (nat_lit 639)) (Int.ofNat (nat_lit 69632))))) (cse_1 (cse_0 (cse_54 (Int.ofNat (nat_lit 1472)) (Int.ofNat (nat_lit 37376)))) (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 27)) (Int.ofNat (nat_lit 2187)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_39 (Int.negSucc (nat_lit 147587)) (Int.ofNat (nat_lit 56699272)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_39 (Int.negSucc (nat_lit 1567)) (Int.ofNat (nat_lit 131712)))) (cse_0 (cse_39 (Int.ofNat (nat_lit 2352)) (Int.ofNat (nat_lit 21952))))) (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 31)) (Int.ofNat (nat_lit 2883)) (Int.ofNat (nat_lit 59582)))) (cse_1 (cse_0 (cse_35 (Int.negSucc (nat_lit 34019)) (Int.ofNat (nat_lit 6281064)))) (cse_0 (cse_35 (Int.negSucc (nat_lit 15551)) (Int.ofNat (nat_lit 1959552))))))) (cse_1 (cse_1 (cse_0 (cse_35 (Int.negSucc (nat_lit 5183)) (Int.ofNat (nat_lit 466560)))) (cse_0 (cse_35 (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 279936))))) (cse_1 (cse_0 (cse_35 (Int.ofNat (nat_lit 3888)) (Int.ofNat (nat_lit 139968)))) (cse_1 (cse_0 (cse_41 (Int.negSucc (nat_lit 4106)) (Int.ofNat (nat_lit 405224)))) (cse_0 (cse_41 (Int.ofNat (nat_lit 1369)) (Int.ofNat (nat_lit 303918))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_14 (Int.ofNat
    (nat_lit 41)) (Int.negSucc (nat_lit 3361)) (Int.ofNat (nat_lit 482447)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 43)) (Int.ofNat (nat_lit 5547)) (Int.ofNat (nat_lit 318028))))) (cse_1 (cse_0 (cse_29 (Int.negSucc (nat_lit 9679)) (Int.ofNat (nat_lit 1107392)))) (cse_1 (cse_0 (cse_29 (Int.ofNat (nat_lit 3872)) (Int.ofNat (nat_lit 511104)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 46)) (Int.ofNat (nat_lit 3703)) (Int.ofNat (nat_lit 620517))))))) (cse_1 (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 49)) (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 823543)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 52)) (Int.ofNat (nat_lit 8112)) (Int.ofNat (nat_lit 703040))))) (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 54)) (Int.ofNat (nat_lit 10935)) (Int.ofNat (nat_lit 177147)))) (cse_1 (cse_0 (cse_47 (Int.negSucc (nat_lit 6271)) (Int.ofNat (nat_lit 1404928)))) (cse_0 (cse_47 (Int.ofNat (nat_lit 10780)) (Int.ofNat (nat_lit 688744)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 57)) (Int.ofNat (nat_lit 5054)) (Int.ofNat (nat_lit 1351223)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 62)) (Int.negSucc (nat_lit 960)) (Int.ofNat (nat_lit 1876833))))) (cse_1 (cse_0 (cse_56 (Int.negSucc (nat_lit 33776)) (Int.ofNat (nat_lit 6517260)))) (cse_1 (cse_0 (cse_56 (Int.negSucc (nat_lit 3968)) (Int.ofNat (nat_lit 2000376)))) (cse_0 (cse_56 (Int.ofNat (nat_lit 11907)) (Int.ofNat (nat_lit 1500282))))))) (cse_1 (cse_1 (cse_0 (cse_73 (Int.negSucc (nat_lit 32767)) (Int.ofNat (nat_lit 6291456)))) (cse_0 (cse_73 (Int.ofNat (nat_lit 0))
    (Int.ofNat (nat_lit 2097152))))) (cse_1 (cse_0 (cse_73 (Int.ofNat (nat_lit 16384)) (Int.ofNat (nat_lit 0)))) (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 65)) (Int.ofNat (nat_lit 1414)) (Int.ofNat (nat_lit 2213459)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 68)) (Int.ofNat (nat_lit 18496)) (Int.ofNat (nat_lit 628864)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 69)) (Int.ofNat (nat_lit 2645)) (Int.ofNat (nat_lit 2725408)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 71)) (Int.negSucc (nat_lit 25204)) (Int.ofNat (nat_lit 5010754))))) (cse_1 (cse_0 (cse_70 (Int.negSucc (nat_lit 23651)) (Int.ofNat (nat_lit 4823064)))) (cse_0 (cse_70 (Int.ofNat (nat_lit 10368)) (Int.ofNat (nat_lit 2985984)))))) (cse_1 (cse_1 (cse_0 (cse_48 (Int.negSucc (nat_lit 31973)) (Int.ofNat (nat_lit 6613289)))) (cse_0 (cse_48 (Int.negSucc (nat_lit 15986)) (Int.ofNat (nat_lit 3890170))))) (cse_1 (cse_0 (cse_48 (Int.negSucc (nat_lit 10657)) (Int.ofNat (nat_lit 3501153)))) (cse_1 (cse_0 (cse_48 (Int.ofNat (nat_lit 21316)) (Int.ofNat (nat_lit 1167051)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 76)) (Int.ofNat (nat_lit 17328)) (Int.ofNat (nat_lit 3072832)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 80)) (Int.negSucc (nat_lit 62463)) (Int.ofNat (nat_lit 16269312)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 81)) (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 4782969))))) (cse_1 (cse_0 (cse_21 (Int.negSucc (nat_lit 79209)) (Int.ofNat (nat_lit 23263977)))) (cse_1 (cse_0 (cse_21 (Int.ofNat (nat_lit 15842))
    (Int.ofNat (nat_lit 6344721)))) (cse_0 (cse_21 (Int.ofNat (nat_lit 31684)) (Int.ofNat (nat_lit 3524845))))))) (cse_1 (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 91)) (Int.ofNat (nat_lit 24843)) (Int.ofNat (nat_lit 6028568)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 92)) (Int.negSucc (nat_lit 16927)) (Int.ofNat (nat_lit 7786880))))) (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 98)) (Int.ofNat (nat_lit 16807)) (Int.ofNat (nat_lit 9058973)))) (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 99)) (Int.negSucc (nat_lit 9800)) (Int.ofNat (nat_lit 9702990)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 101)) (Int.ofNat (nat_lit 10201)) (Int.ofNat (nat_lit 10303010))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 107)) (Int.negSucc (nat_lit 148836)) (Int.ofNat (nat_lit 58802064)))) (cse_0 (cse_49 (Int.negSucc (nat_lit 96227)) (Int.ofNat (nat_lit 32595048))))) (cse_1 (cse_0 (cse_49 (Int.negSucc (nat_lit 69983)) (Int.ofNat (nat_lit 22674816)))) (cse_1 (cse_0 (cse_49 (Int.ofNat (nat_lit 23328)) (Int.ofNat (nat_lit 12597120)))) (cse_0 (cse_49 (Int.ofNat (nat_lit 34992)) (Int.ofNat (nat_lit 11337408))))))) (cse_1 (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 112)) (Int.negSucc (nat_lit 112895)) (Int.ofNat (nat_lit 40742912)))) (cse_0 (cse_36 (Int.negSucc (nat_lit 140458)) (Int.ofNat (nat_lit 54830086))))) (cse_1 (cse_0 (cse_36 (Int.negSucc (nat_lit 102151)) (Int.ofNat (nat_lit 36072425)))) (cse_1 (cse_0 (cse_36 (Int.negSucc (nat_lit 25537)) (Int.ofNat (nat_lit 15871867)))) (cse_0 (cse_36 (Int.ofNat
    (nat_lit 9262)) (Int.ofNat (nat_lit 15312283)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_36 (Int.ofNat (nat_lit 51076)) (Int.ofNat (nat_lit 10100279)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 117)) (Int.negSucc (nat_lit 41066)) (Int.ofNat (nat_lit 19219356))))) (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 118)) (Int.negSucc (nat_lit 31328)) (Int.ofNat (nat_lit 18689489)))) (cse_1 (cse_0 (cse_14 (Int.ofNat (nat_lit 121)) (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 19487171)))) (cse_0 (cse_14 (Int.ofNat (nat_lit 122)) (Int.negSucc (nat_lit 152560)) (Int.ofNat (nat_lit 62873737))))))) (cse_1 (cse_1 (cse_0 (cse_11 (Int.negSucc (nat_lit 103)) (Int.negSucc (nat_lit 90755)) (Int.ofNat (nat_lit 20944848)))) (cse_0 (cse_16 (Int.negSucc (nat_lit 52203)) (Int.ofNat (nat_lit 9376016))))) (cse_1 (cse_0 (cse_16 (Int.negSucc (nat_lit 39723)) (Int.ofNat (nat_lit 3599024)))) (cse_1 (cse_0 (cse_11 (Int.negSucc (nat_lit 75)) (Int.negSucc (nat_lit 32519)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_60 (Int.negSucc (nat_lit 39255)) (Int.ofNat (nat_lit 7243568)))))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_60 (Int.negSucc (nat_lit 23715)) (Int.ofNat (nat_lit 2373472)))) (cse_0 (cse_11 (Int.negSucc (nat_lit 3)) (Int.negSucc (nat_lit 59)) (Int.ofNat (nat_lit 0))))) (cse_1 (cse_0 (cse_11 (Int.ofNat (nat_lit 0)) (Int.negSucc (nat_lit 483)) (Int.ofNat (nat_lit 10736)))) (cse_0 (cse_26 (Int.negSucc (nat_lit 675)) (Int.ofNat (nat_lit 13984)))))) (cse_1 (cse_1 (cse_0 (cse_26 (Int.negSucc
    (nat_lit 323)) (Int.ofNat (nat_lit 3264)))) (cse_0 (cse_26 (Int.negSucc (nat_lit 215)) (Int.ofNat (nat_lit 1104))))) (cse_1 (cse_0 (cse_26 (Int.negSucc (nat_lit 155)) (Int.ofNat (nat_lit 576)))) (cse_1 (cse_0 (cse_26 (Int.negSucc (nat_lit 123)) (Int.ofNat (nat_lit 736)))) (cse_0 (cse_26 (Int.negSucc (nat_lit 39)) (Int.ofNat (nat_lit 1280)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_26 (Int.ofNat (nat_lit 60)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_94 (Int.negSucc (nat_lit 2499)) (Int.ofNat (nat_lit 110704))))) (cse_1 (cse_0 (cse_94 (Int.negSucc (nat_lit 459)) (Int.ofNat (nat_lit 1904)))) (cse_1 (cse_0 (cse_94 (Int.negSucc (nat_lit 387)) (Int.ofNat (nat_lit 176)))) (cse_0 (cse_94 (Int.negSucc (nat_lit 255)) (Int.ofNat (nat_lit 2992))))))) (cse_1 (cse_1 (cse_0 (cse_94 (Int.negSucc (nat_lit 75)) (Int.ofNat (nat_lit 5648)))) (cse_0 (cse_11 (Int.ofNat (nat_lit 32)) (Int.negSucc (nat_lit 16383)) (Int.ofNat (nat_lit 1883296))))) (cse_1 (cse_0 (cse_11 (Int.ofNat (nat_lit 52)) (Int.negSucc (nat_lit 5403)) (Int.ofNat (nat_lit 789184)))) (cse_1 (cse_0 (cse_11 (Int.ofNat (nat_lit 72)) (Int.negSucc (nat_lit 29643)) (Int.ofNat (nat_lit 4133744)))) (cse_0 (cse_40 (Int.negSucc (nat_lit 24123)) (Int.ofNat (nat_lit 3366272))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_40 (Int.ofNat (nat_lit 32520)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_11 (Int.ofNat (nat_lit 80)) (Int.negSucc (nat_lit 6243)) (Int.ofNat (nat_lit 4329104))))) (cse_1 (cse_0 (cse_11 (Int.ofNat (nat_lit 84)) (Int.negSucc (nat_lit 23835))
    (Int.ofNat (nat_lit 4360256)))) (cse_0 (cse_11 (Int.ofNat (nat_lit 88)) (Int.ofNat (nat_lit 12512)) (Int.ofNat (nat_lit 7658576)))))) (cse_1 (cse_1 (cse_0 (cse_11 (Int.ofNat (nat_lit 116)) (Int.ofNat (nat_lit 22136)) (Int.ofNat (nat_lit 19280192)))) (cse_0 (cse_12 (Int.negSucc (nat_lit 114)) (Int.negSucc (nat_lit 130592)) (Int.ofNat (nat_lit 37212922))))) (cse_1 (cse_0 (cse_12 (Int.negSucc (nat_lit 62)) (Int.negSucc (nat_lit 26043)) (Int.ofNat (nat_lit 1097675)))) (cse_1 (cse_0 (cse_63 (Int.negSucc (nat_lit 1747)) (Int.ofNat (nat_lit 110025)))) (cse_0 (cse_63 (Int.negSucc (nat_lit 280)) (Int.ofNat (nat_lit 0)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_121 (Int.negSucc (nat_lit 3667)) (Int.ofNat (nat_lit 218339)))) (cse_0 (cse_121 (Int.ofNat (nat_lit 16)) (Int.ofNat (nat_lit 2087))))) (cse_1 (cse_0 (cse_12 (Int.ofNat (nat_lit 16)) (Int.negSucc (nat_lit 672)) (Int.ofNat (nat_lit 96561)))) (cse_1 (cse_0 (cse_20 (Int.negSucc (nat_lit 78055)) (Int.ofNat (nat_lit 20849165)))) (cse_0 (cse_20 (Int.negSucc (nat_lit 5055)) (Int.ofNat (nat_lit 3285))))))) (cse_1 (cse_1 (cse_0 (cse_20 (Int.negSucc (nat_lit 4443)) (Int.ofNat (nat_lit 53775)))) (cse_0 (cse_12 (Int.ofNat (nat_lit 50)) (Int.negSucc (nat_lit 14480)) (Int.ofNat (nat_lit 173825))))) (cse_1 (cse_0 (cse_12 (Int.ofNat (nat_lit 73)) (Int.negSucc (nat_lit 15007)) (Int.ofNat (nat_lit 2960675)))) (cse_1 (cse_0 (cse_12 (Int.ofNat (nat_lit 109)) (Int.negSucc (nat_lit 21148)) (Int.ofNat (nat_lit 13141844)))) (cse_0 (cse_12 (Int.ofNat (nat_lit 121))
    (Int.negSucc (nat_lit 77287)) (Int.ofNat (nat_lit 12711709)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_7 (Int.negSucc (nat_lit 85)) (Int.negSucc (nat_lit 92603)) (Int.ofNat (nat_lit 28098560)))) (cse_0 (cse_7 (Int.negSucc (nat_lit 73)) (Int.negSucc (nat_lit 51587)) (Int.ofNat (nat_lit 10006528))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 163295)) (Int.ofNat (nat_lit 71646120)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 161787)) (Int.ofNat (nat_lit 70700032)))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 160287)) (Int.ofNat (nat_lit 69762968)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 158795)) (Int.ofNat (nat_lit 68834880))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 157311)) (Int.ofNat (nat_lit 67915720)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 155835)) (Int.ofNat (nat_lit 67005440)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 154367)) (Int.ofNat (nat_lit 66103992)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 152907)) (Int.ofNat (nat_lit 65211328)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 151455)) (Int.ofNat (nat_lit 64327400))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 150011)) (Int.ofNat (nat_lit 63452160)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 148575)) (Int.ofNat (nat_lit 62585560)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 147147)) (Int.ofNat (nat_lit 61727552))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 145727)) (Int.ofNat (nat_lit 60878088)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 144315)) (Int.ofNat (nat_lit 60037120)))))
    (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 142911)) (Int.ofNat (nat_lit 59204600)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 141515)) (Int.ofNat (nat_lit 58380480)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 140127)) (Int.ofNat (nat_lit 57564712))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 138747)) (Int.ofNat (nat_lit 56757248)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 137375)) (Int.ofNat (nat_lit 55958040))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 136011)) (Int.ofNat (nat_lit 55167040)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 134655)) (Int.ofNat (nat_lit 54384200)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 133307)) (Int.ofNat (nat_lit 53609472))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 131967)) (Int.ofNat (nat_lit 52842808)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 130635)) (Int.ofNat (nat_lit 52084160))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 129311)) (Int.ofNat (nat_lit 51333480)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 127995)) (Int.ofNat (nat_lit 50590720)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 126687)) (Int.ofNat (nat_lit 49855832)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 125387)) (Int.ofNat (nat_lit 49128768)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 124095)) (Int.ofNat (nat_lit 48409480))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 122811)) (Int.ofNat (nat_lit 47697920)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 121535)) (Int.ofNat (nat_lit 46994040)))) (cse_0 (cse_76 (Int.negSucc
    (nat_lit 120267)) (Int.ofNat (nat_lit 46297792))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 119007)) (Int.ofNat (nat_lit 45609128)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 117755)) (Int.ofNat (nat_lit 44928000))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 116511)) (Int.ofNat (nat_lit 44254360)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 115275)) (Int.ofNat (nat_lit 43588160)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 114047)) (Int.ofNat (nat_lit 42929352))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 112827)) (Int.ofNat (nat_lit 42277888)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 111615)) (Int.ofNat (nat_lit 41633720))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 110411)) (Int.ofNat (nat_lit 40996800)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 109215)) (Int.ofNat (nat_lit 40367080)))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 108027)) (Int.ofNat (nat_lit 39744512)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 106847)) (Int.ofNat (nat_lit 39129048))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 105675)) (Int.ofNat (nat_lit 38520640)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 104511)) (Int.ofNat (nat_lit 37919240)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 103355)) (Int.ofNat (nat_lit 37324800)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 102207)) (Int.ofNat (nat_lit 36737272)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 101067)) (Int.ofNat (nat_lit 36156608))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 99935))
    (Int.ofNat (nat_lit 35582760)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 98811)) (Int.ofNat (nat_lit 35015680)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 97695)) (Int.ofNat (nat_lit 34455320))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 96587)) (Int.ofNat (nat_lit 33901632)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 95487)) (Int.ofNat (nat_lit 33354568))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 94395)) (Int.ofNat (nat_lit 32814080)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 93311)) (Int.ofNat (nat_lit 32280120)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 92235)) (Int.ofNat (nat_lit 31752640))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 91167)) (Int.ofNat (nat_lit 31231592)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 90107)) (Int.ofNat (nat_lit 30716928))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 89055)) (Int.ofNat (nat_lit 30208600)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 88011)) (Int.ofNat (nat_lit 29706560)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 86975)) (Int.ofNat (nat_lit 29210760))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 85947)) (Int.ofNat (nat_lit 28721152)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 84927)) (Int.ofNat (nat_lit 28237688))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 83915)) (Int.ofNat (nat_lit 27760320)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 82911)) (Int.ofNat (nat_lit 27289000)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 81915)) (Int.ofNat (nat_lit 26823680)))))))) (cse_1 (cse_1 (cse_1
    (cse_0 (cse_76 (Int.negSucc (nat_lit 80927)) (Int.ofNat (nat_lit 26364312)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 79947)) (Int.ofNat (nat_lit 25910848))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 78975)) (Int.ofNat (nat_lit 25463240)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 78011)) (Int.ofNat (nat_lit 25021440)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 77055)) (Int.ofNat (nat_lit 24585400))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 76107)) (Int.ofNat (nat_lit 24155072)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 75167)) (Int.ofNat (nat_lit 23730408))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 74235)) (Int.ofNat (nat_lit 23311360)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 73311)) (Int.ofNat (nat_lit 22897880)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 72395)) (Int.ofNat (nat_lit 22489920)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 71487)) (Int.ofNat (nat_lit 22087432)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 70587)) (Int.ofNat (nat_lit 21690368))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 69695)) (Int.ofNat (nat_lit 21298680)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 68811)) (Int.ofNat (nat_lit 20912320)))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 67935)) (Int.ofNat (nat_lit 20531240)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 67067)) (Int.ofNat (nat_lit 20155392))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 66207)) (Int.ofNat (nat_lit 19784728)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 65355)) (Int.ofNat
    (nat_lit 19419200)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 64511)) (Int.ofNat (nat_lit 19058760)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 63675)) (Int.ofNat (nat_lit 18703360)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 62847)) (Int.ofNat (nat_lit 18352952))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 62027)) (Int.ofNat (nat_lit 18007488)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 61215)) (Int.ofNat (nat_lit 17666920)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 60411)) (Int.ofNat (nat_lit 17331200))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 59615)) (Int.ofNat (nat_lit 17000280)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 58827)) (Int.ofNat (nat_lit 16674112))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 58047)) (Int.ofNat (nat_lit 16352648)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 57275)) (Int.ofNat (nat_lit 16035840)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 56511)) (Int.ofNat (nat_lit 15723640))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 55755)) (Int.ofNat (nat_lit 15416000)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 55007)) (Int.ofNat (nat_lit 15112872))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 54267)) (Int.ofNat (nat_lit 14814208)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 53535)) (Int.ofNat (nat_lit 14519960)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 52811)) (Int.ofNat (nat_lit 14230080))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 52095)) (Int.ofNat (nat_lit 13944520)))) (cse_0 (cse_76 (Int.negSucc
    (nat_lit 51387)) (Int.ofNat (nat_lit 13663232))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 50687)) (Int.ofNat (nat_lit 13386168)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 49995)) (Int.ofNat (nat_lit 13113280)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 49311)) (Int.ofNat (nat_lit 12844520)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 48635)) (Int.ofNat (nat_lit 12579840)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 47967)) (Int.ofNat (nat_lit 12319192))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 47307)) (Int.ofNat (nat_lit 12062528)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 46655)) (Int.ofNat (nat_lit 11809800)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 46011)) (Int.ofNat (nat_lit 11560960))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 45375)) (Int.ofNat (nat_lit 11315960)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 44747)) (Int.ofNat (nat_lit 11074752))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 44127)) (Int.ofNat (nat_lit 10837288)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 43515)) (Int.ofNat (nat_lit 10603520)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 42911)) (Int.ofNat (nat_lit 10373400)))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 42315)) (Int.ofNat (nat_lit 10146880)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 41727)) (Int.ofNat (nat_lit 9923912))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 41147)) (Int.ofNat (nat_lit 9704448)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 40575)) (Int.ofNat
    (nat_lit 9488440)))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 40011)) (Int.ofNat (nat_lit 9275840)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 39455)) (Int.ofNat (nat_lit 9066600))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 38907)) (Int.ofNat (nat_lit 8860672)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 38367)) (Int.ofNat (nat_lit 8658008)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 37835)) (Int.ofNat (nat_lit 8458560)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 37311)) (Int.ofNat (nat_lit 8262280)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 36795)) (Int.ofNat (nat_lit 8069120))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 36287)) (Int.ofNat (nat_lit 7879032)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 35787)) (Int.ofNat (nat_lit 7691968)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 35295)) (Int.ofNat (nat_lit 7507880))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 34811)) (Int.ofNat (nat_lit 7326720)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 34335)) (Int.ofNat (nat_lit 7148440))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 33867)) (Int.ofNat (nat_lit 6972992)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 33407)) (Int.ofNat (nat_lit 6800328)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 32955)) (Int.ofNat (nat_lit 6630400))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 32511)) (Int.ofNat (nat_lit 6463160)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 32075)) (Int.ofNat (nat_lit 6298560))))) (cse_1 (cse_0 (cse_76 (Int.negSucc
    (nat_lit 31647)) (Int.ofNat (nat_lit 6136552)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 31227)) (Int.ofNat (nat_lit 5977088)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 30815)) (Int.ofNat (nat_lit 5820120))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 30411)) (Int.ofNat (nat_lit 5665600)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 30015)) (Int.ofNat (nat_lit 5513480))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 29627)) (Int.ofNat (nat_lit 5363712)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 29247)) (Int.ofNat (nat_lit 5216248)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 28875)) (Int.ofNat (nat_lit 5071040)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 28511)) (Int.ofNat (nat_lit 4928040)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 28155)) (Int.ofNat (nat_lit 4787200))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 27807)) (Int.ofNat (nat_lit 4648472)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 27467)) (Int.ofNat (nat_lit 4511808)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 27135)) (Int.ofNat (nat_lit 4377160))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 26811)) (Int.ofNat (nat_lit 4244480)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 26495)) (Int.ofNat (nat_lit 4113720))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 26187)) (Int.ofNat (nat_lit 3984832)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 25887)) (Int.ofNat (nat_lit 3857768)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 25595)) (Int.ofNat (nat_lit 3732480)))))))))) (cse_1 (cse_1 (cse_1 (cse_1
    (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 25311)) (Int.ofNat (nat_lit 3608920)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 25035)) (Int.ofNat (nat_lit 3487040))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 24767)) (Int.ofNat (nat_lit 3366792)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 24507)) (Int.ofNat (nat_lit 3248128)))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 24255)) (Int.ofNat (nat_lit 3131000)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 24011)) (Int.ofNat (nat_lit 3015360))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 23775)) (Int.ofNat (nat_lit 2901160)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 23547)) (Int.ofNat (nat_lit 2788352)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 23327)) (Int.ofNat (nat_lit 2676888)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 23115)) (Int.ofNat (nat_lit 2566720)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 22911)) (Int.ofNat (nat_lit 2457800))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 22715)) (Int.ofNat (nat_lit 2350080)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 22527)) (Int.ofNat (nat_lit 2243512)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 22347)) (Int.ofNat (nat_lit 2138048))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 22175)) (Int.ofNat (nat_lit 2033640)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 22011)) (Int.ofNat (nat_lit 1930240))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 21855)) (Int.ofNat (nat_lit 1827800)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 21707)) (Int.ofNat (nat_lit 1726272))))
    (cse_0 (cse_76 (Int.negSucc (nat_lit 21567)) (Int.ofNat (nat_lit 1625608))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 21435)) (Int.ofNat (nat_lit 1525760)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 21311)) (Int.ofNat (nat_lit 1426680))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 21195)) (Int.ofNat (nat_lit 1328320)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 21087)) (Int.ofNat (nat_lit 1230632)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 20987)) (Int.ofNat (nat_lit 1133568))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 20895)) (Int.ofNat (nat_lit 1037080)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 20811)) (Int.ofNat (nat_lit 941120))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 20735)) (Int.ofNat (nat_lit 845640)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 20667)) (Int.ofNat (nat_lit 750592)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 20607)) (Int.ofNat (nat_lit 655928)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 20555)) (Int.ofNat (nat_lit 561600)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 20511)) (Int.ofNat (nat_lit 467560))))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 20475)) (Int.ofNat (nat_lit 373760)))) (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 20447)) (Int.ofNat (nat_lit 280152)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 20427)) (Int.ofNat (nat_lit 186688))))))) (cse_1 (cse_1 (cse_0 (cse_76 (Int.negSucc (nat_lit 20415)) (Int.ofNat (nat_lit 93320)))) (cse_0 (cse_76 (Int.negSucc (nat_lit 20411)) (Int.ofNat (nat_lit 0)))))
    (cse_1 (cse_0 (cse_7 (Int.negSucc (nat_lit 25)) (Int.negSucc (nat_lit 4387)) (Int.ofNat (nat_lit 0)))) (cse_1 (cse_0 (cse_17 (Int.negSucc (nat_lit 46459)) (Int.ofNat (nat_lit 11362304)))) (cse_0 (cse_17 (Int.negSucc (nat_lit 28219)) (Int.ofNat (nat_lit 5758976))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_17 (Int.negSucc (nat_lit 10555)) (Int.ofNat (nat_lit 1613824)))) (cse_0 (cse_68 (Int.negSucc (nat_lit 87035)) (Int.ofNat (nat_lit 26900800))))) (cse_1 (cse_0 (cse_68 (Int.negSucc (nat_lit 33995)) (Int.ofNat (nat_lit 7028480)))) (cse_0 (cse_68 (Int.negSucc (nat_lit 6635)) (Int.ofNat (nat_lit 851200)))))) (cse_1 (cse_1 (cse_0 (cse_68 (Int.negSucc (nat_lit 2987)) (Int.ofNat (nat_lit 330752)))) (cse_0 (cse_68 (Int.negSucc (nat_lit 1355)) (Int.ofNat (nat_lit 21760))))) (cse_1 (cse_0 (cse_123 (Int.negSucc (nat_lit 31747)) (Int.ofNat (nat_lit 6195200)))) (cse_1 (cse_0 (cse_123 (Int.negSucc (nat_lit 1539)) (Int.ofNat (nat_lit 153600)))) (cse_0 (cse_123 (Int.negSucc (nat_lit 771)) (Int.ofNat (nat_lit 0)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_83 (Int.negSucc (nat_lit 3395)) (Int.ofNat (nat_lit 285376)))) (cse_0 (cse_83 (Int.negSucc (nat_lit 119)) (Int.ofNat (nat_lit 9464))))) (cse_1 (cse_0 (cse_7 (Int.ofNat (nat_lit 2)) (Int.negSucc (nat_lit 139)) (Int.ofNat (nat_lit 46592)))) (cse_1 (cse_0 (cse_7 (Int.ofNat (nat_lit 6)) (Int.negSucc (nat_lit 2595)) (Int.ofNat (nat_lit 156160)))) (cse_0 (cse_37 (Int.negSucc (nat_lit 76027)) (Int.ofNat (nat_lit 20152320))))))) (cse_1
    (cse_1 (cse_0 (cse_37 (Int.negSucc (nat_lit 4859)) (Int.ofNat (nat_lit 225280)))) (cse_0 (cse_37 (Int.negSucc (nat_lit 3451)) (Int.ofNat (nat_lit 168960))))) (cse_1 (cse_0 (cse_37 (Int.ofNat (nat_lit 772)) (Int.ofNat (nat_lit 0)))) (cse_1 (cse_0 (cse_7 (Int.ofNat (nat_lit 14)) (Int.negSucc (nat_lit 1363)) (Int.ofNat (nat_lit 217600)))) (cse_0 (cse_71 (Int.negSucc (nat_lit 40175)) (Int.ofNat (nat_lit 6957576))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_71 (Int.negSucc (nat_lit 8459)) (Int.ofNat (nat_lit 297216)))) (cse_0 (cse_71 (Int.negSucc (nat_lit 6155)) (Int.ofNat (nat_lit 186624))))) (cse_1 (cse_0 (cse_71 (Int.ofNat (nat_lit 1620)) (Int.ofNat (nat_lit 186624)))) (cse_1 (cse_0 (cse_119 (Int.negSucc (nat_lit 61763)) (Int.ofNat (nat_lit 13677568)))) (cse_0 (cse_119 (Int.negSucc (nat_lit 19139)) (Int.ofNat (nat_lit 1667072))))))) (cse_1 (cse_1 (cse_0 (cse_74 (Int.negSucc (nat_lit 17115)) (Int.ofNat (nat_lit 1075200)))) (cse_0 (cse_74 (Int.negSucc (nat_lit 12075)) (Int.ofNat (nat_lit 329280))))) (cse_1 (cse_0 (cse_74 (Int.negSucc (nat_lit 8155)) (Int.ofNat (nat_lit 250880)))) (cse_1 (cse_0 (cse_74 (Int.negSucc (nat_lit 5215)) (Int.ofNat (nat_lit 480200)))) (cse_0 (cse_74 (Int.ofNat (nat_lit 1364)) (Int.ofNat (nat_lit 624960)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_74 (Int.ofNat (nat_lit 4388)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_96 (Int.negSucc (nat_lit 29723)) (Int.ofNat (nat_lit 3058880))))) (cse_1 (cse_0 (cse_96 (Int.negSucc (nat_lit 15503)) (Int.ofNat (nat_lit 268600))))
    (cse_1 (cse_0 (cse_7 (Int.ofNat (nat_lit 38)) (Int.negSucc (nat_lit 156835)) (Int.ofNat (nat_lit 57419776)))) (cse_0 (cse_59 (Int.negSucc (nat_lit 25955)) (Int.ofNat (nat_lit 1016000))))))) (cse_1 (cse_1 (cse_0 (cse_59 (Int.negSucc (nat_lit 23635)) (Int.ofNat (nat_lit 533760)))) (cse_0 (cse_59 (Int.negSucc (nat_lit 20855)) (Int.ofNat (nat_lit 27800))))) (cse_1 (cse_0 (cse_59 (Int.negSucc (nat_lit 20755)) (Int.ofNat (nat_lit 38400)))) (cse_1 (cse_0 (cse_59 (Int.negSucc (nat_lit 20195)) (Int.ofNat (nat_lit 134720)))) (cse_0 (cse_59 (Int.negSucc (nat_lit 15955)) (Int.ofNat (nat_lit 864000)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_59 (Int.negSucc (nat_lit 12515)) (Int.ofNat (nat_lit 1378880)))) (cse_0 (cse_59 (Int.ofNat (nat_lit 3052)) (Int.ofNat (nat_lit 2562048))))) (cse_1 (cse_0 (cse_7 (Int.ofNat (nat_lit 50)) (Int.negSucc (nat_lit 27211)) (Int.ofNat (nat_lit 782080)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 162771)) (Int.ofNat (nat_lit 58433984)))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 161063)) (Int.ofNat (nat_lit 57433320)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 159363)) (Int.ofNat (nat_lit 56442880))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 157671)) (Int.ofNat (nat_lit 55462616)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 155987)) (Int.ofNat (nat_lit 54492480)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 154311)) (Int.ofNat (nat_lit 53532424)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 152643)) (Int.ofNat (nat_lit 52582400))))
    (cse_0 (cse_87 (Int.negSucc (nat_lit 150983)) (Int.ofNat (nat_lit 51642360))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 149331)) (Int.ofNat (nat_lit 50712256)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 147687)) (Int.ofNat (nat_lit 49792040)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 146051)) (Int.ofNat (nat_lit 48881664))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 144423)) (Int.ofNat (nat_lit 47981080)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 142803)) (Int.ofNat (nat_lit 47090240))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 141191)) (Int.ofNat (nat_lit 46209096)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 139587)) (Int.ofNat (nat_lit 45337600)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 137991)) (Int.ofNat (nat_lit 44475704))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 136403)) (Int.ofNat (nat_lit 43623360)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 134823)) (Int.ofNat (nat_lit 42780520))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 133251)) (Int.ofNat (nat_lit 41947136)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 131687)) (Int.ofNat (nat_lit 41123160)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 130131)) (Int.ofNat (nat_lit 40308544))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 128583)) (Int.ofNat (nat_lit 39503240)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 127043)) (Int.ofNat (nat_lit 38707200))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 125511)) (Int.ofNat (nat_lit 37920376)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 123987))
    (Int.ofNat (nat_lit 37142720)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 122471)) (Int.ofNat (nat_lit 36374184)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 120963)) (Int.ofNat (nat_lit 35614720)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 119463)) (Int.ofNat (nat_lit 34864280))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 117971)) (Int.ofNat (nat_lit 34122816)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 116487)) (Int.ofNat (nat_lit 33390280)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 115011)) (Int.ofNat (nat_lit 32666624))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 113543)) (Int.ofNat (nat_lit 31951800)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 112083)) (Int.ofNat (nat_lit 31245760))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 110631)) (Int.ofNat (nat_lit 30548456)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 109187)) (Int.ofNat (nat_lit 29859840)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 107751)) (Int.ofNat (nat_lit 29179864))))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 106323)) (Int.ofNat (nat_lit 28508480)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 104903)) (Int.ofNat (nat_lit 27845640))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 103491)) (Int.ofNat (nat_lit 27191296)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 102087)) (Int.ofNat (nat_lit 26545400)))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 100691)) (Int.ofNat (nat_lit 25907904)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 99303))
    (Int.ofNat (nat_lit 25278760))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 97923)) (Int.ofNat (nat_lit 24657920)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 96551)) (Int.ofNat (nat_lit 24045336)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 95187)) (Int.ofNat (nat_lit 23440960)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 93831)) (Int.ofNat (nat_lit 22844744)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 92483)) (Int.ofNat (nat_lit 22256640))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 91143)) (Int.ofNat (nat_lit 21676600)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 89811)) (Int.ofNat (nat_lit 21104576)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 88487)) (Int.ofNat (nat_lit 20540520))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 87171)) (Int.ofNat (nat_lit 19984384)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 85863)) (Int.ofNat (nat_lit 19436120))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 84563)) (Int.ofNat (nat_lit 18895680)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 83271)) (Int.ofNat (nat_lit 18363016)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 81987)) (Int.ofNat (nat_lit 17838080))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 80711)) (Int.ofNat (nat_lit 17320824)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 79443)) (Int.ofNat (nat_lit 16811200))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 78183)) (Int.ofNat (nat_lit 16309160)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 76931)) (Int.ofNat (nat_lit 15814656)))) (cse_0
    (cse_87 (Int.negSucc (nat_lit 75687)) (Int.ofNat (nat_lit 15327640))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 74451)) (Int.ofNat (nat_lit 14848064)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 73223)) (Int.ofNat (nat_lit 14375880))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 72003)) (Int.ofNat (nat_lit 13911040)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 70791)) (Int.ofNat (nat_lit 13453496)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 69587)) (Int.ofNat (nat_lit 13003200)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 68391)) (Int.ofNat (nat_lit 12560104)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 67203)) (Int.ofNat (nat_lit 12124160))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 66023)) (Int.ofNat (nat_lit 11695320)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 64851)) (Int.ofNat (nat_lit 11273536)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 63687)) (Int.ofNat (nat_lit 10858760))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 62531)) (Int.ofNat (nat_lit 10450944)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 61383)) (Int.ofNat (nat_lit 10050040))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 60243)) (Int.ofNat (nat_lit 9656000)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 59111)) (Int.ofNat (nat_lit 9268776)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 57987)) (Int.ofNat (nat_lit 8888320)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 56871)) (Int.ofNat (nat_lit 8514584)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 55763))
    (Int.ofNat (nat_lit 8147520))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 54663)) (Int.ofNat (nat_lit 7787080)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 53571)) (Int.ofNat (nat_lit 7433216)))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 52487)) (Int.ofNat (nat_lit 7085880)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 51411)) (Int.ofNat (nat_lit 6745024))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 50343)) (Int.ofNat (nat_lit 6410600)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 49283)) (Int.ofNat (nat_lit 6082560)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 48231)) (Int.ofNat (nat_lit 5760856)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 47187)) (Int.ofNat (nat_lit 5445440)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 46151)) (Int.ofNat (nat_lit 5136264))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 45123)) (Int.ofNat (nat_lit 4833280)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 44103)) (Int.ofNat (nat_lit 4536440)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 43091)) (Int.ofNat (nat_lit 4245696))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 42087)) (Int.ofNat (nat_lit 3961000)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 41091)) (Int.ofNat (nat_lit 3682304))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 40103)) (Int.ofNat (nat_lit 3409560)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 39123)) (Int.ofNat (nat_lit 3142720)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 38151)) (Int.ofNat (nat_lit 2881736))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc
    (nat_lit 37187)) (Int.ofNat (nat_lit 2626560)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 36231)) (Int.ofNat (nat_lit 2377144))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 35283)) (Int.ofNat (nat_lit 2133440)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 34343)) (Int.ofNat (nat_lit 1895400)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 33411)) (Int.ofNat (nat_lit 1662976))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 32487)) (Int.ofNat (nat_lit 1436120)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 31571)) (Int.ofNat (nat_lit 1214784))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 30663)) (Int.ofNat (nat_lit 998920)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 29763)) (Int.ofNat (nat_lit 788480)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 28871)) (Int.ofNat (nat_lit 583416)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 27987)) (Int.ofNat (nat_lit 383680)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 27111)) (Int.ofNat (nat_lit 189224))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 25383)) (Int.ofNat (nat_lit 184040)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 24531)) (Int.ofNat (nat_lit 362944)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 23687)) (Int.ofNat (nat_lit 536760))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 22851)) (Int.ofNat (nat_lit 705536)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 22023)) (Int.ofNat (nat_lit 869320))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 21203)) (Int.ofNat (nat_lit 1028160)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 20391))
    (Int.ofNat (nat_lit 1182104)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 19587)) (Int.ofNat (nat_lit 1331200))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 18791)) (Int.ofNat (nat_lit 1475496)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 18003)) (Int.ofNat (nat_lit 1615040))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 17223)) (Int.ofNat (nat_lit 1749880)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 16451)) (Int.ofNat (nat_lit 1880064)))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 15687)) (Int.ofNat (nat_lit 2005640)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 14931)) (Int.ofNat (nat_lit 2126656))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 14183)) (Int.ofNat (nat_lit 2243160)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 13443)) (Int.ofNat (nat_lit 2355200)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 12711)) (Int.ofNat (nat_lit 2462824)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 11987)) (Int.ofNat (nat_lit 2566080)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 11271)) (Int.ofNat (nat_lit 2665016))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 10563)) (Int.ofNat (nat_lit 2759680)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 9863)) (Int.ofNat (nat_lit 2850120)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 9171)) (Int.ofNat (nat_lit 2936384))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 8487)) (Int.ofNat (nat_lit 3018520)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 7811)) (Int.ofNat (nat_lit 3096576))))) (cse_1 (cse_0 (cse_87
    (Int.negSucc (nat_lit 7143)) (Int.ofNat (nat_lit 3170600)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 6483)) (Int.ofNat (nat_lit 3240640)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 5831)) (Int.ofNat (nat_lit 3306744))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 5187)) (Int.ofNat (nat_lit 3368960)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 4551)) (Int.ofNat (nat_lit 3427336))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 3923)) (Int.ofNat (nat_lit 3481920)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 3303)) (Int.ofNat (nat_lit 3532760)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 2691)) (Int.ofNat (nat_lit 3579904))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 2087)) (Int.ofNat (nat_lit 3623400)))) (cse_0 (cse_87 (Int.negSucc (nat_lit 1491)) (Int.ofNat (nat_lit 3663296))))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 903)) (Int.ofNat (nat_lit 3699640)))) (cse_1 (cse_0 (cse_87 (Int.negSucc (nat_lit 323)) (Int.ofNat (nat_lit 3732480)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 248)) (Int.ofNat (nat_lit 3761864)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 812)) (Int.ofNat (nat_lit 3787840)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 1368)) (Int.ofNat (nat_lit 3810456))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 1916)) (Int.ofNat (nat_lit 3829760)))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 2456)) (Int.ofNat (nat_lit 3845800)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 2988)) (Int.ofNat (nat_lit 3858624))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat
    (nat_lit 3512)) (Int.ofNat (nat_lit 3868280)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 4028)) (Int.ofNat (nat_lit 3874816))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 4536)) (Int.ofNat (nat_lit 3878280)))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 5036)) (Int.ofNat (nat_lit 3878720)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 5528)) (Int.ofNat (nat_lit 3876184)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 6012)) (Int.ofNat (nat_lit 3870720)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 6488)) (Int.ofNat (nat_lit 3862376))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 6956)) (Int.ofNat (nat_lit 3851200)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 7416)) (Int.ofNat (nat_lit 3837240)))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 7868)) (Int.ofNat (nat_lit 3820544)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 8312)) (Int.ofNat (nat_lit 3801160))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 8748)) (Int.ofNat (nat_lit 3779136)))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 9176)) (Int.ofNat (nat_lit 3754520)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 9596)) (Int.ofNat (nat_lit 3727360)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 10008)) (Int.ofNat (nat_lit 3697704)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 10412)) (Int.ofNat (nat_lit 3665600))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 10808)) (Int.ofNat (nat_lit 3631096)))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 11196)) (Int.ofNat (nat_lit 3594240)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 11576)) (Int.ofNat (nat_lit 3555080)))))))
    (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 11948)) (Int.ofNat (nat_lit 3513664)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 12312)) (Int.ofNat (nat_lit 3470040))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 12668)) (Int.ofNat (nat_lit 3424256)))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 13016)) (Int.ofNat (nat_lit 3376360)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 13356)) (Int.ofNat (nat_lit 3326400))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 13688)) (Int.ofNat (nat_lit 3274424)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 14012)) (Int.ofNat (nat_lit 3220480))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 14328)) (Int.ofNat (nat_lit 3164616)))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 14636)) (Int.ofNat (nat_lit 3106880)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 14936)) (Int.ofNat (nat_lit 3047320))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 15228)) (Int.ofNat (nat_lit 2985984)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 15512)) (Int.ofNat (nat_lit 2922920))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 15788)) (Int.ofNat (nat_lit 2858176)))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 16056)) (Int.ofNat (nat_lit 2791800)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 16316)) (Int.ofNat (nat_lit 2723840)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 16568)) (Int.ofNat (nat_lit 2654344)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 16812)) (Int.ofNat (nat_lit 2583360))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 17048)) (Int.ofNat (nat_lit 2510936)))) (cse_1 (cse_0
    (cse_87 (Int.ofNat (nat_lit 17276)) (Int.ofNat (nat_lit 2437120)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 17496)) (Int.ofNat (nat_lit 2361960))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 17708)) (Int.ofNat (nat_lit 2285504)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 17912)) (Int.ofNat (nat_lit 2207800))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 18108)) (Int.ofNat (nat_lit 2128896)))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 18296)) (Int.ofNat (nat_lit 2048840)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 18476)) (Int.ofNat (nat_lit 1967680)))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 18648)) (Int.ofNat (nat_lit 1885464)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 18812)) (Int.ofNat (nat_lit 1802240))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 18968)) (Int.ofNat (nat_lit 1718056)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 19116)) (Int.ofNat (nat_lit 1632960)))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 19256)) (Int.ofNat (nat_lit 1547000)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 19388)) (Int.ofNat (nat_lit 1460224))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 19512)) (Int.ofNat (nat_lit 1372680)))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 19628)) (Int.ofNat (nat_lit 1284416)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 19736)) (Int.ofNat (nat_lit 1195480)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 19836)) (Int.ofNat (nat_lit 1105920)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 19928)) (Int.ofNat (nat_lit 1015784))))) (cse_1
    (cse_0 (cse_87 (Int.ofNat (nat_lit 20012)) (Int.ofNat (nat_lit 925120)))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 20088)) (Int.ofNat (nat_lit 833976)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 20156)) (Int.ofNat (nat_lit 742400))))))) (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 20216)) (Int.ofNat (nat_lit 650440)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 20268)) (Int.ofNat (nat_lit 558144))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 20312)) (Int.ofNat (nat_lit 465560)))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 20348)) (Int.ofNat (nat_lit 372736)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 20376)) (Int.ofNat (nat_lit 279720))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 20396)) (Int.ofNat (nat_lit 186560)))) (cse_0 (cse_87 (Int.ofNat (nat_lit 20408)) (Int.ofNat (nat_lit 93304))))) (cse_1 (cse_0 (cse_87 (Int.ofNat (nat_lit 20412)) (Int.ofNat (nat_lit 0)))) (cse_1 (cse_0 (cse_91 (Int.negSucc (nat_lit 36163)) (Int.ofNat (nat_lit 1015232)))) (cse_0 (cse_91 (Int.negSucc (nat_lit 33843)) (Int.ofNat (nat_lit 423168))))))) (cse_1 (cse_1 (cse_0 (cse_91 (Int.negSucc (nat_lit 31639)) (Int.ofNat (nat_lit 127832)))) (cse_0 (cse_91 (Int.negSucc (nat_lit 30963)) (Int.ofNat (nat_lit 287232))))) (cse_1 (cse_0 (cse_91 (Int.ofNat (nat_lit 10700)) (Int.ofNat (nat_lit 5545728)))) (cse_1 (cse_0 (cse_105 (Int.negSucc (nat_lit 60091)) (Int.ofNat (nat_lit 5718016)))) (cse_0 (cse_105 (Int.negSucc (nat_lit 41083)) (Int.ofNat (nat_lit 409600)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_105
    (Int.ofNat (nat_lit 1348)) (Int.ofNat (nat_lit 8556544)))) (cse_0 (cse_105 (Int.ofNat (nat_lit 6916)) (Int.ofNat (nat_lit 8934400))))) (cse_1 (cse_0 (cse_25 (Int.negSucc (nat_lit 155659)) (Int.ofNat (nat_lit 48206592)))) (cse_1 (cse_0 (cse_25 (Int.negSucc (nat_lit 144683)) (Int.ofNat (nat_lit 42060032)))) (cse_0 (cse_25 (Int.negSucc (nat_lit 74123)) (Int.ofNat (nat_lit 8743168))))))) (cse_1 (cse_1 (cse_0 (cse_25 (Int.negSucc (nat_lit 61963)) (Int.ofNat (nat_lit 4263168)))) (cse_0 (cse_25 (Int.negSucc (nat_lit 53179)) (Int.ofNat (nat_lit 1393728))))) (cse_1 (cse_0 (cse_25 (Int.negSucc (nat_lit 40939)) (Int.ofNat (nat_lit 2637312)))) (cse_1 (cse_0 (cse_25 (Int.negSucc (nat_lit 24143)) (Int.ofNat (nat_lit 6910568)))) (cse_0 (cse_25 (Int.negSucc (nat_lit 7483)) (Int.ofNat (nat_lit 10075968)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_25 (Int.ofNat (nat_lit 32500)) (Int.ofNat (nat_lit 10875648)))) (cse_0 (cse_120 (Int.negSucc (nat_lit 48835)) (Int.ofNat (nat_lit 1715200))))) (cse_1 (cse_0 (cse_120 (Int.negSucc (nat_lit 23107)) (Int.ofNat (nat_lit 8507392)))) (cse_0 (cse_7 (Int.ofNat (nat_lit 90)) (Int.negSucc (nat_lit 33371)) (Int.ofNat (nat_lit 7464960)))))) (cse_1 (cse_1 (cse_0 (cse_7 (Int.ofNat (nat_lit 98)) (Int.ofNat (nat_lit 29284)) (Int.ofNat (nat_lit 20077376)))) (cse_0 (cse_85 (Int.negSucc (nat_lit 144151)) (Int.ofNat (nat_lit 31742200))))) (cse_1 (cse_0 (cse_85 (Int.negSucc (nat_lit 109459)) (Int.ofNat (nat_lit 14049280)))) (cse_1 (cse_0 (cse_85 (Int.negSucc (nat_lit 71827))
    (Int.ofNat (nat_lit 5143040)))) (cse_0 (cse_7 (Int.ofNat (nat_lit 118)) (Int.negSucc (nat_lit 68035)) (Int.ofNat (nat_lit 10776576)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_8 (Int.negSucc (nat_lit 111)) (Int.negSucc (nat_lit 105983)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_8 (Int.negSucc (nat_lit 107)) (Int.negSucc (nat_lit 138303)) (Int.ofNat (nat_lit 49050496))))) (cse_1 (cse_0 (cse_8 (Int.negSucc (nat_lit 102)) (Int.negSucc (nat_lit 147615)) (Int.ofNat (nat_lit 59872915)))) (cse_1 (cse_0 (cse_8 (Int.negSucc (nat_lit 57)) (Int.negSucc (nat_lit 76640)) (Int.ofNat (nat_lit 27073455)))) (cse_0 (cse_8 (Int.negSucc (nat_lit 47)) (Int.negSucc (nat_lit 42495)) (Int.ofNat (nat_lit 12124160))))))) (cse_1 (cse_1 (cse_0 (cse_8 (Int.negSucc (nat_lit 41)) (Int.negSucc (nat_lit 135168)) (Int.ofNat (nat_lit 57266495)))) (cse_0 (cse_8 (Int.negSucc (nat_lit 37)) (Int.negSucc (nat_lit 87864)) (Int.ofNat (nat_lit 31480685))))) (cse_1 (cse_0 (cse_8 (Int.negSucc (nat_lit 36)) (Int.negSucc (nat_lit 119808)) (Int.ofNat (nat_lit 47840000)))) (cse_1 (cse_0 (cse_8 (Int.negSucc (nat_lit 31)) (Int.negSucc (nat_lit 7679)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_8 (Int.negSucc (nat_lit 30)) (Int.negSucc (nat_lit 82530)) (Int.ofNat (nat_lit 28166248))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_8 (Int.negSucc (nat_lit 12)) (Int.negSucc (nat_lit 1640)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_8 (Int.ofNat (nat_lit 1)) (Int.negSucc (nat_lit 3822)) (Int.ofNat (nat_lit 539186))))) (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 2))
    (Int.negSucc (nat_lit 0)) (Int.ofNat (nat_lit 112255)))) (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 4)) (Int.negSucc (nat_lit 3455)) (Int.ofNat (nat_lit 496512)))) (cse_0 (cse_46 (Int.negSucc (nat_lit 25743)) (Int.ofNat (nat_lit 3663680))))))) (cse_1 (cse_1 (cse_0 (cse_46 (Int.negSucc (nat_lit 6243)) (Int.ofNat (nat_lit 665320)))) (cse_0 (cse_46 (Int.negSucc (nat_lit 63)) (Int.ofNat (nat_lit 273920))))) (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 12)) (Int.negSucc (nat_lit 9615)) (Int.ofNat (nat_lit 827200)))) (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 13)) (Int.ofNat (nat_lit 1641)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_44 (Int.negSucc (nat_lit 8175)) (Int.ofNat (nat_lit 746105)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_44 (Int.negSucc (nat_lit 1635)) (Int.ofNat (nat_lit 706865)))) (cse_0 (cse_8 (Int.ofNat (nat_lit 23)) (Int.negSucc (nat_lit 13488)) (Int.ofNat (nat_lit 829790))))) (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 24)) (Int.negSucc (nat_lit 20031)) (Int.ofNat (nat_lit 1244672)))) (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 28)) (Int.negSucc (nat_lit 18063)) (Int.ofNat (nat_lit 857920)))) (cse_0 (cse_52 (Int.negSucc (nat_lit 62975)) (Int.ofNat (nat_lit 11304960))))))) (cse_1 (cse_1 (cse_0 (cse_52 (Int.negSucc (nat_lit 26175)) (Int.ofNat (nat_lit 1354240)))) (cse_0 (cse_52 (Int.negSucc (nat_lit 16895)) (Int.ofNat (nat_lit 983040))))) (cse_1 (cse_0 (cse_52 (Int.negSucc (nat_lit 5775)) (Int.ofNat (nat_lit 1828160)))) (cse_1 (cse_0 (cse_52 (Int.negSucc (nat_lit 4095)) (Int.ofNat (nat_lit 1884160))))
    (cse_0 (cse_52 (Int.ofNat (nat_lit 7680)) (Int.ofNat (nat_lit 0))))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 33)) (Int.negSucc (nat_lit 22638)) (Int.ofNat (nat_lit 867770)))) (cse_0 (cse_72 (Int.negSucc (nat_lit 60927)) (Int.ofNat (nat_lit 9920384))))) (cse_1 (cse_0 (cse_72 (Int.ofNat (nat_lit 4256)) (Int.ofNat (nat_lit 2098304)))) (cse_0 (cse_8 (Int.ofNat (nat_lit 50)) (Int.negSucc (nat_lit 15624)) (Int.ofNat (nat_lit 3799835)))))) (cse_1 (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 51)) (Int.negSucc (nat_lit 35508)) (Int.ofNat (nat_lit 622826)))) (cse_0 (cse_8 (Int.ofNat (nat_lit 52)) (Int.negSucc (nat_lit 28095)) (Int.ofNat (nat_lit 2188160))))) (cse_1 (cse_0 (cse_115 (Int.negSucc (nat_lit 54945)) (Int.ofNat (nat_lit 3518515)))) (cse_1 (cse_0 (cse_115 (Int.negSucc (nat_lit 45843)) (Int.ofNat (nat_lit 959669)))) (cse_0 (cse_115 (Int.negSucc (nat_lit 40755)) (Int.ofNat (nat_lit 623755)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_115 (Int.negSucc (nat_lit 29019)) (Int.ofNat (nat_lit 3179035)))) (cse_0 (cse_115 (Int.negSucc (nat_lit 6105)) (Int.ofNat (nat_lit 6444845))))) (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 59)) (Int.negSucc (nat_lit 91536)) (Int.ofNat (nat_lit 16158788)))) (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 62)) (Int.negSucc (nat_lit 48240)) (Int.ofNat (nat_lit 337225)))) (cse_0 (cse_102 (Int.negSucc (nat_lit 112191)) (Int.ofNat (nat_lit 23700992))))))) (cse_1 (cse_1 (cse_0 (cse_102 (Int.negSucc (nat_lit 50175)) (Int.ofNat (nat_lit 278528))))
    (cse_0 (cse_102 (Int.ofNat (nat_lit 15104)) (Int.ofNat (nat_lit 8425472))))) (cse_1 (cse_0 (cse_102 (Int.ofNat (nat_lit 18368)) (Int.ofNat (nat_lit 7946752)))) (cse_1 (cse_0 (cse_77 (Int.negSucc (nat_lit 119823)) (Int.ofNat (nat_lit 25981120)))) (cse_0 (cse_77 (Int.negSucc (nat_lit 90783)) (Int.ofNat (nat_lit 13087360))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_77 (Int.negSucc (nat_lit 66143)) (Int.ofNat (nat_lit 3864960)))) (cse_0 (cse_77 (Int.negSucc (nat_lit 58335)) (Int.ofNat (nat_lit 1319552))))) (cse_1 (cse_0 (cse_77 (Int.negSucc (nat_lit 56703)) (Int.ofNat (nat_lit 817280)))) (cse_1 (cse_0 (cse_77 (Int.negSucc (nat_lit 55583)) (Int.ofNat (nat_lit 485760)))) (cse_0 (cse_77 (Int.negSucc (nat_lit 53603)) (Int.ofNat (nat_lit 223080))))))) (cse_1 (cse_1 (cse_0 (cse_77 (Int.negSucc (nat_lit 52479)) (Int.ofNat (nat_lit 507520)))) (cse_0 (cse_77 (Int.negSucc (nat_lit 47135)) (Int.ofNat (nat_lit 2014848))))) (cse_1 (cse_0 (cse_77 (Int.negSucc (nat_lit 1848)) (Int.ofNat (nat_lit 10211795)))) (cse_1 (cse_0 (cse_67 (Int.negSucc (nat_lit 96723)) (Int.ofNat (nat_lit 13807085)))) (cse_0 (cse_67 (Int.ofNat (nat_lit 9746)) (Int.ofNat (nat_lit 12529445)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_18 (Int.negSucc (nat_lit 148367)) (Int.ofNat (nat_lit 37567296)))) (cse_0 (cse_18 (Int.negSucc (nat_lit 63107)) (Int.ofNat (nat_lit 49416))))) (cse_1 (cse_0 (cse_18 (Int.ofNat (nat_lit 21311)) (Int.ofNat (nat_lit 13303199)))) (cse_1 (cse_0 (cse_18 (Int.ofNat (nat_lit 26352)) (Int.ofNat (nat_lit 12582336))))
    (cse_0 (cse_8 (Int.ofNat (nat_lit 77)) (Int.negSucc (nat_lit 65570)) (Int.ofNat (nat_lit 408210))))))) (cse_1 (cse_1 (cse_0 (cse_50 (Int.negSucc (nat_lit 77583)) (Int.ofNat (nat_lit 164800)))) (cse_0 (cse_50 (Int.negSucc (nat_lit 76863)) (Int.ofNat (nat_lit 432640))))) (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 89)) (Int.negSucc (nat_lit 78921)) (Int.ofNat (nat_lit 155363)))) (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 93)) (Int.negSucc (nat_lit 84018)) (Int.ofNat (nat_lit 264410)))) (cse_0 (cse_64 (Int.negSucc (nat_lit 91647)) (Int.ofNat (nat_lit 1212416)))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_64 (Int.negSucc (nat_lit 84543)) (Int.ofNat (nat_lit 1686016)))) (cse_0 (cse_8 (Int.ofNat (nat_lit 98)) (Int.negSucc (nat_lit 117648)) (Int.ofNat (nat_lit 11612615))))) (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 104)) (Int.negSucc (nat_lit 151160)) (Int.ofNat (nat_lit 25105587)))) (cse_0 (cse_8 (Int.ofNat (nat_lit 106)) (Int.negSucc (nat_lit 107328)) (Int.ofNat (nat_lit 2046239)))))) (cse_1 (cse_1 (cse_0 (cse_8 (Int.ofNat (nat_lit 108)) (Int.negSucc (nat_lit 126735)) (Int.ofNat (nat_lit 9856448)))) (cse_0 (cse_112 (Int.negSucc (nat_lit 139775)) (Int.ofNat (nat_lit 13762560))))) (cse_1 (cse_0 (cse_112 (Int.negSucc (nat_lit 119295)) (Int.ofNat (nat_lit 3604480)))) (cse_1 (cse_0 (cse_112 (Int.negSucc (nat_lit 105215)) (Int.ofNat (nat_lit 3379200)))) (cse_0 (cse_112 (Int.negSucc (nat_lit 87615)) (Int.ofNat (nat_lit 10841600)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_4 (Int.negSucc (nat_lit 123))
    (Int.negSucc (nat_lit 140263)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_4 (Int.negSucc (nat_lit 51)) (Int.negSucc (nat_lit 24563)) (Int.ofNat (nat_lit 3495664))))) (cse_1 (cse_0 (cse_4 (Int.negSucc (nat_lit 27)) (Int.negSucc (nat_lit 13811)) (Int.ofNat (nat_lit 3521584)))) (cse_1 (cse_0 (cse_103 (Int.negSucc (nat_lit 5195)) (Int.ofNat (nat_lit 1207360)))) (cse_0 (cse_103 (Int.negSucc (nat_lit 2995)) (Int.ofNat (nat_lit 0))))))) (cse_1 (cse_1 (cse_0 (cse_4 (Int.ofNat (nat_lit 16)) (Int.ofNat (nat_lit 2996)) (Int.ofNat (nat_lit 0)))) (cse_0 (cse_114 (Int.negSucc (nat_lit 79687)) (Int.ofNat (nat_lit 16189712))))) (cse_1 (cse_0 (cse_114 (Int.negSucc (nat_lit 22003)) (Int.ofNat (nat_lit 2576816)))) (cse_1 (cse_0 (cse_4 (Int.ofNat (nat_lit 40)) (Int.negSucc (nat_lit 113023)) (Int.ofNat (nat_lit 26402768)))) (cse_0 (cse_4 (Int.ofNat (nat_lit 80)) (Int.negSucc (nat_lit 87263)) (Int.ofNat (nat_lit 2698912))))))))) (cse_1 (cse_1 (cse_1 (cse_1 (cse_0 (cse_4 (Int.ofNat (nat_lit 84)) (Int.ofNat (nat_lit 57092)) (Int.ofNat (nat_lit 9943696)))) (cse_0 (cse_9 (Int.negSucc (nat_lit 70)) (Int.negSucc (nat_lit 81419)) (Int.ofNat (nat_lit 35568215))))) (cse_1 (cse_0 (cse_9 (Int.negSucc (nat_lit 62)) (Int.negSucc (nat_lit 75419)) (Int.ofNat (nat_lit 33497523)))) (cse_1 (cse_0 (cse_9 (Int.negSucc (nat_lit 43)) (Int.negSucc (nat_lit 54848)) (Int.ofNat (nat_lit 22727663)))) (cse_0 (cse_9 (Int.negSucc (nat_lit 18)) (Int.negSucc (nat_lit 4944)) (Int.ofNat (nat_lit 0))))))) (cse_1 (cse_1 (cse_0 (cse_9 (Int.ofNat
    (nat_lit 6)) (Int.negSucc (nat_lit 23328)) (Int.ofNat (nat_lit 5700617)))) (cse_0 (cse_9 (Int.ofNat (nat_lit 24)) (Int.ofNat (nat_lit 5039)) (Int.ofNat (nat_lit 2024569))))) (cse_1 (cse_0 (cse_27 (Int.negSucc (nat_lit 100940)) (Int.ofNat (nat_lit 24348128)))) (cse_1 (cse_0 (cse_27 (Int.negSucc (nat_lit 1127)) (Int.ofNat (nat_lit 4036109)))) (cse_0 (cse_9 (Int.ofNat (nat_lit 54)) (Int.ofNat (nat_lit 22599)) (Int.ofNat (nat_lit 6751269)))))))) (cse_1 (cse_1 (cse_1 (cse_0 (cse_9 (Int.ofNat (nat_lit 77)) (Int.negSucc (nat_lit 109936)) (Int.ofNat (nat_lit 6901688)))) (cse_0 (cse_104 (Int.negSucc (nat_lit 110888)) (Int.ofNat (nat_lit 8484102))))) (cse_1 (cse_0 (cse_104 (Int.negSucc (nat_lit 90395)) (Int.ofNat (nat_lit 14939397)))) (cse_1 (cse_0 (cse_104 (Int.ofNat (nat_lit 34632)) (Int.ofNat (nat_lit 26004375)))) (cse_0 (cse_104 (Int.ofNat (nat_lit 60507)) (Int.ofNat (nat_lit 0))))))) (cse_1 (cse_1 (cse_0 (cse_15 (Int.negSucc (nat_lit 104784)) (Int.ofNat (nat_lit 16573530)))) (cse_0 (cse_15 (Int.negSucc (nat_lit 40155)) (Int.ofNat (nat_lit 34703319))))) (cse_1 (cse_0 (cse_15 (Int.ofNat (nat_lit 55604)) (Int.ofNat (nat_lit 26571111)))) (cse_1 (cse_0 (cse_15 (Int.ofNat (nat_lit 73496)) (Int.ofNat (nat_lit 1432851)))) (cse_0 (cse_9 (Int.ofNat (nat_lit 108)) (Int.negSucc (nat_lit 41552)) (Int.ofNat (nat_lit 55368279))))))))))))))))

end

def SiftGoal : Prop :=
  ∀ a : InvData ℤ,
    a.q.natAbs ≤ 6 → a.h.natAbs ≤ 124 →
    -163840 ≤ a.t → a.t < 98304 → 0 ≤ a.j →
    a.j ^ 2 = InvData.rhs a.q a.h a.t →
    allowed a.q a.h a.t →
    a ∈ candidates ∨ a ∈ exceptions

end OAI.NumberTheory.Beal.Klein
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Certificate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certificates eliminating candidate invariant tuples

This file gives the checker only. For its mathematical justification see
`Conclude`, and for the data and actual checks see `Verify`.

We use `inline_nat` on a few hot functions for kernel efficiency, with associated
(definitional) equality proofs.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Elimination

/-- Small primes only; bound 400 since primes here are <160000. -/
def prime (p : ℕ) : Bool :=
  let k := min (p-1) 400
  decide (2 ≤ p ∧ p < (k+1)^2 ∧ p.Coprime k.factorial)

end OAI.NumberTheory.Beal.Klein.Elimination
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Linear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Elementary identities in 3-space

Part of the finite exclusion of (3,4,7).

Scalar and cross product identities are also in Mathlib, for its
own data types (see `Mathlib.LinearAlgebra.CrossProduct`).
We prove them directly for our raw formulas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
set_option autoImplicit false
open scoped Classical

variable {R S : Type}

namespace Vec

@[simp] lemma map_x (f : R → S) (v : Vec R) : (v.map f).x = f v.x := rfl
@[simp] lemma map_y (f : R → S) (v : Vec R) : (v.map f).y = f v.y := rfl
@[simp] lemma map_z (f : R → S) (v : Vec R) : (v.map f).z = f v.z := rfl

@[simp] lemma cast_x [IntCast R] (v : Vec ℤ) : (v.cast : Vec R).x = (v.x : R) := rfl
@[simp] lemma cast_y [IntCast R] (v : Vec ℤ) : (v.cast : Vec R).y = (v.y : R) := rfl
@[simp] lemma cast_z [IntCast R] (v : Vec ℤ) : (v.cast : Vec R).z = (v.z : R) := rfl

@[simp] lemma zero_x [Zero R] : (0 : Vec R).x = 0 := rfl
@[simp] lemma zero_y [Zero R] : (0 : Vec R).y = 0 := rfl
@[simp] lemma zero_z [Zero R] : (0 : Vec R).z = 0 := rfl

@[simp] lemma neg_x [Neg R] (v : Vec R) : (-v).x = -v.x := rfl
@[simp] lemma neg_y [Neg R] (v : Vec R) : (-v).y = -v.y := rfl
@[simp] lemma neg_z [Neg R] (v : Vec R) : (-v).z = -v.z := rfl

@[simp] lemma add_x [Add R] (u v : Vec R) : (u + v).x = u.x + v.x := rfl
@[simp] lemma add_y [Add R] (u v : Vec R) : (u + v).y = u.y + v.y := rfl
@[simp] lemma add_z [Add R] (u v : Vec R) : (u + v).z = u.z + v.z := rfl

@[simp] lemma sub_x [Sub R] (u v : Vec R) : (u - v).x = u.x - v.x := rfl
@[simp] lemma sub_y [Sub R] (u v : Vec R) : (u - v).y = u.y - v.y := rfl
@[simp] lemma sub_z [Sub R] (u v : Vec R) : (u - v).z = u.z - v.z := rfl

@[simp] lemma scale_x [Mul R] (r : R) (v : Vec R) : (v.scale r).x = r * v.x := rfl
@[simp] lemma scale_y [Mul R] (r : R) (v : Vec R) : (v.scale r).y = r * v.y := rfl
@[simp] lemma scale_z [Mul R] (r : R) (v : Vec R) : (v.scale r).z = r * v.z := rfl

@[simp] lemma e1_x [Zero R] [One R] : (e1 : Vec R).x = 1 := rfl
@[simp] lemma e1_y [Zero R] [One R] : (e1 : Vec R).y = 0 := rfl
@[simp] lemma e1_z [Zero R] [One R] : (e1 : Vec R).z = 0 := rfl

@[simp] lemma e2_x [Zero R] [One R] : (e2 : Vec R).x = 0 := rfl
@[simp] lemma e2_y [Zero R] [One R] : (e2 : Vec R).y = 1 := rfl
@[simp] lemma e2_z [Zero R] [One R] : (e2 : Vec R).z = 0 := rfl

@[simp] lemma e3_x [Zero R] [One R] : (e3 : Vec R).x = 0 := rfl
@[simp] lemma e3_y [Zero R] [One R] : (e3 : Vec R).y = 0 := rfl
@[simp] lemma e3_z [Zero R] [One R] : (e3 : Vec R).z = 1 := rfl

instance instAddCommGroup [AddCommGroup R] : AddCommGroup (Vec R) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

variable [CommRing R]

@[simp] lemma one_scale (v : Vec R) : v.scale 1 = v := by ext <;> simp
@[simp] lemma zero_scale (v : Vec R) : v.scale 0 = 0 := by ext <;> simp
@[simp] lemma scale_zero (r : R) : scale r 0 = 0 := by ext <;> simp

@[simp] lemma zero_dot (w : Vec R) : (0 : Vec R).dot w = 0 := by
  simp [dot]

@[simp] lemma dot_zero (w : Vec R) : w.dot 0 = 0 := by
  simp [dot]

@[simp] lemma zero_cross (w : Vec R) : (0 : Vec R).cross w = 0 := by
  ext <;> simp [cross]

@[simp] lemma cross_zero (w : Vec R) : w.cross 0 = 0 := by
  ext <;> simp [cross]

@[simp] lemma cross_self (v : Vec R) : v.cross v = 0 := by
  ext <;> simp [cross, mul_comm]

end Vec

namespace Mat

@[simp] lemma map_a (f : R → S) (A : Mat R) : (A.map f).a = A.a.map f := rfl
@[simp] lemma map_b (f : R → S) (A : Mat R) : (A.map f).b = A.b.map f := rfl
@[simp] lemma map_c (f : R → S) (A : Mat R) : (A.map f).c = A.c.map f := rfl

@[simp] lemma cast_a [IntCast R] (A : Mat ℤ) : (A.cast : Mat R).a = A.a.cast := rfl
@[simp] lemma cast_b [IntCast R] (A : Mat ℤ) : (A.cast : Mat R).b = A.b.cast := rfl
@[simp] lemma cast_c [IntCast R] (A : Mat ℤ) : (A.cast : Mat R).c = A.c.cast := rfl

@[simp] lemma one_a [Zero R] [One R] : (1 : Mat R).a = .e1 := rfl
@[simp] lemma one_b [Zero R] [One R] : (1 : Mat R).b = .e2 := rfl
@[simp] lemma one_c [Zero R] [One R] : (1 : Mat R).c = .e3 := rfl

@[simp] lemma add_a [Add R] (A B : Mat R) : (A + B).a = A.a + B.a := rfl
@[simp] lemma add_b [Add R] (A B : Mat R) : (A + B).b = A.b + B.b := rfl
@[simp] lemma add_c [Add R] (A B : Mat R) : (A + B).c = A.c + B.c := rfl

@[simp] lemma mul_a [Add R] [Mul R] (A B : Mat R) : (A * B).a = A.mulVec B.a := rfl
@[simp] lemma mul_b [Add R] [Mul R] (A B : Mat R) : (A * B).b = A.mulVec B.b := rfl
@[simp] lemma mul_c [Add R] [Mul R] (A B : Mat R) : (A * B).c = A.mulVec B.c := rfl

@[simp] lemma scale_a [Mul R] (r : R) (A : Mat R) : (A.scale r).a = A.a.scale r := rfl
@[simp] lemma scale_b [Mul R] (r : R) (A : Mat R) : (A.scale r).b = A.b.scale r := rfl
@[simp] lemma scale_c [Mul R] (r : R) (A : Mat R) : (A.scale r).c = A.c.scale r := rfl

@[simp] lemma transpose_transpose (A : Mat R) : A.transpose.transpose = A := rfl
@[simp] lemma transpose_one [Zero R] [One R] : (1 : Mat R).transpose = 1 := rfl

variable [CommRing R]

@[simp] lemma one_mulVec (v : Vec R) : (1 : Mat R).mulVec v = v := by
  ext <;> simp [mulVec]

@[simp] lemma mulVec_zero (A : Mat R) : A.mulVec 0 = 0 := by simp [mulVec]

@[simp] lemma mulVec_e1 (A : Mat R) : A.mulVec .e1 = A.a := by simp [mulVec]
@[simp] lemma mulVec_e2 (A : Mat R) : A.mulVec .e2 = A.b := by simp [mulVec]
@[simp] lemma mulVec_e3 (A : Mat R) : A.mulVec .e3 = A.c := by simp [mulVec]

lemma mulVec_add (A : Mat R) (u v : Vec R) : A.mulVec (u + v) = A.mulVec u + A.mulVec v := by
  ext <;> simp [mulVec] <;> ring

lemma mulVec_scale (A : Mat R) (r : R) (v : Vec R) :
    A.mulVec (v.scale r) = (A.mulVec v).scale r := by
  ext <;> simp [mulVec] <;> ring

lemma mulVec_mulVec (A B : Mat R) (v : Vec R) : A.mulVec (B.mulVec v) = (A * B).mulVec v := by
  conv => lhs; rhs; rw [mulVec]
  conv => rhs; rw [mulVec]
  simp only [mulVec_add, mulVec_scale, mul_a, mul_b, mul_c]

instance instMonoid : Monoid (Mat R) where
  one_mul _ := by ext1 <;> simp
  mul_one _ := by ext1 <;> simp
  mul_assoc _ _ _ := by ext1 <;> simp [mulVec_mulVec]

@[simp] lemma one_scale (A : Mat R) : A.scale 1 = A := by ext1 <;> simp

@[simp] lemma det_one : det (1 : Mat R) = 1 := by simp [det, Vec.dot, Vec.cross]

@[simp] lemma det_transpose (A : Mat R) : A.transpose.det = A.det := by
  simp only [transpose, det, Vec.dot, Vec.cross]
  ring

end Mat

end OAI.NumberTheory.Beal.Klein
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Theory
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Mat.instMonoid _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared interfaces of the Klein proof

-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein

def delta : ℝ := Real.sqrt 108

def Mat.vol (X : Mat ℝ) : ℝ := X.det / delta

namespace Phys

/-! Integer polynomials for physical model. -/

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def K (v : Vec R) :=
  v.x^3 * v.y + v.y^3 * v.z + v.z^3 * v.x

def h (v : Vec R) :=
  5*v.x^2*v.y^2*v.z^2 - (v.x^5*v.z + v.y^5*v.x + v.z^5*v.y)

/-- 6g = ∇h. -/
def G (v : Vec R) : Vec R :=
  let f := fun x y z => 10*x*y^2*z^2 - (5*x^4*z + y^5)
  ⟨f v.x v.y v.z, f v.y v.z v.x, f v.z v.x v.y⟩

/-- -6M. -/
def C (v : Vec R) : Mat R :=
  .ofSymm (2*v.x*v.y) (v.x^2) (v.z^2) (2*v.y*v.z) (v.y^2) (2*v.z*v.x)

def D (v : Vec R) := (C v).mulVec v

def T (v : Vec R) := (G v).dot ((C v).adj.mulVec (G v))

end

def q (v : Vec ℝ) := -(K v) / 3

def t (v : Vec ℝ) := T v / 12

def k (v : Vec ℝ) := ((C v).adj.mulVec (G v)).scale (1/2)

def w (v : Vec ℝ) := ((D v).cross (G v)).scale (-delta/36)

def l (v : Vec ℝ) := ((C (D v)).mulVec (G v)).scale (1/2)

def j (v : Vec ℝ) := Mat.vol ⟨v, k v, l v⟩

def invs (v : Vec ℝ) : InvData ℝ := ⟨q v, h v, t v, j v⟩

/-- Physical tensor A. -/
def tensor : Form ℝ :=
  ⟨0,-1/6,0,0,0,0,0,0,0,-1/6,0,-1/6,0,0,0⟩

def mainBasis (v : Vec ℝ) (r s : ℝ) : Mat ℝ :=
  ⟨v, k v, (w v).scale r + (l v).scale s⟩

def sideBasis (v : Vec ℝ) : Mat ℝ := ⟨v, w v, l v⟩

end Phys

open Phys

/-- A represents the physical tensor in columns of X, scaled by g. -/
def Model (X : Mat ℝ) (g : ℝ) (A : Form ℝ) : Prop :=
  (tensor.pull X).scale g = A

def IsZ (x : ℝ) : Prop := ∃ z : ℤ, x = z

/-- Lattice vector. -/
def InL (L : Mat ℝ) (v : Vec ℝ) : Prop :=
  ∃ u : Vec ℤ, L.mulVec u.cast = v

/-- In rational span. -/
def InQ (L : Mat ℝ) (v : Vec ℝ) : Prop :=
  ∃ n : ℤ, n ≠ 0 ∧ InL L (v.scale n)

def Mat.Cols (X : Mat ℝ) (p : Vec ℝ → Prop) : Prop :=
  p X.a ∧ p X.b ∧ p X.c

/-! Physical model theory. -/

class PhysicalTheory : Prop where
  syzygy (v : Vec ℝ) :
    (j v)^2 = InvData.rhs (q v) (h v) (t v)
  hom (s : ℝ) (v : Vec ℝ) :
    invs (v.scale s) = ⟨s^4 * q v, s^6 * h v, s^14 * t v, s^21 * j v⟩
  upper (v : Vec ℝ) :
    |q v| ≤ 0.114 * v.sq^2 ∧ |h v| ≤ 0.27 * v.sq^3 ∧
      -(0.10 * v.sq^7) ≤ t v ∧ t v ≤ 0.06 * v.sq^7
  lower (v : Vec ℝ) :
    v.sq^2 ≤ 18 * |q v| ∨ v.sq^3 ≤ 10 * |h v| ∨ v.sq^7 ≤ 100 * |t v|
  mainVol (v : Vec ℝ) (r s : ℝ) :
    (mainBasis v r s).vol = r * (invs v).m + s * j v
  sideVol (v : Vec ℝ) :
    (sideBasis v).vol = (invs v).n
  mainModel (v : Vec ℝ) (r s : ℝ) :
    Model (mainBasis v r s) 1 ((invs v).mainForm r s)
  sideModel (v : Vec ℝ) :
    Model (sideBasis v) 1 (invs v).sideForm

  eval {X : Mat ℝ} {g} {A} (vol : X.vol ≠ 0) (m : Model X g A) (u : Vec ℝ) :
    A.q u = g * q (X.mulVec u) ∧
    A.h u = g^3 * X.vol^2 * h (X.mulVec u) ∧
    A.t9 u = 9 * g^8 * X.vol^6 * t (X.mulVec u)
  changeModel {X Y P : Mat ℝ} {r g : ℝ} {A B}
      (nr : r ≠ 0) (rel : X * P = Y.scale r)
      (m : Model X 1 A) (coeffs : (A.pull P).scale g = B.scale (r^4)) :
    Model Y g B
  frameQ {L : Mat ℝ} {A : Form ℤ} {v}
      (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v) :
    InQ L (k v) ∧ InQ L (w v) ∧ InQ L (l v)
  integral_j {L : Mat ℝ} {A : Form ℤ} {v}
      (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v)
      (hq : IsZ (q v)) (hh : IsZ (h v)) (ht : IsZ (t v)) :
    IsZ (j v)

/-! Lattice and geometry theory. -/

def Lifted (s : Solution) (v : Vec ℝ) : Prop :=
  invs v = ⟨0, s.z, s.v, (s.u:ℝ)^2⟩ ∧ v.sq ≤ 78^2

/-- Canonical-lattice test. -/
def Test (v : Vec ℝ) : Prop := IsZ (K v) ∧ IsZ (h v) ∧ IsZ (T v)

structure Ready (L : Mat ℝ) : Prop where
  vol : L.vol = 1
  test : ∀ v, InL L v → Test v

def Gamma (L : Mat ℝ) (v : Vec ℝ) : Prop :=
  InQ L v ∧ Test v

/-- Failure of all nonzero mod-p combinations, divided by p, to pass the test. -/
def Blocked (X : Mat ℝ) (p : ℕ) : Prop :=
  ∀ a b c : ℕ, a < p → b < p → c < p →
    Test ((X.mulVec ⟨a, b, c⟩).scale (p:ℝ)⁻¹) →
    a = 0 ∧ b = 0 ∧ c = 0

class GeometryTheory : Prop where
  lift (s : Solution) : ∃ v, Lifted s v
  short (L : Mat ℝ) (vol : L.vol = 1) :
    ∃ U : Mat ℤ, U.det = 1 ∧
      (L.mulVec U.a.cast).sq ≤ 7.72 ∧
      (1 ≤ |q (L.mulVec U.a.cast)| → (L.mulVec U.b.cast).sq ≤ 7.72)
  good {L : Mat ℝ} {v} {p : ℕ}
      (pp : p.Prime) (p5 : 5 ≤ p) (p7 : p ≠ 7)
      (ready : Ready L) (rat : InQ L v)
      (test : IsZ (K v / p) ∧ IsZ (h v / p) ∧ IsZ (T v / p)) :
    Test (v.scale (p:ℝ)⁻¹)

  obstruction {L X : Mat ℝ} {p : ℕ} {n d : ℤ}
      (ready : Ready L) (basis : X.Cols (Gamma L))
      (pp : p.Prime) (block : Blocked X p)
      (vol : X.vol * d = n) (n0 : n ≠ 0) (pn : (p:ℤ) ∣ n) (pd : ¬(p:ℤ) ∣ d) :
    False
  coords {L X : Mat ℝ} {d : ℤ}
      (ready : Ready L) (basis : X.Cols (Gamma L))
      (vol : X.vol * d = 1) (b2 : Blocked X 2) (b3 : Blocked X 3) :
    ∃ u : Vec ℤ, X.mulVec u.cast = L.a ∧ (u.content : ℤ) ∣ d

/-- Output of modular filtering phase: a solution would realize some candidate. -/
def CandidateGoal : Prop :=
  ∀ s : Solution,
  ∃ (L : Mat ℝ) (A : Form ℤ) (v : Vec ℝ) (a : InvData ℤ),
    Ready L ∧ Lifted s L.a ∧ Model L 1 A.cast ∧
    InL L v ∧ a ∈ candidates ∧ invs v = a.cast

end OAI.NumberTheory.Beal.Klein
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometryChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Chart expansions

Part of the finite exclusion of (3,4,7).

The vector `(1,bz³,z)` and `e = 1+b+b³z⁷` work both in lifting the
putative solution to physical space and in the local arguments for
the canonical lattice `Gamma`.

Our treatment at 7 is uniform with the other primes: rescale here,
over any ring with a cube root P of 7. The rescaled polynomials have
a unit Bézout identity along E = 0.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys
variable {R : Type} [CommRing R]

section

def H (b e : R) :=
  b^3 + 8*b^2 + 5*b - 1 + e * (-2*b^2 - 7*b + 1) + b*e^2

def S (b e : R) :=
  -b^8 + 228*b^7 - 42*b^6 - 1736*b^5 - 3395*b^4 - 3360*b^3 - 1666*b^2 - 236*b - 1
  + e * (6*b^7 - 854*b^6 + 294*b^5 + 4480*b^4 + 6790*b^3 + 4452*b^2 + 756*b + 2)
  + e^2 * (-15*b^6 + 1154*b^5 - 1059*b^4 - 4818*b^3 - 4324*b^2 - 824*b - 1)
  + e^3 * (20*b^5 - 618*b^4 + 1366*b^3 + 2058*b^2 + 322*b)
  + e^4 * (-15*b^4 + 50*b^3 - 560*b^2 - 18*b)
  + e^5 * (6*b^3 + 40*b^2)
  + e^6 * (-b^2)

def J (b : R) :=
  b^12 + 522*b^11 - 8955*b^10 - 37950*b^9 - 70998*b^8 - 131562*b^7
  - 253239*b^6 - 316290*b^5 - 218058*b^4 - 80090*b^3 - 14631*b^2 - 510*b + 1

def cubic (a b c r : R) := r^3 + a*r^2 + b*r + c

/-- Rescaled H under `b = 2 + P²r`, `e = P⁴E`: monic cubic in r. -/
def Hbar (P r E : R) := cubic
  (2*P - 2*E*P^2)
  (P^2 - 15*E + 7*E^2*P)
  (1 - 3*E*P + 2*E^2*P^2) r

def Sbar (P r E : R) :=
  -P^2*r^8 + 336*P^2*r^5 - 42*P^2*r^2 + 434*P*r^6 + 56*P*r^3 - 7*P + 212*r^7 + 805*r^4 - 84*r
  + E * (-770*P^2*r^6 - 1610*P^2*r^3 + 42*P^2 + 42*P*r^7 - 6020*P*r^4 + 308*P*r - 9450*r^5 - 504*r^2)
  + E^2 * (9581*P^2*r^4 - 416*P^2*r + 6818*P*r^5 + 4296*P*r^2 - 735*r^6 + 30470*r^3 - 785)
  + E^3 * (980*P^2*r^5 - 2978*P^2*r^2 - 19446*P*r^3 + 1508*P - 20482*r^4 + 6770*r)
  + E^4 * (-3430*P^2*r^3 - 2116*P^2 - 5145*P*r^4 - 14966*P*r - 30380*r^2)
  + E^5 * (11368*P^2*r + 26068*P*r^2 + 14406*r^3 + 10192)
  + E^6 * (-2401*P^2*r^2 - 1372*P - 9604*r)

end

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometryFibre
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Reduction identities

Part of the finite exclusion of (3,4,7).
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys Vec Mat

/-- Physical invariants as a polynomial map. -/
@[expose] def data {R : Type} [CommRing R] (v : Vec R) : Vec R := ⟨K v, h v, T v⟩

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometryVal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Reduction at a valuation

Part of the finite exclusion of (3,4,7).
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open IsLocalRing

variable (V : ValuationSubring ℝ)
local notation "ν" => V.valuation

@[expose] def size (x : Vec ℝ) := max (ν x.x) (max (ν x.y) (ν x.z))

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_HeightExclusion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Klein

/-- Exclusion of primitive signed solutions of signature (3, 4, 7) below the height bound. -/
def HeightExclusion : Prop :=
  ∀ u v z : ℤ, u ^ 4 + v ^ 3 = z ^ 7 → u ≠ 0 → v ≠ 0 → z ≠ 0 →
  Int.gcd u v = 1 → (u ^ 4).natAbs ≤ 2 ^ 240 →
  (v ^ 3).natAbs ≤ 2 ^ 240 → (z ^ 7).natAbs ≤ 2 ^ 240 → False

end OAI.NumberTheory.Beal.Klein
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_LatticeConditions
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# (3,4,7), initial lattice: local goal

 From an integer solution we get
the tensor in a frame. Locally testing that lattice (at 2, 3 and 5) gives

* complete integrality of the formulas for q, h, t in lattice coordinates;
* the mask restrictions for short-vector screening, at all primitive vectors;
* an obstruction to simultaneous realization of sift exceptions by the first
  two vectors of a basis.

The Bezout relation giving volume 1 to this frame and the above local results
are packaged in `LocalGoal`. The global argument uses this and the theory and
sift results of the Klein proof, to find a valuable short vector realizing one
of the candidates.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial

def g (A : Form ℤ) (v : Vec ℤ) : Vec ℤ :=
  (A.g3 v).map (· / 3)

def t (A : Form ℤ) (v : Vec ℤ) : ℤ :=
  (g A v).dot ((A.M v).adj.mulVec (g A v))

def Integral (A : Form ℤ) : Prop :=
  ∀ v, A.g3 v = (g A v).scale 3

def row (A : Form ℤ) (v : Vec ℤ) (j : ℤ) : InvData ℤ :=
  ⟨A.q v, A.h v, t A v, j⟩

def Primitive (v : Vec ℤ) : Prop :=
  ∃ w, v.dot w = 1

structure Legal (A : Form ℤ) : Prop where
  integral : Integral A
  ok (v : Vec ℤ) (hv : Primitive v) : allowed (A.q v) (A.h v) (t A v)
  incompatible {v w : Vec ℤ} {i j : ℤ}
      (indep : Primitive (v.cross w))
      (hv : row A v i ∈ exceptions)
      (hw : row A w j ∈ exceptions) :
    False

def initial (s : Solution) : InvData ℤ :=
  ⟨0, s.z, s.v, s.u^2⟩

def LocalGoal : Prop :=
  ∀ s : Solution, ∃ a b : ℤ, a * s.z^3 + b * s.u^2 = 1 ∧
    Legal ((initial s).mainForm a b)

end OAI.NumberTheory.Beal.Klein.Initial
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ring operation preservation for shared Klein formulas

Since formulas work at the raw operation level, we can use these results also with
representations (not quotiented), for efficiency in checkers.
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein

variable {R S : Type}

variable [Zero R] [One R] [Add R] [Neg R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
variable [Zero S] [One S] [Add S] [Neg S] [Sub S] [Mul S] [Pow S ℕ] [NatCast S]

structure IsMap (f : R → S) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  add (x y : R) : f (x+y) = f x + f y
  mul (x y : R) : f (x*y) = f x * f y
  neg (x : R) : f (-x) = -f x
  sub (x y : R) : f (x-y) = f x - f y
  pow (x : R) (k : ℕ) : f (x^k) = f x ^ k
  natCast (k : ℕ) : f k = k

namespace IsMap

lemma intCast (A : Type) [CommRing A] : IsMap (Int.cast : ℤ → A) := by
  constructor <;> simp

variable {f : R → S} (H : IsMap f)
include H

lemma ofNat (n : ℕ) [n.AtLeastTwo] : f ofNat(n) = ofNat(n) := H.natCast n

open InvData

lemma mainForm (d : InvData R) (r s : R) :
    (d.mainForm r s).map f = (d.map f).mainForm (f r) (f s) := by
  simp only [InvData.mainForm, Form.map, InvData.map,
    f0000, f0001, f0003, f0011, f0013, f0022, f0023, f0033, f0111, f0112, f0113,
    f0122, f0123, f0133, f0222, f0223, f0233, f0333, f1111, f1112, f1113, f1122,
    f1123, f1133, f1222, f1223, f1233, f1333, f2222, f2223, f2233, f2333, f3333,
    H.add, H.mul, H.neg, H.sub, H.pow, H.ofNat]

end IsMap

end OAI.NumberTheory.Beal.Klein
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_InitialGlobal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finding a candidate in the initial (3,4,7) lattice

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial
open Phys

structure Setup (L : Mat ℝ) (A : Form ℤ) : Prop where
  vol : L.vol = 1
  model : Model L 1 A.cast
  legal : Legal A

end OAI.NumberTheory.Beal.Klein.Initial
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_InitialScan
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Checker for the local goal, (3,4,7) lattice

We use configurations at n = 4,5,9. For each possible initial label
mod n, compute the initial model mod n (using a particular Bezout
choice). Then verify local constraints on evaluations and pairs
of evaluations at vectors in 3-space mod n.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial

def index (n k : ℕ) (q h t : ℤ) : ℕ :=
  (residue n q * n + residue n h) * k + residue k t

def bits (n k : ℕ) (xs : List (InvData ℤ)) : ℕ :=
  xs.foldr (fun d rest => (1 <<< index n k d.q d.h d.t) ||| rest) 0

structure Config where
  n : ℕ
  p : ℕ
  k : ℕ
  mask : ℕ
  left : ℕ
  right : ℕ

/-
  k is the modulus for t values, allowing for a division by 3.
  'left', 'right' are masks for exception data to be shown incompatible
  (for a pair independent mod p). At 5 we rule out q = 3 given another
  exception; at 9, a pair both with q ≠ 3. At 4 we skip this test (by
  using empty masks).
-/

def c4 : Config := ⟨4, 2, 4, mask4, 0, 0⟩
def c5 : Config :=
  ⟨5, 5, 5, mask5,
   bits 5 5 (exceptions.filter (·.q == 3)),
   bits 5 5 exceptions⟩
def c9 : Config :=
  let mask := bits 9 3 (exceptions.filter (·.q != 3))
  ⟨9, 3, 3, mask9, mask, mask⟩

/- Raw arithmetic mod n. -/
structure R (n : ℕ) where
  val : ℕ

variable {n : ℕ}

instance instZeroR : Zero (R n) := ⟨⟨0⟩⟩
instance instOneR : One (R n) := ⟨⟨1⟩⟩
instance instNatCastR : NatCast (R n) := ⟨R.mk⟩
instance instAddR : Add (R n) := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance instNegR : Neg (R n) := ⟨fun a => ⟨(n-1) * a.val⟩⟩
instance instSubR : Sub (R n) := ⟨fun a b => a + -b⟩
instance instMulR : Mul (R n) := ⟨fun a b => ⟨a.val * b.val⟩⟩
instance instPowRNat : Pow (R n) ℕ := ⟨fun a e => ⟨a.val ^ e⟩⟩

def R.res (m : ℕ) (a : R n) := a.val % m

def R.norm (a : R n) : R n := ⟨a.res n⟩

def R.zeroMod (m : ℕ) (a : R n) : Bool := a.res m == 0

def zeroVec (m : ℕ) (v : Vec (R n)) : Bool :=
  v.x.zeroMod m && v.y.zeroMod m && v.z.zeroMod m

def vectors (m : ℕ) : List (Vec (R m)) :=
  let l := List.range m
  l.flatMap fun x => l.flatMap fun y => l.map fun z => ⟨⟨x⟩, ⟨y⟩, ⟨z⟩⟩

def every {α : Type} (xs : List α) (f : α → Bool) : Bool :=
  List.rec true (fun x _ rec => f x && rec) xs

def keep {α : Type} (xs : List α) (f : α → Bool) : List α :=
  List.rec [] (fun x _ rec => bif f x then x :: rec else rec) xs

section
variable {A : Type}

/-- A label has three fields h,t,j. -/
def start [Zero A] (d : Vec A) : InvData A :=
  ⟨0, d.x, d.y, d.z⟩

variable [One A] [Add A] [Sub A] [Mul A] [Pow A ℕ]

/-- First local Bezout coefficient (for h³). -/
def a0 (d : Vec A) := (d.x^3)^11

/-- Second local Bezout coefficient (for j). -/
def b0 (d : Vec A) := (1 - a0 d * d.x^3) * d.z^11

def error (d : Vec A) := 1 - (a0 d * d.x^3 + b0 d * d.z)

end

def tensor (d : Vec (R n)) : Form (R n) :=
  (start d).mainForm (a0 d).norm (b0 d).norm

/-- Try to divide by 3 (note 3 * 7 = 1 mod 4 or 5). -/
def R.third (a : R n) : R n :=
  ⟨a.val / 3 + (a.val % 3) * 7⟩

def ghat (B : Form (R n)) (v : Vec (R n)) : Vec (R n) :=
  (B.g3 v).map R.third

def that (B : Form (R n)) (v : Vec (R n)) : R n :=
  (ghat B v).dot ((B.M v).adj.mulVec (ghat B v))

namespace Config
variable (C : Config)

/-- Modular solution conditions. -/
def relevant (d : Vec (R C.n)) : Bool :=
  (d.z^2 + d.y^3 - d.x^7).zeroMod C.n &&
  !(d.z.zeroMod C.p && d.y.zeroMod C.p) &&
  (List.range C.n).any (fun u => (d.z - (R.mk u)^2).zeroMod C.n)

/-- Index into the masks. -/
def idx (B : Form (R C.n)) (v : Vec (R C.n)) : ℕ :=
  ((B.q v).res C.n * C.n + (B.h v).res C.n) * C.k + (that B v).res C.k

/-- Check that all inputs are ok and all left-right pairs satisfy a test.
This organization lets us cache the expensive flags function across passes. -/
def survey {α : Type} (xs : List α)
    (flags : α → Bool × Bool × Bool) (test : α → α → Bool) : Bool :=
  let ls := keep xs fun x => (flags x).2.1
  let rs := keep xs fun x => (flags x).2.2
  (every xs fun x => (flags x).1) && every ls fun x => every rs (test x)

def flags (B : Form (R C.n)) (v : Vec (R C.n)) : Bool × Bool × Bool :=
  let i := C.idx B v
  let ok :=
    -- integrality division check
    zeroVec C.n (B.g3 v - (ghat B v).scale 3) &&
    -- mask constraint on primitive vectors
    (zeroVec C.p v || C.mask.testBit i)
  (ok, C.left.testBit i, C.right.testBit i)

def scan (B : Form (R C.n)) : Bool :=
  survey (vectors C.n) (C.flags B) (fun v w => zeroVec C.p (v.cross w))

def check : Bool :=
  every (vectors C.n) fun d =>
    !C.relevant d || ((error d).zeroMod C.n && C.scan (tensor d))

end Config

def Checked : Prop := c4.check = true ∧ c5.check = true ∧ c9.check = true

end OAI.NumberTheory.Beal.Klein.Initial
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_InitialLocal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From local checker to local goal

-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial

section Loops
variable {α : Type}

lemma every_spec (xs : List α) (f : α → Bool) :
    every xs f = true ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => simp [every]
  | cons x xs ih => change (f x && every xs f) = _ ↔ _; simp [ih]

end Loops

/-! ## Raw arithmetic -/

section
variable {n m : ℕ}

def ρ (a : R n) : ZMod n := a.val

lemma map_raw (hn : 0 < n) : IsMap (@ρ n) := by
  have add (a b : R n) : ρ (a + b) = ρ a + ρ b := Nat.cast_add a.val b.val
  have neg (a : R n) : ρ (-a) = -ρ a := by
    change (↑((n - 1) * a.val) : ZMod n) = -↑a.val
    rw [Nat.cast_mul, Nat.cast_sub hn, ZMod.natCast_self]
    simp
  refine ⟨Nat.cast_zero, Nat.cast_one, add, fun a b => Nat.cast_mul _ _, neg,
    ?_, fun a e => Nat.cast_pow _ _, fun _ => rfl⟩
  intro a b
  change ρ (a + -b) = _
  rw [add, neg, sub_eq_add_neg]

lemma ρ_norm (a : R n) : ρ a.norm = ρ a := ZMod.natCast_mod a.val _

lemma zero_iff (a : R n) : a.zeroMod m = true ↔ (a.val : ZMod m) = 0 := by
  rw [R.zeroMod, R.res, beq_iff_eq, ← ZMod.val_natCast, ZMod.val_eq_zero]

lemma zero_iff_ρ (a : R n) : a.zeroMod n = true ↔ ρ a = 0 := zero_iff a

lemma zero_imp (dm : m ∣ n) {a : R n} {x : ℤ} (h : ρ a = x) (hz : a.zeroMod m = true) :
    (x : ZMod m) = 0 := by
  rw [← ZMod.cast_intCast dm, ← h, ρ, ZMod.cast_natCast dm]
  exact (zero_iff a).mp hz

def rep (k : ℕ) (x : ℤ) : R k := ⟨(x : ZMod k).val⟩

def reps (k : ℕ) (v : Vec ℤ) : Vec (R k) := v.map (rep k)

lemma rep_lt (hn : 0 < n) (x : ℤ) : (rep n x).val < n := by
  have : NeZero n := ⟨hn.ne'⟩
  exact ZMod.val_lt (x : ZMod n)

lemma ρ_rep (hn : 0 < n) (x : ℤ) : ρ (rep n x) = x := by
  have : NeZero n := ⟨hn.ne'⟩
  exact ZMod.natCast_zmod_val (x : ZMod n)

lemma reps_mem (hn : 0 < n) (v : Vec ℤ) : reps n v ∈ vectors n := by
  simp only [vectors, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨_, rep_lt hn v.x, _, rep_lt hn v.y, _, rep_lt hn v.z, rfl⟩

end

/-! ## Configuration and consequences for the scanned model -/

variable {C : Config} {A : Form ℤ}

structure Valid (C : Config) : Prop where
  hn : 0 < C.n
  hp : 1 < C.p
  dp : C.p ∣ C.n
  hk : 0 < C.k
  cancel (x : ℤ) : (C.n:ℤ) ∣ 3*x → (C.k:ℤ) ∣ x

structure Scanned (C : Config) (A : Form ℤ) extends Valid C where
  B : Form (R C.n)
  reduction : B.map ρ = A.map (↑)
  scan : C.scan B = true

/-! ## Initial label, and Bezout correction -/

def label (s : Solution) : Vec ℤ := ⟨s.z, s.v, s.u^2⟩

lemma cop (s : Solution) : IsCoprime (s.u^2) s.v :=
  (Int.isCoprime_iff_gcd_eq_one.mpr s.gcd).pow_left

lemma relevant (h : Valid C) (s : Solution) :
    C.relevant (reps C.n (label s)) = true := by
  have m := map_raw h.hn
  simp only [Config.relevant, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    reps, label, Vec.map]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [zero_iff_ρ, m.sub, m.add, m.pow, m.pow, m.pow, ρ_rep h.hn, ρ_rep h.hn, ρ_rep h.hn,
      sub_eq_zero, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add, ← Int.cast_pow,
      ← pow_mul, s.eqn]
  · rw [← Bool.not_eq_true]
    intro hz
    obtain ⟨hu, hv⟩ := Bool.and_eq_true _ _ |>.mp hz
    have cp : IsCoprime (↑(s.u^2):ZMod C.p) (↑s.v) :=
      (cop s).map (Int.castRingHom (ZMod C.p))
    rw [zero_imp h.dp (ρ_rep h.hn _) hu, zero_imp h.dp (ρ_rep h.hn _) hv] at cp
    have : Fact (1 < C.p) := ⟨h.hp⟩
    exact not_isCoprime_zero_zero cp
  · refine ⟨_, List.mem_range.mpr (rep_lt h.hn s.u), ?_⟩
    change (_ - (rep _ s.u)^2).zeroMod _ = _
    rw [zero_iff_ρ, m.sub, m.pow, ρ_rep h.hn, ρ_rep h.hn, Int.cast_pow, sub_self]

/-
Correct a0 and b0 to exact Bezout coefficients, adding multiples of the
error. The checker verifies error = 0 mod n, so the correction preserves
coefficients mod n.
-/

def a1 (d : Vec ℤ) (r : ℤ) := a0 d + error d * r
def b1 (d : Vec ℤ) (s : ℤ) := b0 d + error d * s

lemma tensor_map {n : ℕ} (hn : 0 < n) (d : Vec ℤ) (r s : ℤ)
    (hz : (error (reps n d)).zeroMod n = true) :
    (tensor (reps n d)).map ρ =
      ((start d).mainForm (a1 d r) (b1 d s)).map (↑) := by
  have m := map_raw hn
  have init : (start (reps n d)).map ρ = (start d).map (↑) := by
    simp [start, InvData.map, reps, m.zero, ρ_rep hn]
  have ha : ρ (a0 (reps n d)) = a0 d := by simp [a0, m.pow, reps, ρ_rep hn]
  have hb : ρ (b0 (reps n d)) = b0 d := by
    simp [b0, a0, m.mul, m.sub, m.one, m.pow, reps, ρ_rep hn]
  have he : ρ (error (reps n d)) = error d := by
    rw [error, m.sub, m.one, m.add, m.mul, m.mul, ha, hb, m.pow]
    simp [error, reps, ρ_rep hn]
  rw [zero_iff_ρ, he] at hz
  rw [tensor, m.mainForm, init, ρ_norm, ρ_norm, ha, hb, (IsMap.intCast _).mainForm]
  simp [a1, b1, hz]

def scanned (s : Solution) (a b : ℤ) (chk : C.check = true) (h : Valid C) :
    Scanned C ((initial s).mainForm (a1 (label s) a) (b1 (label s) b)) := by
  rw [Config.check, every_spec] at chk
  have good := chk _ (reps_mem h.hn (label s))
  rw [relevant h s, Bool.not_true, Bool.false_or, Bool.and_eq_true] at good
  exact ⟨h, _, tensor_map h.hn (label s) a b good.1, good.2⟩

end OAI.NumberTheory.Beal.Klein.Initial
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_InitialRun
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Kernel evaluation of the local checker in `Klein/InitialScan.lean`. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
noncomputable def fast : Config → Bool :=
  (fun (C : OAI.NumberTheory.Beal.Klein.Initial.Config) ↦
  let cse_0 := Nat.mul (Nat.sub C.1 (nat_lit 1));
  @List.rec (OAI.NumberTheory.Beal.Klein.Vec (OAI.NumberTheory.Beal.Klein.Initial.R C.1)) (fun (x : List (OAI.NumberTheory.Beal.Klein.Vec (OAI.NumberTheory.Beal.Klein.Initial.R C.1))) ↦ Bool) Bool.true
    (fun (x : OAI.NumberTheory.Beal.Klein.Vec (OAI.NumberTheory.Beal.Klein.Initial.R C.1)) (x_1 : List (OAI.NumberTheory.Beal.Klein.Vec (OAI.NumberTheory.Beal.Klein.Initial.R C.1))) (rec : Bool) ↦
      let cse_0_1 := @OAI.NumberTheory.Beal.Klein.Initial.tensor C.1 x;
      let cse_1 := Nat.pow x.1.1 (nat_lit 3);
      let cse_2 := cse_0_1.2.1;
      let cse_3 := cse_0_1.8.1;
      let cse_4 := cse_0_1.13.1;
      let cse_5 := cse_0_1.4.1;
      let cse_6 := cse_0_1.15.1;
      let cse_7 := cse_0_1.12.1;
      let cse_8 := cse_0_1.1.1;
      let cse_9 := cse_0_1.5.1;
      let cse_10 := cse_0_1.7.1;
      let cse_11 := cse_0_1.10.1;
      let cse_12 := cse_0_1.6.1;
      let cse_13 := cse_0_1.11.1;
      let cse_14 := cse_0_1.9.1;
      let cse_15 := cse_0_1.3.1;
      let cse_16 := cse_0_1.14.1;
      let cse_17 := Nat.mul cse_6;
      let cse_18 := Nat.mul cse_10;
      let cse_19 := Nat.mul cse_15;
      let cse_20 := Nat.mul cse_11;
      let cse_21 := Nat.mul cse_2;
      let cse_22 := Nat.mul cse_5;
      let cse_23 := Nat.mul cse_13;
      let cse_24 := Nat.mul cse_12;
      let cse_25 := Nat.mul cse_8;
      let cse_26 := Nat.mul (nat_lit 2) cse_13;
      let cse_27 := Nat.mul (nat_lit 2) cse_6;
      let cse_28 := Nat.mul (nat_lit 2) cse_8;
      let cse_29 := Nat.mul (Nat.mul (nat_lit 2) cse_9);
      let cse_30 := Nat.mul (Nat.mul (nat_lit 2) cse_16);
      let cse_31 := Nat.mul (Nat.mul (nat_lit 3) cse_3);
      let cse_32 := Nat.mul (Nat.mul (nat_lit 3) cse_14);
      let cse_33 := Nat.mul (Nat.mul (nat_lit 2) cse_7);
      let cse_34 := Nat.mul (Nat.mul (nat_lit 3) cse_4);
      let cse_35 := Nat.mul (Nat.pow cse_1 (nat_lit 11)) cse_1;
      let cse_36 := Nat.mod (Nat.add (nat_lit 1) (cse_0 (Nat.add cse_35 (Nat.mul (Nat.mul (Nat.add (nat_lit 1) (cse_0 cse_35)) (Nat.pow x.3.1 (nat_lit 11))) x.3.1)))) C.1;
      let cse_37 := Nat.beq cse_36 (nat_lit 0);
      let cse_38 := @Eq Bool cse_37;
      Bool.and
        (Bool.or (Bool.not (OAI.NumberTheory.Beal.Klein.Initial.Config.relevant C x))
          (Bool.and (@Decidable.rec (@Eq Nat cse_36 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_36 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_36 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_36 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_38 x → Decidable (@Eq Nat cse_36 (nat_lit 0))) (fun (h : cse_38 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_36 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_36 (nat_lit 0) h)) (fun (h : cse_38 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_36 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_36 (nat_lit 0) h)) cse_37 (@Eq.refl Bool cse_37)))
            (@OAI.NumberTheory.Beal.Klein.Initial.Config.survey (OAI.NumberTheory.Beal.Klein.Vec (OAI.NumberTheory.Beal.Klein.Initial.R C.1)) (OAI.NumberTheory.Beal.Klein.Initial.vectors C.1)
              (fun (v : OAI.NumberTheory.Beal.Klein.Vec (OAI.NumberTheory.Beal.Klein.Initial.R C.1)) ↦
                let cse_0_2 := Nat.mul v.1.1;
                let cse_1 := Nat.mul v.3.1;
                let cse_2_1 := Nat.mul v.2.1;
                let cse_3_1 := Nat.mod v.3.1 C.2;
                let cse_4_1 := Nat.mod v.2.1 C.2;
                let cse_5_1 := Nat.mod v.1.1 C.2;
                let cse_6 := Nat.beq cse_4_1 (nat_lit 0);
                let cse_7_1 := Nat.beq cse_3_1 (nat_lit 0);
                let cse_8 := Nat.beq cse_5_1 (nat_lit 0);
                let cse_9_1 := @Eq Bool cse_6;
                let cse_10_1 := @Eq Bool cse_7_1;
                let cse_11_1 := @Eq Bool cse_8;
                let cse_12_1 := Nat.add (Nat.add (cse_0_2 cse_14) (cse_2_1 cse_4)) (cse_1 cse_16);
                let cse_13 := Nat.add (Nat.add (cse_0_2 cse_3) (cse_2_1 cse_7)) (cse_1 cse_4);
                let cse_14_1 := Nat.add (Nat.add (cse_0_2 cse_10) (cse_2_1 cse_26)) (cse_1 cse_7);
                let cse_15_1 := Nat.add (Nat.add (cse_0_2 cse_9) (cse_2_1 cse_3)) (cse_1 cse_14);
                let cse_16_1 := Nat.add (Nat.add (cse_0_2 cse_2) (cse_2_1 cse_5)) (cse_1 cse_9);
                let cse_17_1 := Nat.add (Nat.add (cse_0_2 cse_15) (cse_2_1 cse_9)) (cse_1 cse_12);
                let cse_18_1 := Nat.add (Nat.add (cse_0_2 cse_12) (cse_2_1 cse_14)) (cse_1 cse_11);
                let cse_19_1 := Nat.add (Nat.add (cse_0_2 cse_28) (cse_2_1 cse_2)) (cse_1 cse_15);
                let cse_20_1 := Nat.add (Nat.add (cse_0_2 cse_11) (cse_2_1 cse_16)) (cse_1 cse_27);
                let cse_21_1 := Nat.add (Nat.add (cse_0_2 cse_5) (cse_2_1 cse_10)) (cse_1 cse_3);
                let cse_22_1 := Nat.add (Nat.add (cse_0_2 cse_21_1) (cse_2_1 cse_14_1)) (cse_1 cse_13);
                let cse_23_1 := Nat.add (Nat.add (cse_0_2 cse_17_1) (cse_2_1 cse_15_1)) (cse_1 cse_18_1);
                let cse_24_1 := Nat.add (Nat.add (cse_0_2 cse_15_1) (cse_2_1 cse_13)) (cse_1 cse_12_1);
                let cse_25_1 := Nat.add (Nat.add (cse_0_2 cse_18_1) (cse_2_1 cse_12_1)) (cse_1 cse_20_1);
                let cse_26 := Nat.add (Nat.add (cse_0_2 cse_19_1) (cse_2_1 cse_16_1)) (cse_1 cse_17_1);
                let cse_27 := Nat.add (Nat.add (cse_0_2 cse_16_1) (cse_2_1 cse_21_1)) (cse_1 cse_15_1);
                let cse_28 := Nat.mul cse_26;
                let cse_29_1 := Nat.mul cse_25_1;
                let cse_30_1 := Nat.mul cse_22_1;
                let cse_31_1 := Nat.mul cse_23_1;
                let cse_32_1 := Nat.mul cse_24_1;
                let cse_33_1 := Nat.mul cse_27;
                let cse_34_1 := Nat.add (cse_32_1 cse_23_1);
                let cse_35 := Nat.add (cse_31_1 cse_27);
                let cse_36 := Nat.add (cse_33_1 cse_24_1);
                let cse_37 := cse_34_1 (cse_0 (cse_33_1 cse_25_1));
                let cse_38 := cse_36 (cse_0 (cse_30_1 cse_23_1));
                let cse_39 := cse_34_1 (cse_0 (cse_29_1 cse_27));
                let cse_40 := Nat.add (cse_28 cse_22_1) (cse_0 (cse_33_1 cse_27));
                let cse_41 := Nat.add (cse_30_1 cse_25_1) (cse_0 (cse_32_1 cse_24_1));
                let cse_42 := Nat.add (cse_29_1 cse_26) (cse_0 (cse_31_1 cse_23_1));
                let cse_43 := cse_35 (cse_0 (cse_28 cse_24_1));
                let cse_44 := cse_35 (cse_0 (cse_32_1 cse_26));
                let cse_45 := cse_36 (cse_0 (cse_31_1 cse_22_1));
                let cse_46 := Nat.mul cse_37;
                let cse_47 := Nat.mul cse_38;
                let cse_48 := Nat.mul cse_40;
                let cse_49 := Nat.mul cse_45;
                let cse_50 := Nat.mul cse_41;
                let cse_51 := Nat.mul cse_44;
                let cse_52 := Nat.mul cse_42;
                let cse_53 := Nat.mul cse_39;
                let cse_54 := Nat.mul cse_43;
                let cse_55 := cse_0 (Nat.add (Nat.add (Nat.add (Nat.add (cse_50 cse_16_1) (cse_46 cse_21_1)) (cse_47 cse_15_1)) (Nat.add (Nat.add (cse_53 cse_21_1) (cse_52 cse_14_1)) (cse_51 cse_13))) (Nat.add (Nat.add (cse_49 cse_15_1) (cse_54 cse_13)) (cse_48 cse_12_1)));
                let cse_56 := cse_0 (Nat.add (Nat.add (Nat.add (Nat.add (cse_50 cse_17_1) (cse_46 cse_15_1)) (cse_47 cse_18_1)) (Nat.add (Nat.add (cse_53 cse_15_1) (cse_52 cse_13)) (cse_51 cse_12_1))) (Nat.add (Nat.add (cse_49 cse_18_1) (cse_54 cse_12_1)) (cse_48 cse_20_1)));
                let cse_57 := cse_0 (Nat.add (Nat.add (Nat.add (Nat.add (cse_50 cse_19_1) (cse_46 cse_16_1)) (cse_47 cse_17_1)) (Nat.add (Nat.add (cse_53 cse_16_1) (cse_52 cse_21_1)) (cse_51 cse_15_1))) (Nat.add (Nat.add (cse_49 cse_17_1) (cse_54 cse_15_1)) (cse_48 cse_18_1)));
                let cse_58 := Nat.add (Nat.div cse_56 (nat_lit 3)) (Nat.mul (Nat.mod cse_56 (nat_lit 3)) (nat_lit 7));
                let cse_59 := Nat.add (Nat.div cse_55 (nat_lit 3)) (Nat.mul (Nat.mod cse_55 (nat_lit 3)) (nat_lit 7));
                let cse_60 := Nat.add (Nat.div cse_57 (nat_lit 3)) (Nat.mul (Nat.mod cse_57 (nat_lit 3)) (nat_lit 7));
                let cse_61 := Nat.mul cse_60;
                let cse_62 := Nat.mul cse_58;
                let cse_63 := Nat.mul cse_59;
                let cse_64 := Nat.mod (Nat.add cse_57 (cse_0 (Nat.mul (nat_lit 3) cse_60))) C.1;
                let cse_65 := Nat.mod (Nat.add cse_56 (cse_0 (Nat.mul (nat_lit 3) cse_58))) C.1;
                let cse_66 := Nat.mod (Nat.add cse_55 (cse_0 (Nat.mul (nat_lit 3) cse_59))) C.1;
                let cse_67 := Nat.beq cse_65 (nat_lit 0);
                let cse_68 := Nat.beq cse_64 (nat_lit 0);
                let cse_69 := Nat.beq cse_66 (nat_lit 0);
                let cse_70 := @Eq Bool cse_67;
                let cse_71 := @Eq Bool cse_68;
                let cse_72 := @Eq Bool cse_69;
                let cse_73 := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (cse_25 v.1.1) (Nat.mul (nat_lit 2) (Nat.add (cse_21 v.2.1) (cse_19 v.3.1)))) v.1.1) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (cse_22 v.2.1) (cse_29 v.3.1)) v.2.1) (Nat.mul (cse_24 v.3.1) v.3.1)))) v.1.1) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (cse_18 v.2.1) (cse_31 v.3.1)) v.2.1) (Nat.mul (cse_32 v.3.1) v.3.1)) v.2.1) (Nat.mul (Nat.mul (cse_20 v.3.1) v.3.1) v.3.1)))) v.1.1) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (cse_23 v.2.1) (cse_33 v.3.1)) v.2.1) (Nat.mul (cse_34 v.3.1) v.3.1)) v.2.1) (Nat.mul (Nat.mul (cse_30 v.3.1) v.3.1) v.3.1)) v.2.1) (Nat.mul (Nat.mul (Nat.mul (cse_17 v.3.1) v.3.1) v.3.1) v.3.1))) C.1) C.1) (Nat.mod (cse_0 (Nat.add (Nat.add (cse_28 cse_41) (cse_33_1 cse_37)) (cse_31_1 cse_38))) C.1)) C.3) (Nat.mod (Nat.add (Nat.add (cse_61 (Nat.add (Nat.add (cse_61 cse_41) (cse_63 cse_37)) (cse_62 cse_38))) (cse_63 (Nat.add (Nat.add (cse_61 cse_39) (cse_63 cse_42)) (cse_62 cse_44)))) (cse_62 (Nat.add (Nat.add (cse_61 cse_45) (cse_63 cse_43)) (cse_62 cse_40)))) C.3);
                let cse_74 := Nat.land (nat_lit 1) (Nat.shiftRight C.5 cse_73);
                let cse_75 := Nat.land (nat_lit 1) (Nat.shiftRight C.6 cse_73);
                let cse_76 := Nat.land (nat_lit 1) (Nat.shiftRight C.4 cse_73);
                let cse_77 := Nat.beq cse_74 (nat_lit 0);
                let cse_78 := Nat.beq cse_75 (nat_lit 0);
                let cse_79 := Nat.beq cse_76 (nat_lit 0);
                let cse_80 := @Eq Bool cse_78;
                let cse_81 := @Eq Bool cse_77;
                let cse_82 := @Eq Bool cse_79;
                @Prod.mk Bool (Prod Bool Bool) (Bool.and (Bool.and (Bool.and (@Decidable.rec (@Eq Nat cse_64 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_64 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_64 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_64 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_71 x → Decidable (@Eq Nat cse_64 (nat_lit 0))) (fun (h : cse_71 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_64 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_64 (nat_lit 0) h)) (fun (h : cse_71 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_64 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_64 (nat_lit 0) h)) cse_68 (@Eq.refl Bool cse_68))) (@Decidable.rec (@Eq Nat cse_66 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_66 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_66 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_66 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_72 x → Decidable (@Eq Nat cse_66 (nat_lit 0))) (fun (h : cse_72 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_66 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_66 (nat_lit 0) h)) (fun (h : cse_72 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_66 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_66 (nat_lit 0) h)) cse_69 (@Eq.refl Bool cse_69)))) (@Decidable.rec (@Eq Nat cse_65 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_65 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_65 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_65 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_70 x → Decidable (@Eq Nat cse_65 (nat_lit 0))) (fun (h : cse_70 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_65 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_65 (nat_lit 0) h)) (fun (h : cse_70 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_65 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_65 (nat_lit 0) h)) cse_67 (@Eq.refl Bool cse_67)))) (Bool.or (Bool.and (Bool.and (@Decidable.rec (@Eq Nat cse_5_1 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_5_1 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_5_1 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_5_1 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_11_1 x → Decidable (@Eq Nat cse_5_1 (nat_lit 0))) (fun (h : cse_11_1 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_5_1 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_5_1 (nat_lit 0) h)) (fun (h : cse_11_1 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_5_1 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_5_1 (nat_lit 0) h)) cse_8 (@Eq.refl Bool cse_8))) (@Decidable.rec (@Eq Nat cse_4_1 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_4_1 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_4_1 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_4_1 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_9_1 x → Decidable (@Eq Nat cse_4_1 (nat_lit 0))) (fun (h : cse_9_1 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_4_1 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_4_1 (nat_lit 0) h)) (fun (h : cse_9_1 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_4_1 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_4_1 (nat_lit 0) h)) cse_6 (@Eq.refl Bool cse_6)))) (@Decidable.rec (@Eq Nat cse_3_1 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_3_1 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_3_1 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_3_1 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_10_1 x → Decidable (@Eq Nat cse_3_1 (nat_lit 0))) (fun (h : cse_10_1 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_3_1 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_3_1 (nat_lit 0) h)) (fun (h : cse_10_1 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_3_1 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_3_1 (nat_lit 0) h)) cse_7_1 (@Eq.refl Bool cse_7_1)))) (Bool.not (@Decidable.rec (@Eq Nat cse_76 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_76 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_76 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_76 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_82 x → Decidable (@Eq Nat cse_76 (nat_lit 0))) (fun (h : cse_82 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_76 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_76 (nat_lit 0) h)) (fun (h : cse_82 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_76 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_76 (nat_lit 0) h)) cse_79 (@Eq.refl Bool cse_79)))))) (@Prod.mk Bool Bool (Bool.not (@Decidable.rec (@Eq Nat cse_74 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_74 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_74 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_74 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_81 x → Decidable (@Eq Nat cse_74 (nat_lit 0))) (fun (h : cse_81 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_74 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_74 (nat_lit 0) h)) (fun (h : cse_81 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_74 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_74 (nat_lit 0) h)) cse_77 (@Eq.refl Bool cse_77)))) (Bool.not (@Decidable.rec (@Eq Nat cse_75 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_75 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_75 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_75 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_80 x → Decidable (@Eq Nat cse_75 (nat_lit 0))) (fun (h : cse_80 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_75 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_75 (nat_lit 0) h)) (fun (h : cse_80 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_75 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_75 (nat_lit 0) h)) cse_78 (@Eq.refl Bool cse_78))))))
              fun (v w : OAI.NumberTheory.Beal.Klein.Vec (OAI.NumberTheory.Beal.Klein.Initial.R C.1)) ↦
              let cse_0_2 := Nat.mul v.1.1;
              let cse_1 := Nat.mul v.3.1;
              let cse_2 := Nat.mul v.2.1;
              let cse_3 := Nat.mod (Nat.add (cse_0_2 w.2.1) (cse_0 (cse_2 w.1.1))) C.2;
              let cse_4 := Nat.mod (Nat.add (cse_1 w.1.1) (cse_0 (cse_0_2 w.3.1))) C.2;
              let cse_5 := Nat.mod (Nat.add (cse_2 w.3.1) (cse_0 (cse_1 w.2.1))) C.2;
              let cse_6 := Nat.beq cse_5 (nat_lit 0);
              let cse_7 := Nat.beq cse_3 (nat_lit 0);
              let cse_8 := Nat.beq cse_4 (nat_lit 0);
              let cse_9 := @Eq Bool cse_8;
              let cse_10 := @Eq Bool cse_6;
              let cse_11 := @Eq Bool cse_7;
              Bool.and (Bool.and (@Decidable.rec (@Eq Nat cse_5 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_5 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_5 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_5 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_10 x → Decidable (@Eq Nat cse_5 (nat_lit 0))) (fun (h : cse_10 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_5 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_5 (nat_lit 0) h)) (fun (h : cse_10 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_5 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_5 (nat_lit 0) h)) cse_6 (@Eq.refl Bool cse_6))) (@Decidable.rec (@Eq Nat cse_4 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_4 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_4 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_4 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_9 x → Decidable (@Eq Nat cse_4 (nat_lit 0))) (fun (h : cse_9 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_4 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_4 (nat_lit 0) h)) (fun (h : cse_9 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_4 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_4 (nat_lit 0) h)) cse_8 (@Eq.refl Bool cse_8)))) (@Decidable.rec (@Eq Nat cse_3 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_3 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_3 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_3 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_11 x → Decidable (@Eq Nat cse_3 (nat_lit 0))) (fun (h : cse_11 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_3 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_3 (nat_lit 0) h)) (fun (h : cse_11 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_3 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_3 (nat_lit 0) h)) cse_7 (@Eq.refl Bool cse_7))))))
        rec)
    (OAI.NumberTheory.Beal.Klein.Initial.vectors C.1))

end OAI.NumberTheory.Beal.Klein.Initial
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalPackPositive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Pack

open Multiset

/-! ### Digit lemmas -/

section

/-- Test for coordinatewise inequality of digits. The fuel tree must be deep
enough to cover all nonzero digits (at least in case of a strict inequality). -/
def digitLE (B : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun x y => x ≤ y && y < B) (fun n recFn x y =>
    x == y || x == 0 ||
    let D := B ^ (2 ^ n)
    recFn (x % D) (y % D) && recFn (x / D) (y / D))

end

/-! ### Unsigned polynomials -/

section

/-- Positive-coefficient semiring syntax. The separate zero case allows
smart constructors. -/
inductive P
| zero
| var (i : ℕ)
| num (k : ℕ)
| add (p q : P)
| mul (p q : P)

/-- Evaluation in a commutative semiring. -/
def P.eval {R : Type} [CommSemiring R] (f : ℕ → R) : P → R :=
  P.rec 0 f Nat.cast (fun _ _ a b => a + b) (fun _ _ a b => a * b)

/-- Evaluation in naturals (specialized for speed). -/
def P.val (f : ℕ → ℕ) : P → ℕ :=
  P.rec 0 f id (fun _ _ => Nat.add) (fun _ _ => Nat.mul)

/-- Weighted-degree packing in base B. -/
def P.pack (p : P) (B : ℕ) (w : ℕ → ℕ) : ℕ := p.val (fun i => B ^ w i)

end

/-! ### Packing steps -/

section

/-- A sequence of steps gives
1. a linear form on exponents (packing weight, `encoding`), and
2. a system of linear constraints (`Band`s) on exponents.

Subject to the constraints, we can decode exponents from the weight,
successively through all the variables.

Steps:

* `place` encodes one exponent, radix `n+1`. Requires that conditioned
  on previous exponents, it is determined by its residue mod `n+1`. (So for
  n = 0 we can omit it altogether.) Specifically, check that `c * exponent +
  linear form in previous exponents` lies in `[ℓ, ℓ+c*(n+1))` for some ℓ.
* `slot` encodes a whole run of `n` exponents together, radix `n+1`, provided
  their sum is at most one.
* After the last step, all remaining exponents must be zero.

All checks are implemented as weighted-degree bounds.
-/
inductive Step
| place (n : ℕ) (c : ℕ) (taps : List ℕ)
| slot (n : ℕ)

def Step.len : Step → ℕ
  | .place .. => 1
  | .slot n => n

def Step.base : Step → ℕ
  | .place n .. | .slot n => n+1

def Step.code (s : Step) (k i : ℕ) : ℕ :=
  match s with
  | .place n .. => if k = i then (if n = 0 then 0 else 1) else 0
  | .slot n => if k ≤ i ∧ i < k+n then i-k+1 else 0

def encoding : List Step → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | s :: ss, k, i => s.code k i + s.base * encoding ss (k+s.len) i

structure Band where
  w : ℕ → ℕ
  width : ℕ
  floating : Bool

def Band.lower (b : Band) (ℓ : ℕ) := if b.floating then ℓ else 0

/-- Guess lower bound by taking just enough to fit the highest nonzero digit;
intended for B a power of two. Verified by explicit digit range check. -/
def Band.guess (b : Band) (p : P) (B : ℕ) :=
  (p.pack B b.w).log2 / B.log2 + 1 - b.width

def Band.check (p : P) (B : ℕ) (b : Band) : Bool :=
  let x := p.pack B b.w
  let ℓ := b.lower (b.guess p B)
  x % B ^ ℓ == 0 && x < B ^ (ℓ+b.width)

def last (k : ℕ) : Band := ⟨fun i => if k ≤ i then 1 else 0, 1, false⟩

def Step.band (s : Step) (k : ℕ) : Band :=
  match s with
  | .place n c taps =>
    ⟨fun i => (if i < k then taps.getD i 0 else 0) + (if k = i then c else 0), c*(n+1), true⟩
  | .slot n =>
    ⟨fun i => if k ≤ i ∧ i < k+n then 1 else 0, 2, false⟩

def verify (p : P) (B : ℕ) : List Step → ℕ → Bool
  | [], k => (last k).check p B
  | s :: ss, k => (s.band k).check p B && verify p B ss (k+s.len)

end

/-! ### Soundness of the comparison -/

section

/-- Packing plan. Base should be a sufficiently large power of two (often 2^32). -/
structure Plan where
  steps : List Step
  base : ℕ := 2 ^ 32

/-- Check equality (mode none) or inequality (mode some fuel). -/
def P.check (plan : Plan) (mode : Option ℕ) (p q : P) : Bool :=
  let s := P.add p q
  let B := plan.base
  s.val (fun _ => 1) < B && verify s B plan.steps 0 &&
    let x := p.pack B (encoding plan.steps 0)
    let y := q.pack B (encoding plan.steps 0)
    mode.elim (x == y) (fun fuel => digitLE B fuel x y)

end

end OAI.NumberTheory.Beal.Klein.Pack
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalPackSurd
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficients involving √108

To apply the unsigned packing test, normalize expressions over our quadratic
field to two differences of unsigned polynomials, divided by one common
denominator. Use direct recursors for kernel reduction.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Pack

section

/-- A difference of unsigned polynomials (optimizing out known zeros). -/
inductive Signed
| z
| pos (p : P)
| neg (p : P)
| diff (p q : P)

namespace Signed

def left : Signed → P := Signed.rec .zero id (fun _ => .zero) (fun a _ => a)

def right : Signed → P := Signed.rec .zero (fun _ => .zero) id (fun _ a => a)

def eval (x : ℕ → ℝ) (a : Signed) := a.left.eval x - a.right.eval x

def opposite : Signed → Signed := Signed.rec z neg pos (fun a b => diff b a)

def add : Signed → Signed → Signed :=
  Signed.rec id
    (fun a => Signed.rec
      (pos a)
      (fun c => pos (a.add c))
      (fun d => diff a d)
      (fun c d => diff (a.add c) d))
    (fun b => Signed.rec
      (neg b)
      (fun c => diff c b)
      (fun d => neg (b.add d))
      (fun c d => diff c (b.add d)))
    (fun a b => Signed.rec
      (diff a b)
      (fun c => diff (a.add c) b)
      (fun d => diff a (b.add d))
      (fun c d => diff (a.add c) (b.add d)))

def mul : Signed → Signed → Signed :=
  Signed.rec (fun _ => z)
    (fun a => Signed.rec z
      (fun c => pos (a.mul c))
      (fun d => neg (a.mul d))
      (fun c d => diff (a.mul c) (a.mul d)))
    (fun b => Signed.rec z
      (fun c => neg (b.mul c))
      (fun d => pos (b.mul d))
      (fun c d => diff (b.mul d) (b.mul c)))
    (fun a b => Signed.rec z
      (fun c => diff (a.mul c) (b.mul c))
      (fun d => diff (b.mul d) (a.mul d))
      (fun c d => diff ((a.mul c).add (b.mul d)) ((a.mul d).add (b.mul c))))

def num (n : ℕ) : Signed := if n = 0 then .z else .pos (.num n)

end Signed
end

namespace Signed
variable (x : ℕ → ℝ)

theorem eval_z : z.eval x = 0 := by
  simp [eval, left, right]

theorem eval_num (n : ℕ) : (num n).eval x = n := by
  by_cases h : n = 0
  · simp [num, h, eval_z]
  · simp [num, h, eval, left, right, P.eval]

theorem eval_opposite (a : Signed) :
    a.opposite.eval x = - a.eval x := by
  cases a <;> simp [eval, left, right, opposite]

theorem eval_add (a b : Signed) :
    (a.add b).eval x = a.eval x + b.eval x := by
  cases a <;> cases b <;> simp [eval, left, right, add, P.eval] <;> ring

theorem eval_mul (a b : Signed) :
    (a.mul b).eval x = a.eval x * b.eval x := by
  cases a <;> cases b <;> simp [eval, left, right, mul, P.eval] <;> ring
end Signed

section

def root : ℝ := Real.sqrt 108

/-- Normalized expression `(a + b * √108)/(d+1)`. -/
structure Frac where
  d : ℕ
  a : Signed
  b : Signed

namespace Frac

def eval (x : ℕ → ℝ) (u : Frac) :=
  (u.a.eval x + u.b.eval x * root) / ((u.d+1 : ℕ) : ℝ)

def num (n : ℕ) : Frac := ⟨0, .num n, .z⟩

def neg (u : Frac) : Frac := ⟨u.d, u.a.opposite, u.b.opposite⟩

def add (u v : Frac) : Frac :=
  bif u.d == v.d then ⟨u.d, u.a.add v.a, u.b.add v.b⟩
  else
    let d := Nat.lcm (u.d+1) (v.d+1)
    let m := Signed.num (d/(u.d+1))
    let n := Signed.num (d/(v.d+1))
    ⟨d-1, (m.mul u.a).add (n.mul v.a), (m.mul u.b).add (n.mul v.b)⟩

def mul (u v : Frac) : Frac :=
  ⟨(u.d+1)*(v.d+1)-1, (u.a.mul v.a).add ((u.b.mul v.b).mul (.num 108)),
    (u.b.mul v.a).add (u.a.mul v.b)⟩

def pow (u : Frac) : ℕ → Frac :=
  Nat.rec (.num 1) (fun _ v => v.mul u)

end Frac
end

attribute [local simp] Signed.eval_z Signed.eval_num Signed.eval_opposite
  Signed.eval_add Signed.eval_mul

section

/-- Expression syntax. -/
inductive E
| var (i : ℕ)
| num (n : ℕ)
| radical
| neg (u : E)
| add (u v : E)
| sub (u v : E)
| mul (u v : E)
| pow (u : E) (n : ℕ)
| divN (u : E) (d : ℕ) -- divisor d+1
| divR (u : E)

namespace E

def lit (n : ℕ) : ℝ := if n = 0 then 0 else if n = 1 then 1 else n

def eval (x : ℕ → ℝ) : E → ℝ :=
  E.rec x lit root
    (fun _ a => -a)
    (fun _ _ a b => a + b)
    (fun _ _ a b => a - b)
    (fun _ _ a b => a * b)
    (fun _ n a => a ^ n)
    (fun _ d a => a / lit (d+1))
    (fun _ a => a / root)

def frac : E → Frac :=
  E.rec
    (fun i => ⟨0, .pos (.var i), .z⟩)
    Frac.num
    ⟨0, .z, .num 1⟩
    (fun _ => Frac.neg)
    (fun _ _ => Frac.add)
    (fun _ _ a b => a.add b.neg)
    (fun _ _ => Frac.mul)
    (fun _ n a => a.pow n)
    (fun _ d a => a.mul ⟨d, .num 1, .z⟩)
    (fun _ a => a.mul ⟨107, .z, .num 1⟩)

def check (plan : Plan) (mode : Option ℕ) (u v : E) : Bool :=
  let f := (u.sub v).frac
  P.check plan mode f.a.left f.a.right &&
    P.check plan mode f.b.left f.b.right

end E
end

end OAI.NumberTheory.Beal.Klein.Pack
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalPackTactic
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Mat.instMonoid _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reification helper for the packing trick
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Pack

section

/-- Step for exponent width ≤ n. -/
def deg (n : ℕ) : Step := .place n 1 []

/-- No digit: exponent plus dot product with previous exponents is constant. -/
def skip (w : List ℕ) : Step := .place 0 1 w

/-- Three variables; homogeneous, exponent widths ≤ n. -/
def ternary (n bits : ℕ) : Plan := ⟨[deg n, deg n, skip [1,1]], 2 ^ bits⟩

def env (xs : List ℝ) (i : ℕ) := xs.getD i 0

def vec (v : Vec ℝ) : List ℝ := [v.x, v.y, v.z]

def mat (m : Mat ℝ) : List ℝ := vec m.a ++ vec m.b ++ vec m.c

def form (a : Form ℝ) : List ℝ :=
  [a.xxxx, a.xxxy, a.xxxz, a.xxyy, a.xxyz, a.xxzz, a.xyyy, a.xyyz, a.xyzz, a.xzzz,
    a.yyyy, a.yyyz, a.yyzz, a.yzzz, a.zzzz]

end

open Lean Meta Elab _root_.Lean.Meta.Tactic _root_.Lean.Elab.Tactic
end OAI.NumberTheory.Beal.Klein.Pack
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on physical invariants on the sphere

We check all inequalities in homogeneous form. Using cyclic symmetry
and overall sign change, it's enough to check two simplicial cones.
Subdivide recursively until the polynomial has nonnegative coefficients
in cone coordinates (for the disjunction: at least one of the polynomials).

-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Phys

open Pack

/-! ### Target polynomials with denominators cleared -/

/-! ### Cone certificate -/

local instance instAddE : Add E := ⟨.add⟩
local instance instSubE : Sub E := ⟨.sub⟩
local instance instNegE : Neg E := ⟨.neg⟩
local instance instMulE : Mul E := ⟨.mul⟩
local instance instPowENat : Pow E ℕ := ⟨.pow⟩
local instance instNatCastE : NatCast E := ⟨.num⟩

/-! ### Two fundamental cones -/

end OAI.NumberTheory.Beal.Klein.Phys
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveCommon
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sieving for (3,4,7): common machinery

 we build on Pair/Sieve.lean
for Bit→Nat packing. Here, the main bitsets are:

* At fixed small invariants q,h, all t in our search range that survive
  local and syzygy-square sieves.
* In a quartic-model box at fixed z, all pairs (x,y) where q(x,y,z)
  vanishes modulo several small primes.

In both cases we build the mask for a single modulus from a small tile.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair

/-- Identity on functions. To encourage sharing over small inputs,
force evaluation of the index before applying the function. -/
def memo (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.rec 0 (fun j _ => (f j).add 0) (i.add 1)

/-- All indices from 0 to n-1. -/
def loop (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i b => b && f i) n

/-- A list of independent verification targets. -/
def tasks {α : Type} (check : α → Bool) : List α → Prop :=
  List.rec True (fun a _ rest => check a = true ∧ rest)

/-- If `x` may be a `d`th power of a nonnegative integer, run a test with
its root as input. Never relies on the guess for its own sake: checks
the power equality or strict bracketing. -/
def ifPower (d depth : ℕ) (x : ℤ) (k : ℕ → Bool) : Bool :=
  (x < 0) ||
  let n := x.toNat
  let a := bisect d n depth 0
  ((a^d == n) && k a) || (a^d < n && n < (a+1)^d)

end OAI.NumberTheory.Beal.Klein.Sieve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveBoxes
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup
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

def width := 201
def size := width*width

def coord (i : ℕ) : ℤ := (i : ℤ) - 100

/-! ### Modular sieve -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def line : ℕ → Form ℕ → ℕ → ℕ → ℕ → ℕ :=
  (fun (p : Nat) (A : OAI.NumberTheory.Beal.Klein.Form Nat) (offset y z : Nat) ↦ @Nat.rec (fun (x : Nat) ↦ Nat) (nat_lit 0) (fun (a s : Nat) ↦ Nat.lor (@cond Nat (@Decidable.rec (@Eq Nat (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0)) (fun (x : Decidable (@Eq Nat (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ @Eq Bool (Nat.beq (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0)) x → Decidable (@Eq Nat (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0))) (fun (h : @Eq Bool (Nat.beq (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0)) Bool.false) ↦ @Decidable.isFalse (@Eq Nat (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0)) (@Nat.ne_of_beq_eq_false (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0) h)) (fun (h : @Eq Bool (Nat.beq (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0)) Bool.true) ↦ @Decidable.isTrue (@Eq Nat (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0)) (@Nat.eq_of_beq_eq_true (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0) h)) (Nat.beq (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0)) (@Eq.refl Bool (Nat.beq (Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.1 (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul A.2 (Nat.add y offset)) (Nat.mul A.3 z)))) (Nat.add a offset)) (Nat.mul (nat_lit 3) (Nat.add (Nat.mul (Nat.add (Nat.mul A.4 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.5) z)) (Nat.add y offset)) (Nat.mul (Nat.mul A.6 z) z)))) (Nat.add a offset)) (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.7 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 3) A.8) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.9) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul A.10 z) z) z)))) (Nat.add a offset)) (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.11 (Nat.add y offset)) (Nat.mul (Nat.mul (nat_lit 2) A.12) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (nat_lit 3) A.13) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (nat_lit 2) A.14) z) z) z)) (Nat.add y offset)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.15 z) z) z) z))) p) (nat_lit 0))))) (Nat.shiftLeft (nat_lit 1) a) (nat_lit 0)) s) p)

/-! ### Exact test -/

/-- If divisible with nonzero quotient, provide this quotient. -/
def ifQuot (x d : ℤ) (k : ℤ → Bool) : Bool :=
  (d != 0) && (x == 0 || x % d != 0 || k (x/d))

def reject (b : Box) (P : Vec ℤ) : Bool :=
  (b.d % P.content != 0) ||
  (b.A.q P != 0) ||
  ifQuot (b.A.h P * b.d ^ 2) (b.g ^ 3) fun z =>
    ifQuot (b.A.t9 P * b.d ^ 6) (9 * b.g ^ 8) fun v =>
      ifPower 4 96 (z^7 - v^3) fun u =>
        u == 0 || u.gcd v.natAbs != 1

/-! ### Run -/

end Boxes
end OAI.NumberTheory.Beal.Klein.Sieve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveSyzygy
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

def width := 262144

/-- Row index → value of t. -/
def tval (i : ℕ) : ℤ := (i : ℤ) - 163840

/-! ### Local masks -/

/-! ### Square sieve -/

/-- Like InvData.rhs, with negation via multiplication by `m`. -/
def poly (m q h t : ℕ) : ℕ :=
  let a := h^7 + 938*h^5*q^3 + 9288*h^3*q^6 + 23328*h*q^9
  let b := 21*h^4*q + m * (612*h^2*q^4 + 3888*q^7)
  let c := 66*h*q^2
  a + (b + m * ((c + t)*t))*t

/-! ### Candidate lookup

Rightmost leaf of each left subtree serves as a pivot. No correctness of
the key order or uniqueness is needed; test for equality at the leaf.
-/

def key (a : InvData ℤ) : ℤ :=
  (a.q*249 + a.h)*width + a.t

def pivot : Tree (InvData ℤ) → ℤ :=
  Tree.rec key (fun _ _ _ r => r)

def lookup (a : InvData ℤ) : Tree (InvData ℤ) → Bool :=
  Tree.rec
    (fun b => decide (a = b))
    (fun l _ left right => if key a ≤ pivot l then left else right)

def known (a : InvData ℤ) : Bool :=
  lookup a candidates || decide (a ∈ exceptions)

/-! ### Run -/

def exactTest (q h t : ℤ) : Bool :=
  ifPower 2 32 (InvData.rhs q h t) fun j =>
    known ⟨q,h,t,j⟩

end Syzygy
end OAI.NumberTheory.Beal.Klein.Sieve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mean_Refine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Mean
open Filter Topology

variable {J P : Type} {Y : P → J → Type}

/-- A refinement of the index filter, sample sequences and means for a family of
mean spaces at each index. -/
structure Refinement (F : Filter J) (m : ∀ p j, Mean (Y p j)) where
  I : Type
  U : Ultrafilter I
  index : I → J
  tendsto : Tendsto index U F
  Z : P → Type
  pr : ∀ {p}, Z p → ∀ i, Y p (index i)
  mean : ∀ p, Mean (Z p)
  calm {p} (z : Z p) (f : ∀ j, Y p j → ℝ)
      (hb : ∀ j, Bdd (f j))
      (hn : ∀ j y, 0 ≤ f j y)
      (h : Tendsto (fun j => m p j (f j)) F (𝓝 0)) :
    Tendsto (fun i => f _ (pr z i)) U (𝓝 0)
  fatou {p} (f : ∀ i, Y p (index i) → ℝ)
      (hb : ∀ i, Bdd (f i)) (hn : ∀ i y, 0 ≤ f i y)
      (g : Z p → ℝ) (hg : Bdd g)
      (h : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, g z ≤ f i (pr z i) + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, mean p g ≤ m p _ (f i) + ε

end OAI.NumberTheory.Beal.Mean
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Cubic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary cubic forms

Polynomial identities in a normalization useful for Mordell's correspondence.
In addition to the cubic `F`, we use the Hessian quadratic form `H` and the
associated cubic `G`. Our main tool is a two-vector identity `bracket` expressing
the determinant of the values of `F,G` on a pair in terms of the Hessian and the
determinant of the pair.
-/

set_option autoImplicit false

section

namespace OAI.NumberTheory.Beal.Mordell

structure Cubic (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  B : R

variable {R : Type*} [CommRing R]

def det (p q : R × R) : R := p.1 * q.2 - p.2 * q.1

def combo (p q t : R × R) : R × R :=
  (p.1 * t.1 + q.1 * t.2, p.2 * t.1 + q.2 * t.2)

namespace Cubic

variable (f : Cubic R)

def Valid := 2 * f.B = f.b * f.c - f.a * f.d

variable (hf : f.Valid) (p q t : R × R)

def F (p : R × R) : R :=
  f.a * p.1 ^ 3 + 3 * f.b * p.1 ^ 2 * p.2 + 3 * f.c * p.1 * p.2 ^ 2 + f.d * p.2 ^ 3

def A := f.b ^ 2 - f.a * f.c
def C := f.c ^ 2 - f.b * f.d

/-- `-108` times this is the ordinary discriminant when valid. -/
def disc := f.B ^ 2 - f.A * f.C

def h (p q : R × R) :=
  f.A * p.1 * q.1 + f.B * (p.1 * q.2 + p.2 * q.1) + f.C * p.2 * q.2

def H (p : R × R) := f.h p p

def adj (p : R × R) : R × R :=
  (f.b * p.1 ^ 2 + 2 * f.c * p.1 * p.2 + f.d * p.2 ^ 2,
    -(f.a * p.1 ^ 2 + 2 * f.b * p.1 * p.2 + f.c * p.2 ^ 2))

def G (p : R × R) := f.h (f.adj p) p

def g := f.b * f.A - f.a * f.B

/-- Change of variables with columns `p,q`. -/
def trans (p q : R × R) : Cubic R where
  a := f.F p
  b := det (f.adj p) q
  c := det (f.adj q) p
  d := f.F q
  B := det p q ^ 2 * f.h p q

end Cubic

end OAI.NumberTheory.Beal.Mordell
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Equations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Problem and intermediate target for a finite exclusion of Mordell equations.
-/

set_option autoImplicit false

section

namespace OAI.NumberTheory.Beal.Mordell

def Problem : Prop :=
  ∀ {x y z : ℤ} {m : ℕ}, 2 ≤ |z| → 5 ≤ m →
    |z| ^ (2 * m + 1) ≤ 2 ^ 167 → x ≤ 2 ^ 64 →
    IsCoprime x z → y ^ 2 = x ^ 3 + z ^ (2 * m + 1) → False

structure Cubic.Normal (f : Cubic ℤ) : Prop where
  ga : 0 ≤ f.g
  shortH : 3 * f.A ^ 2 ≤ 4 * |f.disc|
  shortF : 27 * f.a ^ 4 ≤ 256 * |f.disc|
  shear : (0 ≤ f.b ∧ f.b < f.a) ∨
    (f.a = 0 ∧ 0 ≤ f.c ∧ f.c < 2 * f.b)

structure Case (f : Cubic ℤ) (m : ℕ) (t : ℤ × ℤ) : Prop where
  valid : f.Valid
  normal : f.Normal
  two : 2 ≤ |f.disc|
  five : 5 ≤ m
  small : |f.disc| ^ (2 * m + 1) ≤ 2 ^ 167
  prim : IsCoprime t.1 t.2
  value : f.F t = |f.disc| ^ m
  upper : f.H t ≤ 2 ^ 64
  cop : IsCoprime (f.H t) f.disc

def Exclusion : Prop := ∀ {f m t}, ¬Case f m t

end OAI.NumberTheory.Beal.Mordell
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Bounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Archimedean certificate tests

Again `t` solves `F(t) = T`. To use the determinant lower bound we need
archimedean control. We have an upper bound on `H(t)`, so often it's enough
to use the simple radial idea:

* `radial`: given a witness vector `p` short relative to the lower bound on
  `|det(p,t)|`, we improve a *lower* bound for `H(t)`. A convenient proxy for
  length is `score`, homogeneous of degree six.

To go higher when that fails:

* `angular`: given one or three witnesses `p` with `F(p)` small, we exclude a
  positive interval for `H(t)`. Indeed the cubic values being too small forces
  `(3 H(p) H(t) + 4 z det(p,t)²)² < (H(p) H(t))²` by the bracket identity, where `z`
  is the (normalized) discriminant. This contradicts `z ≥ 0`. For `z < 0`,
  this amounts to `p` forming an angle over 45° with `t`, unoriented in the
  Hessian metric. We use three witnesses well spread out so that doesn't work.
-/

set_option autoImplicit false

section

namespace OAI.NumberTheory.Beal.Mordell.Cubic

def score (f : Cubic ℤ) (p : ℤ × ℤ) :=
  f.H p ^ 3 + (f.disc + |f.disc|) * f.F p ^ 2

def Far (f : Cubic ℤ) (t p : ℤ × ℤ) : Prop :=
  f.h p t ^ 2 < -f.disc * det p t ^ 2

end OAI.NumberTheory.Beal.Mordell.Cubic
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Congruence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence conditions

Given a witness vector `p`, bound `|det(p,t)|` from below: `det_lower`.
This uses the bracket identity and that `t` solves

    F(t) = T := |z|^m

with `z` the (normalized) discriminant and `H(t)` invertible mod `z`. In
essence, the two vectors must have the same direction modulo the gcd of `T`
and `F(p)`, with losses controlled by `H(p)` and the number 3.

We also collect a couple necessary conditions not involving the witness.
-/

set_option autoImplicit false

section

namespace OAI.NumberTheory.Beal.Mordell

open Cubic

/-- The determinant lower bound used by the checker.
`F` and `H` are the absolute values at `p`.
`k` can be 1 if agreement mod 3 is known; otherwise use 3. -/
def gap (T m F H k : ℕ) : ℕ :=
  let n := T.gcd F
  n / n.gcd (3 * (k * H) ^ m)

/-- `r` represents `t` up to sign mod 3. -/
def Line (t r : ℤ × ℤ) : Prop :=
  (3 ∣ t.1 - r.1 ∧ 3 ∣ t.2 - r.2) ∨ (3 ∣ t.1 + r.1 ∧ 3 ∣ t.2 + r.2)

end OAI.NumberTheory.Beal.Mordell
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Tape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Basic utilities for the kernel checker:

* small arithmetic circuits producing natural numbers; for conditions,
  zero means true, so that + is AND, × is OR
* signed differences
* testers that can fail or request more data from a tape
-/

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check

/-! ## Conditions -/

def eq (x y : ℕ) := x ^^^ y
def le (x y : ℕ) := x - y
def lt (x y : ℕ) := x + 1 - y
def neg (x : ℕ) := 1 - x

@[simp] theorem eq_ok (x y : ℕ) : eq x y = 0 ↔ x = y := by
  constructor
  · intro h
    simpa [Nat.xor_assoc] using congrArg (· ^^^ y) (show x ^^^ y = 0 from h)
  · rintro rfl; exact Nat.xor_self _
@[simp] theorem le_ok (x y : ℕ) : le x y = 0 ↔ x ≤ y := Nat.sub_eq_zero_iff_le
@[simp] theorem lt_ok (x y : ℕ) : lt x y = 0 ↔ x < y := Nat.sub_eq_zero_iff_le
@[simp] theorem neg_ok (x : ℕ) : neg x = 0 ↔ x ≠ 0 := by unfold neg; omega

variable {α : Type}

/- To optimize the checker, we first inline while the recursor
is a free variable. We will eventually apply to the actual recursor;
the abstraction helps with definitional equality. -/

abbrev Recursor : Type 1 :=
  ∀ {motive : ℕ → Type}, motive 0 → (∀ n, motive n → motive (n+1)) → ∀ n, motive n

class Folds where
  natRec : Recursor

instance instFolds : Folds := ⟨@Nat.rec⟩

def branch [Folds] (c : ℕ) (yes no : α) : α :=
  Folds.natRec (motive := fun _ => α) yes (fun _ _ => no) c

/-! ## Signed differences -/

structure Z where
  plus : ℕ
  minus : ℕ

namespace Z

def val (x : Z) : ℤ := x.plus - (x.minus : ℤ)

def nat (n : ℕ) : Z := ⟨n, 0⟩

instance instZero : Zero Z := ⟨nat 0⟩
instance instOne : One Z := ⟨nat 1⟩
instance instNeg : Neg Z := ⟨fun x => ⟨x.minus, x.plus⟩⟩
instance instAdd : Add Z := ⟨fun x y => ⟨x.plus + y.plus, x.minus + y.minus⟩⟩
instance instSub : Sub Z := ⟨fun x y => x + -y⟩
instance instMul : Mul Z :=
  ⟨fun x y => ⟨x.plus * y.plus + x.minus * y.minus, x.plus * y.minus + x.minus * y.plus⟩⟩

def scale (n : ℕ) (x : Z) : Z :=
  ⟨n * x.plus, n * x.minus⟩

def toNat (x : Z) := x.plus - x.minus
def abs (x : Z) := x.toNat + (-x).toNat
def sq (x : Z) : ℕ := x.abs ^ 2

def half (x : Z) : Z :=
  ⟨x.plus / 2, x.minus / 2⟩

def even (x : Z) := (x.plus + x.minus) % 2

def negative (x : Z) := lt x.plus x.minus
def le (x y : Z) := (x - y).toNat

variable (x y : Z) (n : ℕ)

@[simp] theorem val_nat : (nat n).val = n := by simp [val, nat]

@[simp] theorem val_zero : (0:Z).val = 0 := rfl
@[simp] theorem val_one : (1:Z).val = 1 := rfl

@[simp] theorem val_neg : (-x).val = -x.val := by
  unfold val
  rw [neg_sub]
  rfl
@[simp] theorem val_add : (x + y).val = x.val + y.val := by
  unfold val
  change ↑(x.plus + y.plus) - (↑(x.minus + y.minus):ℤ) = _
  omega
@[simp] theorem val_sub : (x - y).val = x.val - y.val := by
  change (x + -y).val = _
  rw [val_add, val_neg, sub_eq_add_neg]

@[simp] theorem val_mul : (x * y).val = x.val * y.val := by
  unfold val
  change ↑(x.plus * y.plus + x.minus * y.minus) - (↑(x.plus * y.minus + x.minus * y.plus):ℤ) = _
  simp only [Nat.cast_add, Nat.cast_mul]
  grobner

@[simp] theorem val_scale : (scale n x).val = n * x.val := by
  simp [val, scale, mul_sub]

@[simp] theorem toNat_val : x.toNat = x.val.toNat := by unfold val toNat; omega

@[simp] theorem abs_val : x.abs = x.val.natAbs := by
  simp only [abs, toNat_val, val_neg]
  omega

@[simp] theorem sq_val : (x.sq : ℤ) = x.val ^ 2 := by simp [sq]

@[simp] theorem negative_ok : x.negative = 0 ↔ x.val < 0 := by simp [negative, val]

@[simp] theorem le_ok : x.le y = 0 ↔ x.val ≤ y.val := by simp [le]

end Z

/-! ## Testers -/

/-- On success, consume some tape (little-endian bits). A zero result
means failure. -/
abbrev Test := ℕ → ℕ

section
variable [Folds]

def reject : Test := fun _ => 0
def done : Test := fun tape => tape
def need (c : ℕ) (k : Test) : Test := branch c k reject
def ifNeeded (c : ℕ) (k : Test) : Test := branch c k done

/-- Sequence two tests, checking the first result is nonzero. -/
def both (f g : Test) : Test := fun tape =>
  Folds.natRec (motive := fun _ => ℕ) 0 (fun i _ => g (i + 1)) (f tape)

def field (bits : ℕ) (k : ℕ → Test) : Test := fun tape =>
  k (tape % 2 ^ bits) (tape >>> bits)

def loop (body : ℕ → Test) (n : ℕ) : Test :=
  Folds.natRec (motive := fun _ => Test) done (fun i rest => both (body i) rest) n

end

def Pass (f : Test) : Prop := ∃ tape, f tape ≠ 0

end OAI.NumberTheory.Beal.Mordell.Check
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Checker
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Certificate checker, from bottom (witness tests) to top
(coefficient enumeration).

Each tester consumes data from a bit tape; success means the final
tape is nonzero. Data read off the tape is entirely untrusted. For
conditions we use arithmetic on naturals with **zero** for true.

Tests are grouped into layers with a boundary for inlining:
`search`, `form`, `sieve`, `solve`, `angle`. Each layer takes a tester
argument for the next layer.
-/

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check

variable [Folds]

/-! ## Arithmetic -/

structure Vec where
  x : ℕ
  y : Z

def Vec.det (p r : Vec) := r.y.scale p.x - p.y.scale r.x

structure Form where
  a : ℕ
  b : ℕ
  c : Z
  d : Z

namespace Form

variable (f : Form)

def A := Z.nat (f.b ^ 2) - f.c.scale f.a
def B2 := f.c.scale f.b - f.d.scale f.a
def B := f.B2.half
def C := Z.nat f.c.sq - f.d.scale f.b
def disc := Z.nat f.B.sq - f.A * f.C
def D := f.disc.abs

def F (p : Vec) :=
  Z.nat (f.a * p.x ^ 3)
    + p.y.scale (3 * f.b * p.x ^ 2)
    + (f.c.scale (3 * p.x) + f.d * p.y).scale p.y.sq

def H (p : Vec) :=
  f.A.scale (p.x ^ 2) + (f.B * p.y).scale (2 * p.x) + f.C.scale p.y.sq

def dot (p q : Vec) :=
  f.A.scale (p.x * q.x) + f.B * (p.y.scale q.x + q.y.scale p.x) + f.C * p.y * q.y

def spread (p q r : Vec) :=
  (f.dot p q * f.dot q r * f.dot r p).toNat

def weight := 2 * f.disc.toNat

def score (p : Vec) :=
  let h := f.H p
  (h.scale h.sq + Z.nat (f.weight * (f.F p).sq)).toNat

/-! ## Witnesses -/

def T (m : ℕ) := f.D ^ m

/-- `r` is line information mod 3 (unused when 3 ∤ D). -/
def factor (r p : Vec) : ℕ :=
  branch (f.D % 3) (branch ((p.det r).abs % 3) 1 3) 3

def good (m : ℕ) (p : Vec) :=
  eq (p.x.gcd p.y.abs) 1 + neg (eq (f.F p).abs (f.T m))

def distance (m : ℕ) (r p : Vec) :=
  gap (f.T m) m (f.F p).abs (f.H p).abs (f.factor r p)

def radial (m : ℕ) (r : Vec) (L : ℕ) (p : Vec) :=
  f.good m p +
    lt (f.score p * (L ^ 3 + f.weight * f.T m ^ 2))
       ((f.D * f.distance m r p ^ 2) ^ 3)

def angular (m : ℕ) (r : Vec) (L U : ℕ) (p : Vec) :=
  f.good m p +
    lt (2 * (L ^ 2 * U * (f.F p).sq + f.T m ^ 2 * f.score p))
       ((f.distance m r p * L) ^ 2 * (f.H p).sq)

end Form

/-! ## Tape of witnesses -/

def vector (k : Vec → Test) : Test :=
  field 6 fun b =>
    field (b + 1) fun x =>
      field (b + 1) fun y =>
        k ⟨x, ⟨y, 2 ^ b⟩⟩

def bound (k : ℕ → Test) : Test :=
  field 7 fun n => k (2 ^ n)

/-- Certify `L < H(t)` implies `U < H(t)`. -/
def angle (f : Form) (m : ℕ) (r : Vec) (L U : ℕ) : Test :=
  vector fun p =>
    need (f.angular m r L U p) <|
      ifNeeded f.disc.negative <|
        vector fun q => vector fun s =>
          need (f.angular m r L U q + f.angular m r L U s + f.spread p q s) done

/-- Starting with `L < H(t)`, until `L ≥ 2^64`, move to a new bound. -/
def bands (test : ℕ → ℕ → Test) (fuel : ℕ) : ℕ → Test :=
  Folds.natRec (motive := fun _ => ℕ → Test) (fun _ => reject)
    (fun _ rest L =>
      ifNeeded (lt L (2 ^ 64)) <|
        bound fun U => both (test L U) (rest U))
    fuel

def solve (test : Form → ℕ → Vec → ℕ → ℕ → Test)
    (f : Form) (m : ℕ) (r : Vec) : Test :=
  bound fun L => vector fun p =>
    need (f.radial m r L p) (bands (test f m r) 16 L)

/-! ## Mod 3 sieve -/

/-- Visit four directions, with F and H at the direction. -/
def Form.four {α : Type} (f : Form) (join : α → α → α)
    (visit : Vec → Z → Z → α) : α :=
  let m := Z.nat f.a + f.c.scale 3
  let n := Z.nat (3 * f.b) + f.d
  let s := f.A + f.C
  let t := f.B.scale 2
  join (visit ⟨1, 0⟩ (Z.nat f.a) f.A) <|
  join (visit ⟨0, 1⟩ f.d f.C) <|
  join (visit ⟨1, 1⟩ (m + n) (s + t))
       (visit ⟨1, -1⟩ (m - n) (s - t))

def match9 (T : ℕ) (F : Z) :=
  eq (F.abs % 9) (T % 9) * eq (F.abs % 9 + T % 9) 9

/-- If 3∤D, just check once if any of the four lines survives.
If 3∣D, check each surviving line separately. -/
def sieve (test : Form → ℕ → Vec → Test) (f : Form) (m : ℕ) : Test :=
  branch (f.D % 3)
    (f.four both (fun r F H =>
      ifNeeded (match9 (f.T m) F + neg (H.abs % 3)) (test f m r)))
    (ifNeeded (f.four (· * ·) (fun _ F _ => match9 (f.T m) F)) (test f m ⟨0, 0⟩))

/-! ## Per form -/

/-- Test the starting exponent (even if already too large), then
keep incrementing as long as the size condition holds. -/
def exponents (D : ℕ) (test : ℕ → Test) (fuel : ℕ) : ℕ → Test :=
  Folds.natRec (motive := fun _ => ℕ → Test) (fun _ => reject)
    (fun _ rest m =>
      branch (le (D ^ (2 * (m + 1) + 1)) (2 ^ 167))
        (both (test m) (rest (m + 1)))
        (test m))
    fuel

def Form.necessary (f : Form) :=
  le 2 f.D + le (3 * f.A.sq) (4 * f.D) + le (27 * f.a ^ 4) (256 * f.D) +
  eq ((f.A.abs.gcd f.B.abs).gcd f.C.abs) 1

def form (test : Form → ℕ → Test) (f : Form) : Test :=
  ifNeeded f.B2.even <|
    ifNeeded f.necessary (exponents f.D (test f) 100 5)

/-! ## Enumerating coefficients

Digit functions etc mirror `Key.lean`.
-/

def endpoint (k : Z → Test) : Test :=
  field 20 fun n => k ⟨n, 524288⟩

/-- Read strict endpoints for the current coefficient and validate them
via its key digit. Loop over the necessary interval; send down the key
bounds adjusted for this digit. -/
def digitLoop (lo hi : Z) (w : ℕ) (limit : ℕ) (digit : Z → Z)
    (body : Z → Z → Z → Test) : Test :=
  endpoint fun left => endpoint fun right =>
    let l := digit left
    let r := digit right
    need (l.negative * (l.scale w + Z.nat w).le lo +
          (Z.nat limit).le r * hi.le (r.scale w)) <|
      loop (fun i =>
        let x := right - Z.nat (i + 1)
        let v := (digit x).scale w
        body x (lo - v) (hi - v))
      (right - left - 1).toNat

def limitB (a : ℕ) := branch a 14 a
def digitB (a : ℕ) (b : Z) := branch a (b - 1) b

def limitC (a b : ℕ) := branch a (2 * b) 445
def digitC (a b : ℕ) (c : Z) :=
  branch a c (Z.nat 222 - (Z.nat (b ^ 2) - c.scale a))

def offset (a b : ℕ) :=
  branch a (148676 - (148676 - 816 * b ^ 2)) 148676

def limitD (a b : ℕ) := 2 * offset a b + 1

def digitD (a b : ℕ) (c d : Z) : Z :=
  let f : Form := ⟨a, b, c, d⟩
  let slope := f.A.scale (2 * b) - f.B2.scale a
  let raw := Z.nat f.B2.sq - f.A.scale 4 * f.C
  Z.nat (branch slope.negative 0 (Z.nat (offset a b + 1) + raw).toNat) - 1

def search (test : Form → Test) (l r : ℕ) : Test :=
  digitLoop (Z.nat l) (Z.nat r) 3750000000 25 id fun a lo hi =>
    let a := a.toNat
    digitLoop lo hi 150000000 (limitB a) (digitB a) fun b lo hi =>
      let b := b.toNat
      digitLoop lo hi 300000 (limitC a b) (digitC a b) fun c lo hi =>
        digitLoop lo hi 1 (limitD a b) (digitD a b c) fun d _ _ =>
          test ⟨a, b, c, d⟩

/-- Check one key interval [l,r). -/
def checker : ℕ → ℕ → Test := search (form (sieve (solve angle)))

end OAI.NumberTheory.Beal.Mordell.Check
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Fast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Optimizing the checker for the kernel. Inline it all (down to Nat
primitives) as a DAG, and prove equality by reflexivity. We do this
parametrically in the recursor to avoid reducing folds at
optimization/proof time.

Before inlining, insert cuts at layer boundaries. These are meant
to improve how much of the DAG gets rebuilt at each call. We retain
a function boundary (using a trivial identity fence) but break up
the form argument into its six naturals to enable more sharing.
-/

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check

def hold {α : Type} (x : α) := x

end OAI.NumberTheory.Beal.Mordell.Check
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Key
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cubic enumeration key

We encode the necessary coefficient bounds as conditions on a mixed-radix key.
Each of its four digits depends only on the corresponding prefix of coefficients,
and is monotone in the current coefficient. This makes it easy to chunk a proof by
key interval, cutting each coefficient loop to just the necessary range.

The subtle digit is the last one, bounding `d` implicitly. The raw expression
for `4 disc` is quadratic in `d`, but normality forces `g ≥ 0`, i.e. we're in the
increasing part.
-/

set_option autoImplicit false

section

namespace OAI.NumberTheory.Beal.Mordell

namespace Enumeration

def limitB (a : ℤ) := if a = 0 then 14 else a
def digitB (a b : ℤ) := if a = 0 then b - 1 else b

def limitC (a b : ℤ) := if a = 0 then 2 * b else 445
def digitC (a b c : ℤ) := if a = 0 then c else 222 - (b ^ 2 - a * c)

def twiceB (a b c d : ℤ) := b * c - a * d
def raw (a b c d : ℤ) := twiceB a b c d ^ 2 - 4 * (b ^ 2 - a * c) * (c ^ 2 - b * d)
def slope (a b c d : ℤ) := 2 * b * (b ^ 2 - a * c) - a * twiceB a b c d

def offset (a b : ℤ) :=
  if a = 0 then min 148676 (816 * b ^ 2) else 148676

def limitD (a b : ℤ) := 2 * offset a b + 1

def digitD (a b c d : ℤ) :=
  if slope a b c d < 0 then -1 else max (-1) (offset a b + raw a b c d)

def suffixD (f : Cubic ℤ) := 4 * f.disc + offset f.a f.b
def suffixC (f : Cubic ℤ) := 300000 * digitC f.a f.b f.c + suffixD f
def suffixB (f : Cubic ℤ) := 150000000 * digitB f.a f.b + suffixC f
def key (f : Cubic ℤ) := 3750000000 * f.a + suffixB f

structure Step (weight limit : ℤ) (digit : ℤ → ℤ) (x s t : ℤ) : Prop where
  split : s = weight * digit x + t
  legal : 0 ≤ digit x ∧ digit x < limit
  tail : 0 ≤ t ∧ t < weight
  mono : Monotone digit

end Enumeration

open Enumeration

def Chunk (l r : ℕ) : Prop :=
  ∀ {f m t}, Case f m t → l ≤ key f ∧ key f < r → False

end OAI.NumberTheory.Beal.Mordell
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Denominators
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology

variable {p : Nat.Primes}

lemma prime_one_lt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt

lemma prime_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := zero_lt_one.trans (prime_one_lt p)

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Gauge_Defs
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

/-! ## Gauges -/

/-- Height (projective convention; natural log). -/
def height (g : P → V → ℝ) (x : V) : ℝ := mean fun v => log (g v x)

variable {ι : Type*}

/-! ## Constructions -/

/-- Coordinate sup norm. For empty index sets, relies on Mathlib's
convention that the empty `ℝ` supremum is zero. -/
def sup (v : P) (x : ι → K) : ℝ := ⨆ i, abv v (x i)

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Infinity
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

end RootI

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Minkowski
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

open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (finrank)

/-- A (two-entry) row. -/
abbrev Row (R : Type*) := Fin 2 → R

/-- Bounds parallel to a frame. The two rows need not be orthogonal. -/
structure Box (K : Type) where
  b : Fin 2 → Row K
  w : Fin 2 → ℝ

namespace Box

omit [NumberField K] in
/-- Standard box. -/
def std : Box K := ⟨Pi.basisFun K _, 0⟩

variable (B : Box K)

omit [NumberField K] in
def det : K := B.b 0 0 * B.b 1 1 - B.b 0 1 * B.b 1 0

omit [Field K] [NumberField K] in
def vol : ℝ := ∑ i, B.w i

end Box
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Star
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

open WindowPrice

/-- Clearing denominators. -/
structure Cleared (x : Row K) where
  d : 𝓞 K
  ne : d ≠ 0
  num : Row (𝓞 K)
  eqn (i) : (num i : K) = d * x i

lemma cleared_nonempty (x : Row K) : Nonempty (Cleared x) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) x
  choose n hn using hd
  exact ⟨⟨d, nonZeroDivisors.coe_ne_zero _, n, hn⟩⟩

def clearRow (x : Row K) : Cleared x := Classical.choice (cleared_nonempty x)

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Balance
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

open WindowPrice
open scoped Topology

variable {X : Type}
  [Finite X]
  [Nonempty X]
  {J : Type}
  [Fintype J]

section

variable {ι : Type} (n : ι → ℝ)

/-- Error factor including the cooling expense coefficient `C`. -/
def charge (S H : Finset ι) (C : ℝ) : ℝ :=
  2 + (∑ v ∈ S, n v) + (∑ v ∈ H, n v) + C

end
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Tile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open ProbeCalculus WindowPrice Profile
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {κ : ℝ}

variable {ι : Type} [Fintype ι]

variable {t : ℝ}
  {n : ℕ}
  [NeZero n]

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_0 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_3 :
    @Module.{0, 0} Real Real Real.semiring (@Semiring.toAddCommMonoid.{0} Real Real.semiring) :=
  @Semiring.toModule.{0} Real Real.semiring

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_8 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_10 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_11 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_12 :
    NonAssocSemiring.{0} Real :=
  @Semiring.toNonAssocSemiring.{0} Real Real.semiring

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_17 :
    (K : Type) → (ec_h0 : Field.{0} K) → CommRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @NumberField.instCommRingRingOfIntegers.{0} K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_19 :
    (ι : Type) → Fintype.{0} ι → Finset.{0} ι :=
  fun (ι : Type) (ec_h2 : Fintype.{0} ι) ↦ @Finset.univ.{0} ι ec_h2

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_22 :
    ∀ (K : Type) (ec_h0 : Field.{0} K), @NumberField.{0} K ec_h0 → @Ne.{1} (@NumberField.RingOfIntegers.{0} K ec_h0) (@OfNat.ofNat.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (nat_lit 1) (@One.toOfNat1.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@AddMonoidWithOne.toOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddGroupWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0))))))) (@OfNat.ofNat.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (nat_lit 0) (@Zero.toOfNat0.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@MulZeroClass.toZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@instMulZeroClassOfSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ one_ne_zero

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_23 :
    HDiv.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_24 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_25 :
    {M₃ : Type} → (inst inst_1 : Semiring.{0} Real) → (inst_2 : AddCommMonoid.{0} Real) → (inst_3 : AddCommMonoid.{0} M₃) → (inst_4 : @Module.{0, 0} Real Real inst inst_2) → (inst_5 : @Module.{0, 0} Real M₃ inst_1 inst_3) → {σ : @RingHom.{0, 0} Real Real (@Semiring.toNonAssocSemiring.{0} Real inst) (@Semiring.toNonAssocSemiring.{0} Real inst_1)} → FunLike.{1, 1, 1} (@LinearMap.{0, 0, 0, 0} Real Real inst inst_1 σ Real M₃ inst_2 inst_3 inst_4 inst_5) Real M₃ :=
  @LinearMap.instFunLike.{0, 0, 0, 0} Real Real Real

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_26 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_34 :
    @RingHom.{0, 0} Real Real ec76338_2286_1_12 ec76338_2286_1_12 :=
  @RingHom.id.{0} Real ec76338_2286_1_12

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_35 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec76338_2286_1_0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_38 :
    Real :=
  ec76338_2286_1_8 (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_39 :
    Real → Real → Real :=
  ec76338_2286_1_26 (@instHMul.{0} Real Real.instMul)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_40 :
    (K : Type) → (ec_h0 : Field.{0} K) → Ring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_17 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_42 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K ec_h0))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_43 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76338_2286_1_0))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_44 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @Algebra.{0, 0} Rat K Rat.commSemiring (@Ring.toSemiring.{0} K (@DivisionRing.toRing.{0} K (@Field.toDivisionRing.{0} K ec_h0))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @DivisionRing.toRatAlgebra.{0} K (@Field.toDivisionRing.{0} K ec_h0) (@NumberField.to_charZero.{0} K ec_h0 ec_h1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_49 :
    (K : Type) → (ec_h0 : Field.{0} K) → Semiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_17 K ec_h0))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_50 :
    Nat → Real :=
  @Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real ec76338_2286_1_12)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_51 :
    (K : Type) → (ec_h0 : Field.{0} K) → AddGroupWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @Ring.toAddGroupWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_40 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_52 :
    Real :=
  ec76338_2286_1_8 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec76338_2286_1_0)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_53 :
    Real :=
  @Nat.rawCast.{0} Real ec76338_2286_1_43 (nat_lit 1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_54 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_57 :
    Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec76338_2286_1_35))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_58 :
    Real → Real → Real :=
  ec76338_2286_1_26 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec76338_2286_1_35))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_69 :
    (K : Type) → (ec_h0 : Field.{0} K) → NonAssocSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @Semiring.toNonAssocSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_49 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_71 :
    (K : Type) → (ec_h0 : Field.{0} K) → AddMonoidWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @AddGroupWithOne.toAddMonoidWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_51 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_72 :
    Real → Nat → Real :=
  ec76338_2286_1_24 (ec76338_2286_1_10 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec76338_2286_1_0))))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_75 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Fintype.{0} (@AlgEquiv.{0, 0, 0} Rat K K (@Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)) (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K ec_h0))) (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K ec_h0))) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @AlgEquiv.fintype.{0, 0} Rat K Rat.instField ec_h0 (ec76338_2286_1_44 K ec_h0 ec_h1) (@NumberField.to_finiteDimensional.{0} K ec_h0 ec_h1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_76 :
    (K : Type) → (ec_h0 : Field.{0} K) → AddMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @AddMonoidWithOne.toAddMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_71 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_78 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Group.{0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @AlgEquiv.aut.{0, 0} Rat K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_81 :
    (K : Type) → (ec_h0 : Field.{0} K) → AddZeroClass.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @AddMonoid.toAddZeroClass.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_76 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_83 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OfNat.ofNat.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (nat_lit 1) (@One.toOfNat1.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@AddMonoidWithOne.toOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_71 K ec_h0)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_87 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @Module.finrank.{0, 0} Rat K Rat.semiring (@Semiring.toAddCommMonoid.{0} K (ec76338_2286_1_42 K ec_h0)) (@Algebra.toModule.{0, 0} Rat K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_91 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_11 (ec76338_2286_1_87 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_94 :
    Real → Real → Real :=
  fun (t : Real) ↦ ec76338_2286_1_58 (ec76338_2286_1_72 t ec76338_2286_1_54)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_97 :
    Real → Real :=
  fun (t : Real) ↦ ec76338_2286_1_94 t ec76338_2286_1_53

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_103 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Finset.{0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @Finset.univ.{0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (ec76338_2286_1_75 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_111 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_58 (ec76338_2286_1_72 (ec76338_2286_1_91 K ec_h0 ec_h1) ec76338_2286_1_54)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_114 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_111 K ec_h0 ec_h1 ec76338_2286_1_53

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_117 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Monoid.{0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @DivInvMonoid.toMonoid.{0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (@Group.toDivInvMonoid.{0} (@AlgEquiv.{0, 0, 0} Rat K K Rat.commSemiring (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_42 K ec_h0) (ec76338_2286_1_44 K ec_h0 ec_h1) (ec76338_2286_1_44 K ec_h0 ec_h1)) (ec76338_2286_1_78 K ec_h0 ec_h1))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_127 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) ↦ ec76338_2286_1_94 t (ec76338_2286_1_114 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_162 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_2286_1_83 K ec_h0

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Numerics_Raw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Raw fractions for the `beal_num` tactic.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

/-- Raw fraction. We interpret denominator zero as denominator one,
so proofs of correctness don't need nonzero side conditions. -/
structure Q where
  n : Int
  d : Nat
  deriving Inhabited, Repr, BEq

namespace Q

def den (a : Q) : Nat := a.d.max 1

noncomputable def val (a : Q) : ℝ := a.n / (a.den : ℝ)

def int (n : Int) : Q := ⟨n, 1⟩
def nat (n : Nat) : Q := int n
def zero : Q := nat 0
def one : Q := nat 1

@[simp] theorem val_int (n : Int) : (int n).val = n := by simp [int, val, den]
@[simp] theorem val_nat (n : Nat) : (nat n).val = n := by simp [nat]
@[simp] theorem val_zero : zero.val = 0 := by simp [zero]
@[simp] theorem val_one : one.val = 1 := by simp [one]

variable (a b : Q)

def ble : Bool := a.n * b.den ≤ b.n * a.den

def min : Q := if a.ble b then a else b
def max : Q := if a.ble b then b else a

def neg : Q := ⟨-a.n, a.den⟩
def add : Q := ⟨a.n*b.den + b.n*a.den, a.den*b.den⟩
def mul : Q := ⟨a.n*b.n, a.den*b.den⟩

def inv : Q :=
  if a.n = 0 then zero
  else ⟨if 0 ≤ a.n then a.den else -(a.den : Int), a.n.natAbs⟩

/-- Power keeping natural exponentiation on unsigned data. -/
def pow (k : Nat) : Q :=
  let c : Int := (a.n.natAbs ^ k : Nat)
  ⟨if a.n < 0 && k % 2 == 1 then -c else c, a.den ^ k⟩

end Q
end OAI.NumberTheory.Beal.Numerics
end
end

section
-- module Solutions.OAIQ852BL.Beal_Numerics_Interval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Interval rules for `beal_num`.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

structure I where
  l : Q
  u : Q
  deriving Inhabited, Repr

/-- Certified interval. -/
def P (x : ℝ) (a : I) : Prop := a.l.val ≤ x ∧ x ≤ a.u.val

def Q.lt (a b : Q) : Bool := ! b.ble a

namespace I

variable (a b : I)

def exact (q : Q) : I := ⟨q,q⟩

def neg : I := ⟨a.u.neg, a.l.neg⟩
def max : I := ⟨a.l.max b.l, a.u.max b.u⟩
def abs : I := (exact Q.zero).max (a.max a.neg)
def add : I := ⟨a.l.add b.l, a.u.add b.u⟩
def sub : I := a.add b.neg

def scale (q : Q) : I :=
  if Q.zero.ble q then ⟨a.l.mul q, a.u.mul q⟩
  else ⟨a.u.mul q, a.l.mul q⟩

def hull : I := ⟨a.l.min b.l, a.u.max b.u⟩
def mul : I := (a.scale b.l).hull (a.scale b.u)

/-- Inversion allowed when interval avoids zero. -/
def away : Bool := Q.zero.lt a.l || a.u.lt Q.zero
def inv : I := ⟨a.u.inv, a.l.inv⟩
def div : I := a.mul b.inv

def pow (n : Nat) : I :=
  let c := if n%2 == 1 then a else a.abs
  ⟨c.l.pow n, c.u.pow n⟩

end I

variable {x y : ℝ} {a b : I}

def Q.sci (n : Nat) (s : Bool) (e : Nat) : Q :=
  if s then ⟨n, 10^e⟩ else Q.nat (n*10^e)

end OAI.NumberTheory.Beal.Numerics
end
end

section
-- module Solutions.OAIQ852BL.Beal_Numerics_Exp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Elementary transcendental bounds for `beal_num`.

Compute exp from below by flooring a tangent, then repeatedly
squaring and flooring; this is simple and runs on natural number
primitives. For log we verify guesses using exp.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

open Real

namespace Q

/-- Fixed-point squaring. -/
def step (d n : Nat) : Nat := Nat.div (Nat.mul n n) d

/-- Iterates fixed-point squaring. -/
def sqs (d n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => step d (sqs d n k)

def floorScaled (a : Q) (d : Nat) : Nat := a.n.toNat * d / a.den

def tangent (a : Q) (k : Nat) : Q :=
  (a.mul (nat (2^k)).inv).add one

def expLower (a : Q) (k prec : Nat) : Q :=
  let d := prec+1
  ⟨sqs d ((a.tangent k).floorScaled d) k, d⟩

end Q

variable {a : I} {x : ℝ}

def I.exp (a : I) (k p : Nat) : I :=
  ⟨a.l.expLower k p, (a.u.neg.expLower k p).inv⟩

def I.expOK (a : I) (k p : Nat) : Bool :=
  Q.zero.lt (a.u.neg.expLower k p)

def I.logOK (a : I) (k p : Nat) (b : I) : Bool :=
  Q.zero.lt a.l &&
  Q.one.ble ((b.l.neg.expLower k p).mul a.l) &&
  a.u.ble (b.u.expLower k p)

def I.sqrtOK (a b : I) : Bool :=
  (b.l.pow 2).ble (Q.zero.max a.l) &&
  Q.zero.ble b.u && a.u.ble (b.u.pow 2)

end OAI.NumberTheory.Beal.Numerics
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_FifthBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Pair.Fifth

def phi {R : Type*} [CommRing R] (r : R) : R :=
  1 + r + r^2 + r^3 + r^4

/-- The conditions to test locally. The last field abstracts away the
number field itself; it can be tested in any ring with an appropriate root.
The parameter `d = 0` or `1` records divisibility of `x+y` by 5, the
parameter `u = 0,1,2` records the unit twist. -/
structure Conditions (x y b : ℤ) (d u : ℕ) : Prop where
  primitive : IsCoprime x y
  sum : x + y = 25^d * b^3
  twist : ∀ {R : Type} [CommRing R] (r : R), phi r = 0 →
    ∃ a : R, x + r*y = (r-1)^d * (1+r)^u * a^3

end OAI.NumberTheory.Beal.Pair.Fifth
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_Wheel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair.Wheel

def M := 7*9*13*19
def bias := M*4479
def width := 8235

/-- Other sieve moduli. -/
def sieves := [31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181]

def negInv (q : Nat) : Nat := q - ((M^(q-2)) % q)

/-- Shift to effect the addition of d, modulo q. -/
def shift (q d : Nat) : Nat := ((negInv q).mul d).mod q

structure Block where
  span : Nat
  read : Nat → Int
  mask : Nat → Nat

/-- Add a digit with choices in a list; concatenate shifted copies in
reverse-list order from low bits to high bits. -/
def combine (span q bits : Nat) : List Nat → Nat :=
  List.rec 0 fun d ds acc =>
    let s := (span.mul ds.length).add (shift q d)
    Nat.lor (bits.shiftLeft s) acc

def Block.extend (b : Block) (ds : List Nat) : Block where
  span := b.span * ds.length
  read idx :=
    b.read (idx % b.span) + ds.reverse[idx / b.span]?.getD 0
  mask q := combine b.span q (b.mask q) ds

end OAI.NumberTheory.Beal.Pair.Wheel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_Ranges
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

/-- Conjunction over start ≤ n < start + 2^depth. -/
def Split (test : Nat → Bool) : Nat → Nat → Prop :=
  Nat.rec
    (fun start => test start = true)
    (fun b next start => next start ∧ next (start + 2^b))

/-- Check `runRow z` if `z^k < limit`, in an arithmetic progression
of length 2^depth. Stop early once the upper bound kicks in. -/
def scan (runRow : Nat → Bool) (k limit stride : Nat) : Nat → Nat → Bool :=
  Nat.rec
    (fun z => limit.ble (z.pow k) || runRow z)
    (fun b next z =>
      limit.ble (z.pow k) ||
        (next z && next (z.add (stride * 2^b))))

/-- Check `runRow k z` for every positive z with z^k below the limit,
for all specified k. Use 2^depth batches. -/
def Batches (runRow : Nat → Nat → Bool) (ks : List Nat) (limit depth : Nat) : Prop :=
  Split
    (fun r => ks.all fun k =>
      -- Check global cutoff z < 2^15.
      limit.ble ((2^15)^k) && scan (runRow k) k limit (2^depth) 15 (r+1))
    depth 0

/-- Conjunction over a list. -/
def Each (l : List Nat) (f : Nat → Prop) : Prop :=
  List.rec True (fun n _ rest => f n ∧ rest) l

/-! ### Direct sieve tuning -/

/-- Sieve moduli chosen based on i. Can be empty if both spacings and
exponents are large and it's easy to test the remaining pairs individually. -/
def mods : Nat → List Nat
  | 3 => [63,13,19,31,37,43,61,67,73,79,97,103,109,127]
  | 4 => [80,17,41,73,89,97,113,137,193,233,241,257,281]
  | 5 => [11,25,31,41,61,71,101,131,151,181,191,211]
  | 7 => [29,43,49,71,113,127,197,211]
  | 11 => [23,67,89,199]
  | 13 => [53,79,131]
  | 17 => [103,137]
  | 19 => [191]
  | 23 => [47]
  | _ => []

def depth (i j : Nat) : Nat :=
  if j == 4 then 5
  else if j == 5 || (i == 3 && j == 7) then 4
  else 0

/-! ### Verification goals -/

/-- A list containing the required exponents in [lo,hi], all ≥4:
keep 4, 5, 7, then those not divisible by 2,3,5 or 7. -/
def exps (lo hi : Nat) : List Nat :=
  (List.range (hi+1)).filter fun e =>
    lo ≤ e && (e == 4 || e == 5 || e == 7 ||
      (e % 2 != 0 && e % 3 != 0 && e % 5 != 0 && e % 7 != 0))

end OAI.NumberTheory.Beal.Pair.Ranges
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_SieveProof
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair

/-- Normalized hypothetical solution in one row. -/
structure Point (i j Z : ℕ) (y : ℤ) : Prop where
  ne : y ≠ 0
  cop : Z.Coprime y.natAbs
  pow : ∃ x : ℕ, 0 < x ∧ ((Z : ℤ) - y^j).natAbs = x^i

/-! ## Bit operations -/

/-! ## Power-residue masks -/

variable {i j Z : ℕ} {y : ℤ}

/-- Just the power condition; useful also for sieving non-primitive solutions. -/
def HasPower (i j Z : ℕ) (y : ℤ) : Prop :=
  ∃ x : ℕ, ((Z : ℤ) - y^j).natAbs = x^i

/-! ## Sieve and exact tests -/

/-! ## Direct sieve -/

end OAI.NumberTheory.Beal.Pair
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_Rectangles
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair.Ranges

/-- Exclusion in a rectangle. Signed `y`, except nonnegative for j=4. -/
def Rect (i j k yLimit zLimit : ℕ) : Prop :=
  ∀ ⦃y : ℤ⦄ ⦃z : ℕ⦄, 0 < z → k ≠ 0 → (j = 4 → 0 ≤ y) →
    y.natAbs^j < yLimit → z^k < zLimit → ¬ Point i j (z^k) y

end OAI.NumberTheory.Beal.Pair.Ranges
end
end

section
-- module Solutions.OAIQ852BL.Beal_PowerPrice_Penalty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Real Finset
open scoped BigOperators

namespace OAI.NumberTheory.Beal.PowerPrice

def pen (r b : ℝ) (k : ℕ) : ℝ :=
  k * (max 0 (log k - log (b*r) - 1)) / (2*b)

@[simp] lemma pen_zero (r b : ℝ) : pen r b 0 = 0 := by
  simp [pen]

/-- Expectation envelope. -/
def G (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 / 2 * (log (p.2 + p.1) - log r - eulerMascheroniConstant) + r / 2

end OAI.NumberTheory.Beal.PowerPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PowerPrice_Trial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Gauss OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S : Type} {ι : S → Type} {A X B : Type} [Field A] [Field B]

abbrev Var (X : Type) (ι : S → Type) :=
  Sigma ι ⊕ S × Fin (Nat.card X)

/-- Extract signal variables. -/
def sig {C : Type} (z : Var X ι → C) (s : S) (i : ι s) :=
  z (.inl ⟨s, i⟩)

/-- Marker variable, replaced by 1 at index zero. -/
def mark {C : Type} [One C] (z : Var X ι → C) (s : S) (k : Fin (Nat.card X)) : C :=
  if k.val = 0 then 1 else z (.inr ⟨s, k⟩)

/-- Combine the two sets of weights. -/
def extend (X : Type) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) : Var X ι → ℝ :=
  Sum.elim (fun p => w p.1 p.2) (fun p => f p.1 p.2.val)

end OAI.NumberTheory.Beal.PowerPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PowerPrice_Torus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Real Finset
open scoped BigOperators RealInnerProductSpace

open Gauss

variable {K A X S : Type} {ι : S → Type} [Field K] [Field A]

/-- Weights of the marker variables in the initial trial. -/
@[expose] def charges (m : S → ℝ) (α b ε : ℝ) (s : S) (k : ℕ) :=
  ε * pen (m s * exp (-2*α)) b k

@[simp] lemma charges_zero (m : S → ℝ) (α b ε : ℝ) (s : S) :
    charges m α b ε s 0 = 0 := by simp [charges]

variable [∀ s, Fintype (ι s)]

/-- Weights in the initial rig. -/
@[expose] def wt (Q : ∀ s, ι s → ℝ) (b : ℝ) (s : S) (i : ι s) :=
  Q s i / b

/-- How the weight numerators shift with the torus radii. -/
@[expose] def shift (Q : ∀ s, ι s → ℝ) (κ α : ℝ) (ρ : ∀ s, ι s → ℝ)
    (s : S) (i : ι s) :=
  Q s i + κ * (α + ρ s i)

end OAI.NumberTheory.Beal.PowerPrice
end
end

section
-- module Solutions.OAIQ852BL.Beal_PowerPrice_Zoom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Gauss OAI.NumberTheory.Transcendence.Arith Finset Filter Topology
open scoped BigOperators

variable {K A S : Type} [Field K] [NumberField K] [Field A]
variable {e : K →+* A}
variable {ι : S → Type} [Fintype S] [∀ s, Fintype (ι s)]
variable {X : ℕ → Type}
  [∀ n, Nonempty (X n)]
variable (Q : ∀ s, ι s → ℝ)

section
variable [∀ n, Finite (X n)]

open Real

/-- The fee per unit. -/
def rate (α : ℝ) := α + (1-eulerMascheroniConstant)/2 + exp (-2*α)/2

/-- Penalty loss per unit. -/
def lossRate (α : ℝ) := α - eulerMascheroniConstant/2 + exp (-2*α)/2

end

end OAI.NumberTheory.Beal.PowerPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Laplace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Laplace transforms used for PNT

We transfer the integral formula on ℒ-series to log scale. Applied to constant
coefficients and von Mangoldt, this allows us to handle the zeta function and
its logarithmic derivative somewhat in parallel.
-/

section
noncomputable section

open MeasureTheory Complex Set Filter Asymptotics

namespace OAI.NumberTheory.Beal.PrimeEstimate

def lap (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 0, (f x : ℂ) * exp (-s*x)

structure Growth (f : ℝ → ℝ) (a C : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, 0 ≤ x → |f x| ≤ C * Real.exp (a*x)

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Right half-plane ingredients for the zero-free strip -/

section
noncomputable section

open Complex Filter ArithmeticFunction Chebyshev
open scoped ArithmeticFunction.Moebius

namespace OAI.NumberTheory.Beal.PrimeEstimate

variable {s : ℂ}

def A (x : ℝ) : ℝ := ⌊Real.exp x⌋₊

/-- Pole-canceled zeta function from the partial sums. -/
def F (s : ℂ) := s * (1 + (s-1) * lap (fun x => A x - Real.exp x) s)

def W (s : ℂ) := LSeries (fun n => (Λ n : ℂ)) s

def error (x : ℝ) := ψ (Real.exp x) - Real.exp x

/-- The important transform numerator. -/
def D (s : ℂ) := -1 - logDeriv F s

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Inversion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # smoothed Perron on log scale, via Fourier inversion -/

section
noncomputable section

open MeasureTheory FourierTransform Convolution Complex Filter Set
open scoped Real

namespace OAI.NumberTheory.Beal.PrimeEstimate

def kernel (s : ℂ) : ℂ := D s / s ^ 2

def integrand (x : ℝ) (s : ℂ) : ℂ := exp ((s-1)*x) * kernel s

def smooth (x : ℝ) : ℝ := ∫ t in 0..x, error t

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Strip
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Zero-free strip

Classical de la Vallée Poussin argument for the Riemann zeta function,
using the log derivative lower bound of `Disk`. We use a large parameter
`L` and explicit constants and get strip width `1/(10^9 * L)` up to height
`exp(10*L)` (and indeed a wider strip before estimating the log derivative).
-/

noncomputable section

open Complex Filter Metric

namespace OAI.NumberTheory.Beal.PrimeEstimate

structure Large (L : ℝ) : Prop where
  one : 1 ≤ L
  big : 10^24 * L^2 ≤ Real.exp L

@[expose] def width (L : ℝ) := 1 / (10^9 * L)
@[expose] def height (L : ℝ) := Real.exp (10*L)

end OAI.NumberTheory.Beal.PrimeEstimate
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prime number theorem estimates for Beal (partial summation and completion)

`OAI.NumberTheory.Beal.PrimeEstimate.result` supplies the estimates of `OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm`. We prove PNT for
rational primes, with classical de la Vallée Poussin error, by a variant of
the classical method.

Roadmap (`OAI/NumberTheory/Beal/PrimeEstimate`):
* `Laplace`, `Right`: zeta function machinery/bounds, especially the transform
  of `error x` (ψ error at exp x).
* `Disk`, `Strip`: local log derivative bounds by induction, and the zero-free
  strip.
* `Inversion`, `Contour`: bound `smooth` (primitive of error) via Fourier
  inversion and contour shift applied directly to the error. The transform is
  regular in particular at 1 as the error subtracts the expected main term.
  Choose the strip with log-height on the scale of √x, controlling both the
  tail and the shifted contour contributions.
* `Desmooth`: deduce bounds for ψ, then for θ (sum of log p).
* This file: deduce estimates on sums of (log p)/p over intervals (simplifying
  later approximations), and existence of primes in short intervals.
-/

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology

namespace OAI.NumberTheory.Beal.PrimeEstimate

abbrev P := Nat.Primes
def lp (p : P) := log p.val
def wt (p : P) := lp p / p.val

def step (p : P) : ℝ → ℝ :=
  (Ici (lp p)).indicator (fun t => lp p * exp (-t))

def δ (d t : ℝ) := exp (-d * √t)
def major (d t : ℝ) := δ d t * (d / (4 * √t))

end OAI.NumberTheory.Beal.PrimeEstimate
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterBasic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {a b h s t k : ℝ} {f g j : ℝ → ℝ}

def bend (h k : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun r => max h (f r - k / r)

def line (a b s : ℝ) : ℝ → ℝ :=
  bend a s (fun _ => b)

/-! ### Bose costs -/

class Spectrum (μ : Measure ℝ) : Prop where
  positive : ∀ᵐ r ∂μ, 0 < r
  tail (l : ℝ) : 0 < l → μ (Ici l) < ∞

variable (μ : Measure ℝ)

/-- Directed profile defect. -/
def cost (f g : ℝ → ℝ) : ℝ :=
  ∫ r, max (f r - g r) 0 ∂μ

@[simp] lemma cost_self (f : ℝ → ℝ) : cost μ f f = 0 := by simp [cost]

/-! ### Shape measure -/

/-! ### Pulls and scalars -/

end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterExpression
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}

def clip (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun r => max a (f r⁻¹)

end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open OAI.NumberTheory.Beal.LocalModel.G Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {a b h k s t : ℝ} {c : B} {f g : ℝ → ℝ}

namespace H

def transferred (k : ℝ) (f g : ℝ → ℝ) (r : ℝ) :=
  min (f r) (g r + k / r)

end H
open H

end OAI.NumberTheory.Beal.LocalModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductUnary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {a d : ℝ}
  {f : ℝ → ℝ}

def re (d : ℝ) (f : ℝ → ℝ) (r : ℝ) := f (d * r)

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductFrobenius
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H

open Profile ProbeCalculus G Filter MeasureTheory

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {a d : ℝ}
  {f : ℝ → ℝ}

/-! ### Truncation lifts -/

variable {m n : ℕ}

local instance instFactPrimeValNat : Fact (Nat.Prime p) := ⟨p.prop⟩

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductLocalize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {a : ℝ} {f : ℝ → ℝ}
variable {D : Type} [Finite D]

/-- Additive localization for binary products. -/
structure Demand where
  height : ℝ
  score : ℝ

/-- A demand is eligible at a radius if the target energy strictly
exceeds the affine energy. This includes the test at zero. -/
def Demand.eligible (d : Demand) (f : ℝ → ℝ) (r : ℝ) : Prop :=
  r * (d.height - f r) < d.score

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Saturation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.Saturation

open Profile ProbeCalculus G H Filter Set MeasureTheory
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {F : Type}
  [Finite F]
  {q : ℕ}

variable {l : F → B}

variable {k A D a b t : ℝ}
  {s : Set ℝ}

@[expose] def Cover (q : ℕ) (s : Set ℝ) (A : ℝ) : Prop :=
  ∀ r, A ≤ r → ∃ n : ℕ, r / (q : ℝ) ^ n ∈ s

end OAI.NumberTheory.Beal.LocalModel.Saturation
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Upper
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Internal ladder rounding lemmas for the rates tactic: signed upper bounds. -/

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

section

/-- A signed ladder rung, zero or positive infinity. -/
inductive U where
  | pos (i : ℤ)
  | zero
  | neg (i : ℤ)
  | any
  deriving BEq, Repr, Inhabited

namespace U

variable {x y : ℝ}

def le : U → U → Bool
  | any, any => true
  | any, _ => false
  | pos i, pos j => decide (i ≤ j)
  | pos _, any => true
  | pos _, _ => false
  | zero, neg _ => false
  | zero, _ => true
  | neg i, neg j => decide (j ≤ i)
  | neg _, _ => true

def max (u v : U) := if u.le v then v else u
def min (u v : U) := if u.le v then u else v

variable {u v : U}

def addMixed (i j : ℤ) : U :=
  if i < j then neg (j - 1) else if j < i then pos i else zero

def add : U → U → U
  | any, _ => any
  | zero, y => y
  | pos _, any => any
  | pos i, zero => pos i
  | pos i, pos j => pos (Max.max i j + 1)
  | pos i, neg j => addMixed i j
  | neg _, any => any
  | neg i, zero => neg i
  | neg i, pos j => addMixed j i
  | neg i, neg j => neg (Max.max i j)

/-- Reciprocal upper bound. -/
def inv (l u : U) : U :=
  match l with
  | neg i => pos (-i)
  | pos i =>
    match u with
    | neg _ => neg (-i)
    | zero => zero
    | _ => any
  | _ => if u.le zero then zero else any

end U
end

end OAI.NumberTheory.Beal.Rate.Ladder
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Pair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Internal interval arithmetic lemmas for the rates tactic. -/

section

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

/-- Lower and upper bounds, lower encoded by bounding the negative. -/
structure Box where
  l : U
  u : U
  deriving BEq, Repr, Inhabited

namespace Box

def any : Box := ⟨.any, .any⟩
def rung (i : ℤ) : Box := ⟨.neg i, .pos i⟩

def nn : Box := ⟨.zero, .any⟩

def inter (a b : Box) : Box := ⟨a.l.min b.l, a.u.min b.u⟩
def above (a : Box) : Box := ⟨a.l, .any⟩
def below (a : Box) : Box := ⟨.any, a.u⟩

def neg (a : Box) : Box := ⟨a.u, a.l⟩
def add (a b : Box) : Box := ⟨a.l.add b.l, a.u.add b.u⟩
def inv (a : Box) : Box :=
  ⟨U.inv a.u a.l, U.inv a.l a.u⟩

def max (a b : Box) : Box := ⟨a.l.min b.l, a.u.max b.u⟩
def abs (a : Box) : Box := (a.max a.neg).inter nn

end Box

end OAI.NumberTheory.Beal.Rate.Ladder
end
end

section
-- module Solutions.OAIQ852BL.Beal_Residue_Norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField Module

namespace OAI.NumberTheory.Beal.ModO

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι]

/-- Norm loss bound for an integral basis. -/
def repConstant (b : Basis ι ℤ (𝓞 K)) : ℝ :=
  ∑ σ : K →+* ℂ, ∑ i, ‖σ (b i)‖

end OAI.NumberTheory.Beal.ModO
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_SweepDefinitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open NumberField Real

/-- A residual length certificate. -/
structure Residual {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
    (B : Matrix A A (𝓞 K)) (h w : A → ℝ) (len : (K →+* ℂ) → A → ℝ) where
  /-- Specifies the earlier rows. -/
  rank : A → ℕ
  /-- Lower-triangular operations furnishing small residuals. -/
  lo : (K →+* ℂ) → Matrix A A ℂ
  diag : ∀ σ a, lo σ a a = 1
  tri : ∀ σ a b, lo σ a b ≠ 0 → a = b ∨ rank b < rank a ∧ h a ≤ h b
  nonneg : ∀ σ a, 0 ≤ len σ a
  norm_sq : ∀ σ a,
    ∑ b, ‖(lo σ * B.map (fun x => σ x)) a b‖ ^ 2 * exp (2 * w b) ≤ exp (2 * len σ a)

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_SweepRecover
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual

open NumberField
open scoped Matrix

variable {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
variable {B : Matrix A A (𝓞 K)} {h w : A → ℝ} {len : (K →+* ℂ) → A → ℝ}
variable (r : Residual B h w len)

/-- Residual value. -/
def value (a : A) (σ : K →+* ℂ) (y : A → 𝓞 K) : ℂ :=
  ∑ b, r.lo σ a b * σ ((B *ᵥ y) b)

/-- Integer sent at each embedding. -/
@[expose] def code (a : A) (σ : K →+* ℂ) (y : A → 𝓞 K) : ℤ :=
  ⌊(r.value a σ y).re + (r.value a σ y).im⌋

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Multiplexing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice

/-- A tap at a vertical site, without masks or cost adjustments. -/
structure BareTap (X : Type) where
  Y : Type
  f : X → Y
  h : ℝ

abbrev TapList (X : Type) := Multiset (BareTap X)

namespace TapList
variable {X Y : Type}

def ask (f : X → Y) (h : ℝ) : TapList X := {⟨Y, f, h⟩}

def scale (g : ℝ) : TapList X →+ TapList X :=
  Multiset.mapAddMonoidHom fun t => { t with h := g * t.h }

@[simp] theorem scale_ask (g : ℝ) (f : X → Y) (h : ℝ) :
    (ask f h).scale g = ask f (g*h) := by simp [ask, scale]

@[elab_as_elim]
theorem induct {P : TapList X → Prop} (t : TapList X)
    (zero : P 0)
    (ask : ∀ {Y : Type} (f : X → Y) (h : ℝ), P (ask f h))
    (add : ∀ s t, P s → P t → P (s+t)) : P t := by
  induction t using Multiset.induction_on with
  | empty => exact zero
  | cons b t ih =>
    rw [← Multiset.singleton_add]
    exact add _ _ (ask b.f b.h) ih

end TapList

end OAI.NumberTheory.Beal.WindowPrice
end
end
end


