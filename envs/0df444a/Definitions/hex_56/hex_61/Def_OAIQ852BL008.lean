-- Prove2me | Definitions.hex_56.hex_61.Def_OAIQ852BL008
-- name    : OAIQ852BL008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T01:56:39.052089+00:00
-- url     : https://prove2.me/theorems/566190ff-393b-5399-9883-ba05b537b744
-- title:
--   Definitions bundle OAIQ852BL008 of the split of OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math) at commit d8a83e9, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1220 declarations of OpenAI's Lean: 1040 definitions, 26 inductive types or structures, 7 instances and 147 theorems. The definitions and types are `OAI.NumberTheory.Beal.Cyclic.Bridge.Orbit`, `OAI.NumberTheory.Beal.Cyclic.Bridge.content`, `OAI.NumberTheory.Beal.Cyclic.Bridge.corr`, `OAI.NumberTheory.Beal.Cyclic.Bridge.depth`, `OAI.NumberTheory.Beal.Cyclic.Bridge.lp`, `OAI.NumberTheory.Beal.Cyclic.Bridge.payment`, `OAI.NumberTheory.Beal.Cyclic.Bridge.rebate`, `OAI.NumberTheory.Beal.Cyclic.Fiber.OK`, `OAI.NumberTheory.Beal.Cyclic.Fiber.Roots`, `OAI.NumberTheory.Beal.Cyclic.Shape.adjQuad`, `OAI.NumberTheory.Beal.Cyclic.Shape.geom`, `OAI.NumberTheory.Beal.Degree.energy`, `OAI.NumberTheory.Beal.Degree.total`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_1015`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_1019`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_102`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_1020`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_1021`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_1022`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_1023`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_1024`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_1025`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_1026`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_106`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_114`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_115`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_19`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_258`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_259`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_260`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_261`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_262`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_263`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_264`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_265`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_266`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_267`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_268`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_269`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_270` and 1026 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory, in whole or in part: `Beal_Bose_Regular`, `Beal_Bose_ResidueLabels`, `Beal_Calibration_SweepNoise`, `Beal_Cyclic_BridgeBounds`, `Beal_Cyclic_BridgeCyclicFrame`, `Beal_Cyclic_BridgeFrame`, `Beal_Cyclic_BridgeMetric`, `Beal_Cyclic_BridgeStability`, `Beal_Cyclic_FiberGlobal`, `Beal_Cyclic_LocalNearest`, `Beal_Degree_Determinant`, `Beal_Edwards_Klein`, `Beal_Eisenstein_Case334`, `Beal_Gauss_Extend`, `Beal_Gauss_Sign`, `Beal_Klein_Box`, `Beal_Klein_Conclude`, `Beal_Klein_GeometrySaturation`, `Beal_Klein_PhysicalBounds`, `Beal_Klein_PhysicalCovariance`, `Transcendence_Tensor_Diagonal_Clip`, `Transcendence_Tensor_Diagonal_DSL`, `Transcendence_Tensor_Diagonal_Disk`, `Transcendence_Tensor_Diagonal_DiskBasic`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_DiskSpec`, `Transcendence_Tensor_Diagonal_HostPacket`, `Transcendence_Tensor_Diagonal_Map`, `Transcendence_Tensor_Diagonal_PatchCrossing`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchNetwork`, `Transcendence_Tensor_Diagonal_PatchPolygon`, `Transcendence_Tensor_Diagonal_PatchUncross`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_SeparatorBlock`, `Transcendence_Tensor_Diagonal_SeparatorConstruction`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SeparatorTree`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Price_Basic`, `Transcendence_Tensor_Robust_Routes`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Separation`, `Transcendence_Tensor_WireGeometry_Comparison`, `Transcendence_Tensor_WireGeometry_Crossing`, `Transcendence_Tensor_WireGeometry_Defs`, `Transcendence_Tensor_WireGeometry_Kirsz`, `Transcendence_Tensor_WireGeometry_Realize`.
--
--   **Imports.** It imports the bundles `OAIQ852BL000`, `OAIQ852BL001`, `OAIQ852BL002`, `OAIQ852BL003` and `OAIQ852BL004` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ852BL010`, `OAIQ852BL011` and `OAIQ852BL012`; the statements `OAI_NumberTheory_Beal_Klein_Phys_tensor_k`, `OAI.NumberTheory.Beal.Klein.Phys.tensor_k_q852`, `OAI_NumberTheory_Beal_Klein_Phys_tensor_w`, `OAI.NumberTheory.Beal.Klein.Phys.tensor_w_q852`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_CompressionImpliesPhaseA_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep_q852`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_PatchImpliesCompression_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.posting_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep_q852`, `OAI_NumberTheory_Transcendence_Tensor_WireGeometry_MetricResults_assemblyStep` and `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep_q852`; the proofs of `OAI_NumberTheory_Beal_Cyclic_rationalBounds`, `OAI.NumberTheory.Beal.Cyclic.rationalBounds_q852`, `OAI_NumberTheory_Beal_Degree_segreTheory_q852`, `OAI.NumberTheory.Beal.Edwards.Good.almost_q852`, `OAI_NumberTheory_Beal_Edwards_Good_center`, `OAI_NumberTheory_Beal_Edwards_Good_center_q852`, `OAI.NumberTheory.Beal.Edwards.Good.flip_q852`, `OAI.NumberTheory.Beal.Edwards.Good.last_q852`, `OAI_NumberTheory_Beal_Edwards_Good_obstruct`, `OAI_NumberTheory_Beal_Edwards_Good_obstruct_q852`, `OAI.NumberTheory.Beal.Edwards.ShortPair.boundB_q852`, `OAI.NumberTheory.Beal.Edwards.ShortPair.boundC_q852`, `OAI.NumberTheory.Beal.Edwards.ShortPair.box_q852`, `OAI_NumberTheory_Beal_Edwards_exclude345`, `OAI.NumberTheory.Beal.Edwards.exclude345_q852`, `OAI_NumberTheory_Beal_Edwards_exists_good`, `OAI.NumberTheory.Beal.Edwards.exists_good_q852`, `OAI_NumberTheory_Beal_Edwards_recoverY`, `OAI.NumberTheory.Beal.Edwards.recoverY_q852`, `OAI_NumberTheory_Beal_Edwards_recoverZ`, `OAI.NumberTheory.Beal.Edwards.recoverZ_q852`, `OAI_NumberTheory_Beal_Edwards_scale_polar`, `OAI.NumberTheory.Beal.Edwards.shear_polar_q852`, `OAI_NumberTheory_Beal_Klein_Pack_E_equal`, `OAI_NumberTheory_Beal_Klein_Phys_changeModel`, `OAI.NumberTheory.Beal.Klein.Phys.changeModel_q852`, `OAI_NumberTheory_Beal_Klein_Phys_eval_model`, `OAI_NumberTheory_Beal_Klein_Phys_frameQ`, `OAI_NumberTheory_Beal_Klein_Phys_mainVol`, `OAI_NumberTheory_Beal_Klein_Phys_tensor_k`, `OAI_NumberTheory_Beal_Klein_Phys_tensor_w`, `OAI_NumberTheory_Beal_Klein_finite347`, `OAI.NumberTheory.Beal.Klein.physicalTheory_q852`, `OAI_NumberTheory_Beal_Mordell_Check_sound`, `OAI_NumberTheory_Beal_Mordell_exclusion`, `OAI_NumberTheory_Beal_Mordell_piece10`, `OAI_NumberTheory_Beal_Mordell_piece100`, `OAI_NumberTheory_Beal_Mordell_piece101`, `OAI_NumberTheory_Beal_Mordell_piece102`, `OAI_NumberTheory_Beal_Mordell_piece103`, `OAI_NumberTheory_Beal_Mordell_piece104`, `OAI_NumberTheory_Beal_Mordell_piece105`, `OAI_NumberTheory_Beal_Mordell_piece106`, `OAI_NumberTheory_Beal_Mordell_piece107`, `OAI_NumberTheory_Beal_Mordell_piece108`, `OAI_NumberTheory_Beal_Mordell_piece109`, `OAI_NumberTheory_Beal_Mordell_piece11`, `OAI_NumberTheory_Beal_Mordell_piece110`, `OAI_NumberTheory_Beal_Mordell_piece111`, `OAI_NumberTheory_Beal_Mordell_piece112`, `OAI_NumberTheory_Beal_Mordell_piece113`, `OAI_NumberTheory_Beal_Mordell_piece114`, `OAI_NumberTheory_Beal_Mordell_piece115`, `OAI_NumberTheory_Beal_Mordell_piece116`, `OAI_NumberTheory_Beal_Mordell_piece117`, `OAI_NumberTheory_Beal_Mordell_piece118`, `OAI_NumberTheory_Beal_Mordell_piece119`, `OAI_NumberTheory_Beal_Mordell_piece12`, `OAI_NumberTheory_Beal_Mordell_piece120`, `OAI_NumberTheory_Beal_Mordell_piece121`, `OAI_NumberTheory_Beal_Mordell_piece122`, `OAI_NumberTheory_Beal_Mordell_piece123`, `OAI_NumberTheory_Beal_Mordell_piece124`, `OAI_NumberTheory_Beal_Mordell_piece125`, `OAI_NumberTheory_Beal_Mordell_piece126`, `OAI_NumberTheory_Beal_Mordell_piece127`, `OAI_NumberTheory_Beal_Mordell_piece128`, `OAI_NumberTheory_Beal_Mordell_piece129`, `OAI_NumberTheory_Beal_Mordell_piece13`, `OAI_NumberTheory_Beal_Mordell_piece130`, `OAI_NumberTheory_Beal_Mordell_piece131`, `OAI_NumberTheory_Beal_Mordell_piece132`, `OAI_NumberTheory_Beal_Mordell_piece133`, `OAI_NumberTheory_Beal_Mordell_piece134`, `OAI_NumberTheory_Beal_Mordell_piece135`, `OAI_NumberTheory_Beal_Mordell_piece136`, `OAI_NumberTheory_Beal_Mordell_piece137`, `OAI_NumberTheory_Beal_Mordell_piece138`, `OAI_NumberTheory_Beal_Mordell_piece139`, `OAI_NumberTheory_Beal_Mordell_piece14`, `OAI_NumberTheory_Beal_Mordell_piece140`, `OAI_NumberTheory_Beal_Mordell_piece141`, `OAI_NumberTheory_Beal_Mordell_piece142`, `OAI_NumberTheory_Beal_Mordell_piece143`, `OAI_NumberTheory_Beal_Mordell_piece144`, `OAI_NumberTheory_Beal_Mordell_piece145`, `OAI_NumberTheory_Beal_Mordell_piece146`, `OAI_NumberTheory_Beal_Mordell_piece147`, `OAI_NumberTheory_Beal_Mordell_piece148`, `OAI_NumberTheory_Beal_Mordell_piece149`, `OAI_NumberTheory_Beal_Mordell_piece15`, `OAI_NumberTheory_Beal_Mordell_piece150`, `OAI_NumberTheory_Beal_Mordell_piece151`, `OAI_NumberTheory_Beal_Mordell_piece152`, `OAI_NumberTheory_Beal_Mordell_piece153`, `OAI_NumberTheory_Beal_Mordell_piece154`, `OAI_NumberTheory_Beal_Mordell_piece155`, `OAI_NumberTheory_Beal_Mordell_piece156`, `OAI_NumberTheory_Beal_Mordell_piece157`, `OAI_NumberTheory_Beal_Mordell_piece158`, `OAI_NumberTheory_Beal_Mordell_piece159`, `OAI_NumberTheory_Beal_Mordell_piece160`, `OAI_NumberTheory_Beal_Mordell_piece161`, `OAI_NumberTheory_Beal_Mordell_piece162`, `OAI_NumberTheory_Beal_Mordell_piece163`, `OAI_NumberTheory_Beal_Mordell_piece164`, `OAI_NumberTheory_Beal_Mordell_piece165`, `OAI_NumberTheory_Beal_Mordell_piece167`, `OAI_NumberTheory_Beal_Mordell_piece168`, `OAI_NumberTheory_Beal_Mordell_piece169`, `OAI_NumberTheory_Beal_Mordell_piece17`, `OAI_NumberTheory_Beal_Mordell_piece170`, `OAI_NumberTheory_Beal_Mordell_piece171`, `OAI_NumberTheory_Beal_Mordell_piece172`, `OAI_NumberTheory_Beal_Mordell_piece173`, `OAI_NumberTheory_Beal_Mordell_piece174`, `OAI_NumberTheory_Beal_Mordell_piece175`, `OAI_NumberTheory_Beal_Mordell_piece176`, `OAI_NumberTheory_Beal_Mordell_piece177`, `OAI_NumberTheory_Beal_Mordell_piece178`, `OAI_NumberTheory_Beal_Mordell_piece179`, `OAI_NumberTheory_Beal_Mordell_piece180`, `OAI_NumberTheory_Beal_Mordell_piece181`, `OAI_NumberTheory_Beal_Mordell_piece182`, `OAI_NumberTheory_Beal_Mordell_piece183`, `OAI_NumberTheory_Beal_Mordell_piece184`, `OAI_NumberTheory_Beal_Mordell_piece185`, `OAI_NumberTheory_Beal_Mordell_piece186`, `OAI_NumberTheory_Beal_Mordell_piece187`, `OAI_NumberTheory_Beal_Mordell_piece188`, `OAI_NumberTheory_Beal_Mordell_piece189`, `OAI_NumberTheory_Beal_Mordell_piece19`, `OAI_NumberTheory_Beal_Mordell_piece190`, `OAI_NumberTheory_Beal_Mordell_piece191`, `OAI_NumberTheory_Beal_Mordell_piece192`, `OAI_NumberTheory_Beal_Mordell_piece193`, `OAI_NumberTheory_Beal_Mordell_piece194`, `OAI_NumberTheory_Beal_Mordell_piece195`, `OAI_NumberTheory_Beal_Mordell_piece196`, `OAI_NumberTheory_Beal_Mordell_piece197`, `OAI_NumberTheory_Beal_Mordell_piece198`, `OAI_NumberTheory_Beal_Mordell_piece199`, `OAI_NumberTheory_Beal_Mordell_piece200`, `OAI_NumberTheory_Beal_Mordell_piece201`, `OAI_NumberTheory_Beal_Mordell_piece202`, `OAI_NumberTheory_Beal_Mordell_piece203`, `OAI_NumberTheory_Beal_Mordell_piece204`, `OAI_NumberTheory_Beal_Mordell_piece205`, `OAI_NumberTheory_Beal_Mordell_piece206`, `OAI_NumberTheory_Beal_Mordell_piece207`, `OAI_NumberTheory_Beal_Mordell_piece208`, `OAI_NumberTheory_Beal_Mordell_piece209`, `OAI_NumberTheory_Beal_Mordell_piece210`, `OAI_NumberTheory_Beal_Mordell_piece211`, `OAI_NumberTheory_Beal_Mordell_piece212`, `OAI_NumberTheory_Beal_Mordell_piece213`, `OAI_NumberTheory_Beal_Mordell_piece214`, `OAI_NumberTheory_Beal_Mordell_piece215`, `OAI_NumberTheory_Beal_Mordell_piece216`, `OAI_NumberTheory_Beal_Mordell_piece217`, `OAI_NumberTheory_Beal_Mordell_piece218`, `OAI_NumberTheory_Beal_Mordell_piece219`, `OAI_NumberTheory_Beal_Mordell_piece220`, `OAI_NumberTheory_Beal_Mordell_piece221`, `OAI_NumberTheory_Beal_Mordell_piece222`, `OAI_NumberTheory_Beal_Mordell_piece223`, `OAI_NumberTheory_Beal_Mordell_piece224`, `OAI_NumberTheory_Beal_Mordell_piece225`, `OAI_NumberTheory_Beal_Mordell_piece226`, `OAI_NumberTheory_Beal_Mordell_piece227`, `OAI_NumberTheory_Beal_Mordell_piece228`, `OAI_NumberTheory_Beal_Mordell_piece229`, `OAI_NumberTheory_Beal_Mordell_piece230`, `OAI_NumberTheory_Beal_Mordell_piece231`, `OAI_NumberTheory_Beal_Mordell_piece232`, `OAI_NumberTheory_Beal_Mordell_piece233`, `OAI_NumberTheory_Beal_Mordell_piece234`, `OAI_NumberTheory_Beal_Mordell_piece235`, `OAI_NumberTheory_Beal_Mordell_piece236`, `OAI_NumberTheory_Beal_Mordell_piece237`, `OAI_NumberTheory_Beal_Mordell_piece238`, `OAI_NumberTheory_Beal_Mordell_piece239`, `OAI_NumberTheory_Beal_Mordell_piece240`, `OAI_NumberTheory_Beal_Mordell_piece241`, `OAI_NumberTheory_Beal_Mordell_piece242`, `OAI_NumberTheory_Beal_Mordell_piece243`, `OAI_NumberTheory_Beal_Mordell_piece244`, `OAI_NumberTheory_Beal_Mordell_piece245`, `OAI_NumberTheory_Beal_Mordell_piece246`, `OAI_NumberTheory_Beal_Mordell_piece247`, `OAI_NumberTheory_Beal_Mordell_piece248`, `OAI_NumberTheory_Beal_Mordell_piece249`, `OAI_NumberTheory_Beal_Mordell_piece250`, `OAI_NumberTheory_Beal_Mordell_piece251`, `OAI_NumberTheory_Beal_Mordell_piece252`, `OAI_NumberTheory_Beal_Mordell_piece253`, `OAI_NumberTheory_Beal_Mordell_piece254`, `OAI_NumberTheory_Beal_Mordell_piece255`, `OAI_NumberTheory_Beal_Mordell_piece256`, `OAI_NumberTheory_Beal_Mordell_piece257`, `OAI_NumberTheory_Beal_Mordell_piece258`, `OAI_NumberTheory_Beal_Mordell_piece259`, `OAI_NumberTheory_Beal_Mordell_piece260`, `OAI_NumberTheory_Beal_Mordell_piece261`, `OAI_NumberTheory_Beal_Mordell_piece262`, `OAI_NumberTheory_Beal_Mordell_piece263`, `OAI_NumberTheory_Beal_Mordell_piece264`, `OAI_NumberTheory_Beal_Mordell_piece265`, `OAI_NumberTheory_Beal_Mordell_piece266`, `OAI_NumberTheory_Beal_Mordell_piece267`, `OAI_NumberTheory_Beal_Mordell_piece268`, `OAI_NumberTheory_Beal_Mordell_piece269`, `OAI_NumberTheory_Beal_Mordell_piece270`, `OAI_NumberTheory_Beal_Mordell_piece271`, `OAI_NumberTheory_Beal_Mordell_piece272`, `OAI_NumberTheory_Beal_Mordell_piece273`, `OAI_NumberTheory_Beal_Mordell_piece275`, `OAI_NumberTheory_Beal_Mordell_piece276`, `OAI_NumberTheory_Beal_Mordell_piece277`, `OAI_NumberTheory_Beal_Mordell_piece279`, `OAI_NumberTheory_Beal_Mordell_piece280`, `OAI_NumberTheory_Beal_Mordell_piece281`, `OAI_NumberTheory_Beal_Mordell_piece283`, `OAI_NumberTheory_Beal_Mordell_piece284`, `OAI_NumberTheory_Beal_Mordell_piece285`, `OAI_NumberTheory_Beal_Mordell_piece286`, `OAI_NumberTheory_Beal_Mordell_piece287`, `OAI_NumberTheory_Beal_Mordell_piece288`, `OAI_NumberTheory_Beal_Mordell_piece289`, `OAI_NumberTheory_Beal_Mordell_piece290`, `OAI_NumberTheory_Beal_Mordell_piece291`, `OAI_NumberTheory_Beal_Mordell_piece292`, `OAI_NumberTheory_Beal_Mordell_piece294`, `OAI_NumberTheory_Beal_Mordell_piece295`, `OAI_NumberTheory_Beal_Mordell_piece296`, `OAI_NumberTheory_Beal_Mordell_piece297`, `OAI_NumberTheory_Beal_Mordell_piece298`, `OAI_NumberTheory_Beal_Mordell_piece299`, `OAI_NumberTheory_Beal_Mordell_piece300`, `OAI_NumberTheory_Beal_Mordell_piece301`, `OAI_NumberTheory_Beal_Mordell_piece303`, `OAI_NumberTheory_Beal_Mordell_piece304`, `OAI_NumberTheory_Beal_Mordell_piece305`, `OAI_NumberTheory_Beal_Mordell_piece306`, `OAI_NumberTheory_Beal_Mordell_piece307`, `OAI_NumberTheory_Beal_Mordell_piece313`, `OAI_NumberTheory_Beal_Mordell_piece314`, `OAI_NumberTheory_Beal_Mordell_piece315`, `OAI_NumberTheory_Beal_Mordell_piece316`, `OAI_NumberTheory_Beal_Mordell_piece317`, `OAI_NumberTheory_Beal_Mordell_piece318`, `OAI_NumberTheory_Beal_Mordell_piece319`, `OAI_NumberTheory_Beal_Mordell_piece320`, `OAI_NumberTheory_Beal_Mordell_piece321`, `OAI_NumberTheory_Beal_Mordell_piece323`, `OAI_NumberTheory_Beal_Mordell_piece324`, `OAI_NumberTheory_Beal_Mordell_piece325`, `OAI_NumberTheory_Beal_Mordell_piece326`, `OAI_NumberTheory_Beal_Mordell_piece327`, `OAI_NumberTheory_Beal_Mordell_piece328`, `OAI_NumberTheory_Beal_Mordell_piece329`, `OAI_NumberTheory_Beal_Mordell_piece330`, `OAI_NumberTheory_Beal_Mordell_piece331`, `OAI_NumberTheory_Beal_Mordell_piece332`, `OAI_NumberTheory_Beal_Mordell_piece333`, `OAI_NumberTheory_Beal_Mordell_piece334`, `OAI_NumberTheory_Beal_Mordell_piece335`, `OAI_NumberTheory_Beal_Mordell_piece336`, `OAI_NumberTheory_Beal_Mordell_piece337`, `OAI_NumberTheory_Beal_Mordell_piece338`, `OAI_NumberTheory_Beal_Mordell_piece339`, `OAI_NumberTheory_Beal_Mordell_piece340`, `OAI_NumberTheory_Beal_Mordell_piece341`, `OAI_NumberTheory_Beal_Mordell_piece342`, `OAI_NumberTheory_Beal_Mordell_piece343`, `OAI_NumberTheory_Beal_Mordell_piece344`, `OAI_NumberTheory_Beal_Mordell_piece345`, `OAI_NumberTheory_Beal_Mordell_piece346`, `OAI_NumberTheory_Beal_Mordell_piece347`, `OAI_NumberTheory_Beal_Mordell_piece348`, `OAI_NumberTheory_Beal_Mordell_piece349`, `OAI_NumberTheory_Beal_Mordell_piece350`, `OAI_NumberTheory_Beal_Mordell_piece351`, `OAI_NumberTheory_Beal_Mordell_piece352`, `OAI_NumberTheory_Beal_Mordell_piece353`, `OAI_NumberTheory_Beal_Mordell_piece354`, `OAI_NumberTheory_Beal_Mordell_piece355`, `OAI_NumberTheory_Beal_Mordell_piece356`, `OAI_NumberTheory_Beal_Mordell_piece357`, `OAI_NumberTheory_Beal_Mordell_piece358`, `OAI_NumberTheory_Beal_Mordell_piece359`, `OAI_NumberTheory_Beal_Mordell_piece360`, `OAI_NumberTheory_Beal_Mordell_piece361`, `OAI_NumberTheory_Beal_Mordell_piece362`, `OAI_NumberTheory_Beal_Mordell_piece363`, `OAI_NumberTheory_Beal_Mordell_piece364`, `OAI_NumberTheory_Beal_Mordell_piece365`, `OAI_NumberTheory_Beal_Mordell_piece366`, `OAI_NumberTheory_Beal_Mordell_piece367`, `OAI_NumberTheory_Beal_Mordell_piece368`, `OAI_NumberTheory_Beal_Mordell_piece369`, `OAI_NumberTheory_Beal_Mordell_piece370`, `OAI_NumberTheory_Beal_Mordell_piece371`, `OAI_NumberTheory_Beal_Mordell_piece373`, `OAI_NumberTheory_Beal_Mordell_piece374`, `OAI_NumberTheory_Beal_Mordell_piece375`, `OAI_NumberTheory_Beal_Mordell_piece376`, `OAI_NumberTheory_Beal_Mordell_piece377`, `OAI_NumberTheory_Beal_Mordell_piece378`, `OAI_NumberTheory_Beal_Mordell_piece379`, `OAI_NumberTheory_Beal_Mordell_piece380`, `OAI_NumberTheory_Beal_Mordell_piece381`, `OAI_NumberTheory_Beal_Mordell_piece382`, `OAI_NumberTheory_Beal_Mordell_piece383`, `OAI_NumberTheory_Beal_Mordell_piece384`, `OAI_NumberTheory_Beal_Mordell_piece385`, `OAI_NumberTheory_Beal_Mordell_piece386`, `OAI_NumberTheory_Beal_Mordell_piece387`, `OAI_NumberTheory_Beal_Mordell_piece388`, `OAI_NumberTheory_Beal_Mordell_piece389`, `OAI_NumberTheory_Beal_Mordell_piece390`, `OAI_NumberTheory_Beal_Mordell_piece391`, `OAI_NumberTheory_Beal_Mordell_piece392`, `OAI_NumberTheory_Beal_Mordell_piece393`, `OAI_NumberTheory_Beal_Mordell_piece394`, `OAI_NumberTheory_Beal_Mordell_piece395`, `OAI_NumberTheory_Beal_Mordell_piece396`, `OAI_NumberTheory_Beal_Mordell_piece397`, `OAI_NumberTheory_Beal_Mordell_piece398`, `OAI_NumberTheory_Beal_Mordell_piece399`, `OAI_NumberTheory_Beal_Mordell_piece400`, `OAI_NumberTheory_Beal_Mordell_piece401`, `OAI_NumberTheory_Beal_Mordell_piece402`, `OAI_NumberTheory_Beal_Mordell_piece403`, `OAI_NumberTheory_Beal_Mordell_piece404`, `OAI_NumberTheory_Beal_Mordell_piece405`, `OAI_NumberTheory_Beal_Mordell_piece406`, `OAI_NumberTheory_Beal_Mordell_piece407`, `OAI_NumberTheory_Beal_Mordell_piece408`, `OAI_NumberTheory_Beal_Mordell_piece409`, `OAI_NumberTheory_Beal_Mordell_piece410`, `OAI_NumberTheory_Beal_Mordell_piece411`, `OAI_NumberTheory_Beal_Mordell_piece412`, `OAI_NumberTheory_Beal_Mordell_piece413`, `OAI_NumberTheory_Beal_Mordell_piece414`, `OAI_NumberTheory_Beal_Mordell_piece415`, `OAI_NumberTheory_Beal_Mordell_piece416`, `OAI_NumberTheory_Beal_Mordell_piece417`, `OAI_NumberTheory_Beal_Mordell_piece418`, `OAI_NumberTheory_Beal_Mordell_piece419`, `OAI_NumberTheory_Beal_Mordell_piece420`, `OAI_NumberTheory_Beal_Mordell_piece421`, `OAI_NumberTheory_Beal_Mordell_piece422`, `OAI_NumberTheory_Beal_Mordell_piece423`, `OAI_NumberTheory_Beal_Mordell_piece424`, `OAI_NumberTheory_Beal_Mordell_piece425`, `OAI_NumberTheory_Beal_Mordell_piece426`, `OAI_NumberTheory_Beal_Mordell_piece427`, `OAI_NumberTheory_Beal_Mordell_piece428`, `OAI_NumberTheory_Beal_Mordell_piece429`, `OAI_NumberTheory_Beal_Mordell_piece430`, `OAI_NumberTheory_Beal_Mordell_piece431`, `OAI_NumberTheory_Beal_Mordell_piece432`, `OAI_NumberTheory_Beal_Mordell_piece433`, `OAI_NumberTheory_Beal_Mordell_piece434`, `OAI_NumberTheory_Beal_Mordell_piece435`, `OAI_NumberTheory_Beal_Mordell_piece436`, `OAI_NumberTheory_Beal_Mordell_piece437`, `OAI_NumberTheory_Beal_Mordell_piece438`, `OAI_NumberTheory_Beal_Mordell_piece439`, `OAI_NumberTheory_Beal_Mordell_piece440`, `OAI_NumberTheory_Beal_Mordell_piece441`, `OAI_NumberTheory_Beal_Mordell_piece442`, `OAI_NumberTheory_Beal_Mordell_piece443`, `OAI_NumberTheory_Beal_Mordell_piece444`, `OAI_NumberTheory_Beal_Mordell_piece445`, `OAI_NumberTheory_Beal_Mordell_piece446`, `OAI_NumberTheory_Beal_Mordell_piece447`, `OAI_NumberTheory_Beal_Mordell_piece448`, `OAI_NumberTheory_Beal_Mordell_piece449`, `OAI_NumberTheory_Beal_Mordell_piece450`, `OAI_NumberTheory_Beal_Mordell_piece451`, `OAI_NumberTheory_Beal_Mordell_piece452`, `OAI_NumberTheory_Beal_Mordell_piece453`, `OAI_NumberTheory_Beal_Mordell_piece454`, `OAI_NumberTheory_Beal_Mordell_piece455`, `OAI_NumberTheory_Beal_Mordell_piece456`, `OAI_NumberTheory_Beal_Mordell_piece457`, `OAI_NumberTheory_Beal_Mordell_piece458`, `OAI_NumberTheory_Beal_Mordell_piece459`, `OAI_NumberTheory_Beal_Mordell_piece460`, `OAI_NumberTheory_Beal_Mordell_piece461`, `OAI_NumberTheory_Beal_Mordell_piece462`, `OAI_NumberTheory_Beal_Mordell_piece463`, `OAI_NumberTheory_Beal_Mordell_piece464`, `OAI_NumberTheory_Beal_Mordell_piece465`, `OAI_NumberTheory_Beal_Mordell_piece466`, `OAI_NumberTheory_Beal_Mordell_piece467`, `OAI_NumberTheory_Beal_Mordell_piece468`, `OAI_NumberTheory_Beal_Mordell_piece469`, `OAI_NumberTheory_Beal_Mordell_piece470`, `OAI_NumberTheory_Beal_Mordell_piece471`, `OAI_NumberTheory_Beal_Mordell_piece472`, `OAI_NumberTheory_Beal_Mordell_piece473`, `OAI_NumberTheory_Beal_Mordell_piece474`, `OAI_NumberTheory_Beal_Mordell_piece475`, `OAI_NumberTheory_Beal_Mordell_piece476`, `OAI_NumberTheory_Beal_Mordell_piece477`, `OAI_NumberTheory_Beal_Mordell_piece478`, `OAI_NumberTheory_Beal_Mordell_piece479`, `OAI_NumberTheory_Beal_Mordell_piece480`, `OAI_NumberTheory_Beal_Mordell_piece481`, `OAI_NumberTheory_Beal_Mordell_piece482`, `OAI_NumberTheory_Beal_Mordell_piece483`, `OAI_NumberTheory_Beal_Mordell_piece485`, `OAI_NumberTheory_Beal_Mordell_piece486`, `OAI_NumberTheory_Beal_Mordell_piece487`, `OAI_NumberTheory_Beal_Mordell_piece488`, `OAI_NumberTheory_Beal_Mordell_piece489`, `OAI_NumberTheory_Beal_Mordell_piece490`, `OAI_NumberTheory_Beal_Mordell_piece491`, `OAI_NumberTheory_Beal_Mordell_piece492`, `OAI_NumberTheory_Beal_Mordell_piece493`, `OAI_NumberTheory_Beal_Mordell_piece494`, `OAI_NumberTheory_Beal_Mordell_piece495`, `OAI_NumberTheory_Beal_Mordell_piece496`, `OAI_NumberTheory_Beal_Mordell_piece497`, `OAI_NumberTheory_Beal_Mordell_piece498`, `OAI_NumberTheory_Beal_Mordell_piece499`, `OAI_NumberTheory_Beal_Mordell_piece500`, `OAI_NumberTheory_Beal_Mordell_piece501`, `OAI_NumberTheory_Beal_Mordell_piece502`, `OAI_NumberTheory_Beal_Mordell_piece503`, `OAI_NumberTheory_Beal_Mordell_piece504`, `OAI_NumberTheory_Beal_Mordell_piece505`, `OAI_NumberTheory_Beal_Mordell_piece506`, `OAI_NumberTheory_Beal_Mordell_piece507`, `OAI_NumberTheory_Beal_Mordell_piece508`, `OAI_NumberTheory_Beal_Mordell_piece509`, `OAI_NumberTheory_Beal_Mordell_piece510`, `OAI_NumberTheory_Beal_Mordell_piece511`, `OAI_NumberTheory_Beal_Mordell_piece512`, `OAI_NumberTheory_Beal_Mordell_piece513`, `OAI_NumberTheory_Beal_Mordell_piece514`, `OAI_NumberTheory_Beal_Mordell_piece517`, `OAI_NumberTheory_Beal_Mordell_piece518`, `OAI_NumberTheory_Beal_Mordell_piece519`, `OAI_NumberTheory_Beal_Mordell_piece520`, `OAI_NumberTheory_Beal_Mordell_piece521`, `OAI_NumberTheory_Beal_Mordell_piece522`, `OAI_NumberTheory_Beal_Mordell_piece523`, `OAI_NumberTheory_Beal_Mordell_piece524`, `OAI_NumberTheory_Beal_Mordell_piece525`, `OAI_NumberTheory_Beal_Mordell_piece526`, `OAI_NumberTheory_Beal_Mordell_piece527`, `OAI_NumberTheory_Beal_Mordell_piece528`, `OAI_NumberTheory_Beal_Mordell_piece529`, `OAI_NumberTheory_Beal_Mordell_piece530`, `OAI_NumberTheory_Beal_Mordell_piece531`, `OAI_NumberTheory_Beal_Mordell_piece532`, `OAI_NumberTheory_Beal_Mordell_piece533`, `OAI_NumberTheory_Beal_Mordell_piece534`, `OAI_NumberTheory_Beal_Mordell_piece535`, `OAI_NumberTheory_Beal_Mordell_piece536`, `OAI_NumberTheory_Beal_Mordell_piece537`, `OAI_NumberTheory_Beal_Mordell_piece538`, `OAI_NumberTheory_Beal_Mordell_piece539`, `OAI_NumberTheory_Beal_Mordell_piece54`, `OAI_NumberTheory_Beal_Mordell_piece540`, `OAI_NumberTheory_Beal_Mordell_piece541`, `OAI_NumberTheory_Beal_Mordell_piece542`, `OAI_NumberTheory_Beal_Mordell_piece543`, `OAI_NumberTheory_Beal_Mordell_piece544`, `OAI_NumberTheory_Beal_Mordell_piece545`, `OAI_NumberTheory_Beal_Mordell_piece546`, `OAI_NumberTheory_Beal_Mordell_piece547`, `OAI_NumberTheory_Beal_Mordell_piece548`, `OAI_NumberTheory_Beal_Mordell_piece549`, `OAI_NumberTheory_Beal_Mordell_piece550`, `OAI_NumberTheory_Beal_Mordell_piece551`, `OAI_NumberTheory_Beal_Mordell_piece552`, `OAI_NumberTheory_Beal_Mordell_piece553`, `OAI_NumberTheory_Beal_Mordell_piece554`, `OAI_NumberTheory_Beal_Mordell_piece555`, `OAI_NumberTheory_Beal_Mordell_piece556`, `OAI_NumberTheory_Beal_Mordell_piece557`, `OAI_NumberTheory_Beal_Mordell_piece558`, `OAI_NumberTheory_Beal_Mordell_piece559`, `OAI_NumberTheory_Beal_Mordell_piece56`, `OAI_NumberTheory_Beal_Mordell_piece560`, `OAI_NumberTheory_Beal_Mordell_piece561`, `OAI_NumberTheory_Beal_Mordell_piece562`, `OAI_NumberTheory_Beal_Mordell_piece563`, `OAI_NumberTheory_Beal_Mordell_piece564`, `OAI_NumberTheory_Beal_Mordell_piece565`, `OAI_NumberTheory_Beal_Mordell_piece566`, `OAI_NumberTheory_Beal_Mordell_piece567`, `OAI_NumberTheory_Beal_Mordell_piece568`, `OAI_NumberTheory_Beal_Mordell_piece569`, `OAI_NumberTheory_Beal_Mordell_piece570`, `OAI_NumberTheory_Beal_Mordell_piece571`, `OAI_NumberTheory_Beal_Mordell_piece572`, `OAI_NumberTheory_Beal_Mordell_piece573`, `OAI_NumberTheory_Beal_Mordell_piece574`, `OAI_NumberTheory_Beal_Mordell_piece575`, `OAI_NumberTheory_Beal_Mordell_piece576`, `OAI_NumberTheory_Beal_Mordell_piece577`, `OAI_NumberTheory_Beal_Mordell_piece578`, `OAI_NumberTheory_Beal_Mordell_piece579`, `OAI_NumberTheory_Beal_Mordell_piece580`, `OAI_NumberTheory_Beal_Mordell_piece581`, `OAI_NumberTheory_Beal_Mordell_piece582`, `OAI_NumberTheory_Beal_Mordell_piece583`, `OAI_NumberTheory_Beal_Mordell_piece584`, `OAI_NumberTheory_Beal_Mordell_piece585`, `OAI_NumberTheory_Beal_Mordell_piece586`, `OAI_NumberTheory_Beal_Mordell_piece587`, `OAI_NumberTheory_Beal_Mordell_piece588`, `OAI_NumberTheory_Beal_Mordell_piece589`, `OAI_NumberTheory_Beal_Mordell_piece590`, `OAI_NumberTheory_Beal_Mordell_piece592`, `OAI_NumberTheory_Beal_Mordell_piece593`, `OAI_NumberTheory_Beal_Mordell_piece594`, `OAI_NumberTheory_Beal_Mordell_piece595`, `OAI_NumberTheory_Beal_Mordell_piece596`, `OAI_NumberTheory_Beal_Mordell_piece597`, `OAI_NumberTheory_Beal_Mordell_piece598`, `OAI_NumberTheory_Beal_Mordell_piece599`, `OAI_NumberTheory_Beal_Mordell_piece600`, `OAI_NumberTheory_Beal_Mordell_piece601`, `OAI_NumberTheory_Beal_Mordell_piece602`, `OAI_NumberTheory_Beal_Mordell_piece603`, `OAI_NumberTheory_Beal_Mordell_piece604`, `OAI_NumberTheory_Beal_Mordell_piece605`, `OAI_NumberTheory_Beal_Mordell_piece606`, `OAI_NumberTheory_Beal_Mordell_piece607`, `OAI_NumberTheory_Beal_Mordell_piece608`, `OAI_NumberTheory_Beal_Mordell_piece609`, `OAI_NumberTheory_Beal_Mordell_piece610`, `OAI_NumberTheory_Beal_Mordell_piece611`, `OAI_NumberTheory_Beal_Mordell_piece612`, `OAI_NumberTheory_Beal_Mordell_piece613`, `OAI_NumberTheory_Beal_Mordell_piece614`, `OAI_NumberTheory_Beal_Mordell_piece615`, `OAI_NumberTheory_Beal_Mordell_piece616`, `OAI_NumberTheory_Beal_Mordell_piece617`, `OAI_NumberTheory_Beal_Mordell_piece618`, `OAI_NumberTheory_Beal_Mordell_piece619`, `OAI_NumberTheory_Beal_Mordell_piece620`, `OAI_NumberTheory_Beal_Mordell_piece622`, `OAI_NumberTheory_Beal_Mordell_piece623`, `OAI_NumberTheory_Beal_Mordell_piece624`, `OAI_NumberTheory_Beal_Mordell_piece625`, `OAI_NumberTheory_Beal_Mordell_piece626`, `OAI_NumberTheory_Beal_Mordell_piece627`, `OAI_NumberTheory_Beal_Mordell_piece628`, `OAI_NumberTheory_Beal_Mordell_piece629`, `OAI_NumberTheory_Beal_Mordell_piece630`, `OAI_NumberTheory_Beal_Mordell_piece631`, `OAI_NumberTheory_Beal_Mordell_piece633`, `OAI_NumberTheory_Beal_Mordell_piece634`, `OAI_NumberTheory_Beal_Mordell_piece635`, `OAI_NumberTheory_Beal_Mordell_piece636`, `OAI_NumberTheory_Beal_Mordell_piece637`, `OAI_NumberTheory_Beal_Mordell_piece638`, `OAI_NumberTheory_Beal_Mordell_piece639`, `OAI_NumberTheory_Beal_Mordell_piece640`, `OAI_NumberTheory_Beal_Mordell_piece641`, `OAI_NumberTheory_Beal_Mordell_piece642`, `OAI_NumberTheory_Beal_Mordell_piece643`, `OAI_NumberTheory_Beal_Mordell_piece645`, `OAI_NumberTheory_Beal_Mordell_piece646`, `OAI_NumberTheory_Beal_Mordell_piece647`, `OAI_NumberTheory_Beal_Mordell_piece648`, `OAI_NumberTheory_Beal_Mordell_piece649`, `OAI_NumberTheory_Beal_Mordell_piece650`, `OAI_NumberTheory_Beal_Mordell_piece651`, `OAI_NumberTheory_Beal_Mordell_piece652`, `OAI_NumberTheory_Beal_Mordell_piece653`, `OAI_NumberTheory_Beal_Mordell_piece654`, `OAI_NumberTheory_Beal_Mordell_piece655`, `OAI_NumberTheory_Beal_Mordell_piece656`, `OAI_NumberTheory_Beal_Mordell_piece657`, `OAI_NumberTheory_Beal_Mordell_piece658`, `OAI_NumberTheory_Beal_Mordell_piece659`, `OAI_NumberTheory_Beal_Mordell_piece660`, `OAI_NumberTheory_Beal_Mordell_piece661`, `OAI_NumberTheory_Beal_Mordell_piece662`, `OAI_NumberTheory_Beal_Mordell_piece663`, `OAI_NumberTheory_Beal_Mordell_piece664`, `OAI_NumberTheory_Beal_Mordell_piece665`, `OAI_NumberTheory_Beal_Mordell_piece666`, `OAI_NumberTheory_Beal_Mordell_piece667`, `OAI_NumberTheory_Beal_Mordell_piece668`, `OAI_NumberTheory_Beal_Mordell_piece669`, `OAI_NumberTheory_Beal_Mordell_piece670`, `OAI_NumberTheory_Beal_Mordell_piece671`, `OAI_NumberTheory_Beal_Mordell_piece672`, `OAI_NumberTheory_Beal_Mordell_piece673`, `OAI_NumberTheory_Beal_Mordell_piece674`, `OAI_NumberTheory_Beal_Mordell_piece675`, `OAI_NumberTheory_Beal_Mordell_piece676`, `OAI_NumberTheory_Beal_Mordell_piece677`, `OAI_NumberTheory_Beal_Mordell_piece678`, `OAI_NumberTheory_Beal_Mordell_piece679`, `OAI_NumberTheory_Beal_Mordell_piece68`, `OAI_NumberTheory_Beal_Mordell_piece680`, `OAI_NumberTheory_Beal_Mordell_piece681`, `OAI_NumberTheory_Beal_Mordell_piece682`, `OAI_NumberTheory_Beal_Mordell_piece683`, `OAI_NumberTheory_Beal_Mordell_piece684`, `OAI_NumberTheory_Beal_Mordell_piece685`, `OAI_NumberTheory_Beal_Mordell_piece686`, `OAI_NumberTheory_Beal_Mordell_piece687`, `OAI_NumberTheory_Beal_Mordell_piece688`, `OAI_NumberTheory_Beal_Mordell_piece689`, `OAI_NumberTheory_Beal_Mordell_piece69`, `OAI_NumberTheory_Beal_Mordell_piece690`, `OAI_NumberTheory_Beal_Mordell_piece691`, `OAI_NumberTheory_Beal_Mordell_piece692`, `OAI_NumberTheory_Beal_Mordell_piece693`, `OAI_NumberTheory_Beal_Mordell_piece694`, `OAI_NumberTheory_Beal_Mordell_piece695`, `OAI_NumberTheory_Beal_Mordell_piece696`, `OAI_NumberTheory_Beal_Mordell_piece697`, `OAI_NumberTheory_Beal_Mordell_piece698`, `OAI_NumberTheory_Beal_Mordell_piece699`, `OAI_NumberTheory_Beal_Mordell_piece70`, `OAI_NumberTheory_Beal_Mordell_piece700`, `OAI_NumberTheory_Beal_Mordell_piece701`, `OAI_NumberTheory_Beal_Mordell_piece702`, `OAI_NumberTheory_Beal_Mordell_piece703`, `OAI_NumberTheory_Beal_Mordell_piece704`, `OAI_NumberTheory_Beal_Mordell_piece705`, `OAI_NumberTheory_Beal_Mordell_piece706`, `OAI_NumberTheory_Beal_Mordell_piece707`, `OAI_NumberTheory_Beal_Mordell_piece708`, `OAI_NumberTheory_Beal_Mordell_piece709`, `OAI_NumberTheory_Beal_Mordell_piece710`, `OAI_NumberTheory_Beal_Mordell_piece711`, `OAI_NumberTheory_Beal_Mordell_piece712`, `OAI_NumberTheory_Beal_Mordell_piece713`, `OAI_NumberTheory_Beal_Mordell_piece714`, `OAI_NumberTheory_Beal_Mordell_piece715`, `OAI_NumberTheory_Beal_Mordell_piece716`, `OAI_NumberTheory_Beal_Mordell_piece718`, `OAI_NumberTheory_Beal_Mordell_piece719`, `OAI_NumberTheory_Beal_Mordell_piece72`, `OAI_NumberTheory_Beal_Mordell_piece720`, `OAI_NumberTheory_Beal_Mordell_piece721`, `OAI_NumberTheory_Beal_Mordell_piece722`, `OAI_NumberTheory_Beal_Mordell_piece723`, `OAI_NumberTheory_Beal_Mordell_piece726`, `OAI_NumberTheory_Beal_Mordell_piece727`, `OAI_NumberTheory_Beal_Mordell_piece728`, `OAI_NumberTheory_Beal_Mordell_piece729`, `OAI_NumberTheory_Beal_Mordell_piece730`, `OAI_NumberTheory_Beal_Mordell_piece732`, `OAI_NumberTheory_Beal_Mordell_piece733`, `OAI_NumberTheory_Beal_Mordell_piece734`, `OAI_NumberTheory_Beal_Mordell_piece735`, `OAI_NumberTheory_Beal_Mordell_piece736`, `OAI_NumberTheory_Beal_Mordell_piece737`, `OAI_NumberTheory_Beal_Mordell_piece738`, `OAI_NumberTheory_Beal_Mordell_piece739`, `OAI_NumberTheory_Beal_Mordell_piece740`, `OAI_NumberTheory_Beal_Mordell_piece741`, `OAI_NumberTheory_Beal_Mordell_piece742`, `OAI_NumberTheory_Beal_Mordell_piece743`, `OAI_NumberTheory_Beal_Mordell_piece744`, `OAI_NumberTheory_Beal_Mordell_piece745`, `OAI_NumberTheory_Beal_Mordell_piece746`, `OAI_NumberTheory_Beal_Mordell_piece747`, `OAI_NumberTheory_Beal_Mordell_piece748`, `OAI_NumberTheory_Beal_Mordell_piece749`, `OAI_NumberTheory_Beal_Mordell_piece750`, `OAI_NumberTheory_Beal_Mordell_piece751`, `OAI_NumberTheory_Beal_Mordell_piece752`, `OAI_NumberTheory_Beal_Mordell_piece753`, `OAI_NumberTheory_Beal_Mordell_piece754`, `OAI_NumberTheory_Beal_Mordell_piece755`, `OAI_NumberTheory_Beal_Mordell_piece756`, `OAI_NumberTheory_Beal_Mordell_piece757`, `OAI_NumberTheory_Beal_Mordell_piece758`, `OAI_NumberTheory_Beal_Mordell_piece759`, `OAI_NumberTheory_Beal_Mordell_piece76`, `OAI_NumberTheory_Beal_Mordell_piece760`, `OAI_NumberTheory_Beal_Mordell_piece761`, `OAI_NumberTheory_Beal_Mordell_piece762`, `OAI_NumberTheory_Beal_Mordell_piece763`, `OAI_NumberTheory_Beal_Mordell_piece764`, `OAI_NumberTheory_Beal_Mordell_piece765`, `OAI_NumberTheory_Beal_Mordell_piece766`, `OAI_NumberTheory_Beal_Mordell_piece767`, `OAI_NumberTheory_Beal_Mordell_piece768`, `OAI_NumberTheory_Beal_Mordell_piece769`, `OAI_NumberTheory_Beal_Mordell_piece77`, `OAI_NumberTheory_Beal_Mordell_piece770`, `OAI_NumberTheory_Beal_Mordell_piece771`, `OAI_NumberTheory_Beal_Mordell_piece772`, `OAI_NumberTheory_Beal_Mordell_piece773`, `OAI_NumberTheory_Beal_Mordell_piece774`, `OAI_NumberTheory_Beal_Mordell_piece775`, `OAI_NumberTheory_Beal_Mordell_piece776`, `OAI_NumberTheory_Beal_Mordell_piece777`, `OAI_NumberTheory_Beal_Mordell_piece778`, `OAI_NumberTheory_Beal_Mordell_piece779`, `OAI_NumberTheory_Beal_Mordell_piece78`, `OAI_NumberTheory_Beal_Mordell_piece780`, `OAI_NumberTheory_Beal_Mordell_piece781`, `OAI_NumberTheory_Beal_Mordell_piece782`, `OAI_NumberTheory_Beal_Mordell_piece783`, `OAI_NumberTheory_Beal_Mordell_piece784`, `OAI_NumberTheory_Beal_Mordell_piece785`, `OAI_NumberTheory_Beal_Mordell_piece786`, `OAI_NumberTheory_Beal_Mordell_piece787`, `OAI_NumberTheory_Beal_Mordell_piece788`, `OAI_NumberTheory_Beal_Mordell_piece789`, `OAI_NumberTheory_Beal_Mordell_piece79`, `OAI_NumberTheory_Beal_Mordell_piece790`, `OAI_NumberTheory_Beal_Mordell_piece791`, `OAI_NumberTheory_Beal_Mordell_piece792`, `OAI_NumberTheory_Beal_Mordell_piece793`, `OAI_NumberTheory_Beal_Mordell_piece794`, `OAI_NumberTheory_Beal_Mordell_piece795`, `OAI_NumberTheory_Beal_Mordell_piece796`, `OAI_NumberTheory_Beal_Mordell_piece797`, `OAI_NumberTheory_Beal_Mordell_piece798`, `OAI_NumberTheory_Beal_Mordell_piece799`, `OAI_NumberTheory_Beal_Mordell_piece801`, `OAI_NumberTheory_Beal_Mordell_piece802`, `OAI_NumberTheory_Beal_Mordell_piece803`, `OAI_NumberTheory_Beal_Mordell_piece804`, `OAI_NumberTheory_Beal_Mordell_piece805`, `OAI_NumberTheory_Beal_Mordell_piece806`, `OAI_NumberTheory_Beal_Mordell_piece808`, `OAI_NumberTheory_Beal_Mordell_piece809`, `OAI_NumberTheory_Beal_Mordell_piece810`, `OAI_NumberTheory_Beal_Mordell_piece811`, `OAI_NumberTheory_Beal_Mordell_piece812`, `OAI_NumberTheory_Beal_Mordell_piece813`, `OAI_NumberTheory_Beal_Mordell_piece814`, `OAI_NumberTheory_Beal_Mordell_piece815`, `OAI_NumberTheory_Beal_Mordell_piece816`, `OAI_NumberTheory_Beal_Mordell_piece817`, `OAI_NumberTheory_Beal_Mordell_piece818`, `OAI_NumberTheory_Beal_Mordell_piece819`, `OAI_NumberTheory_Beal_Mordell_piece820`, `OAI_NumberTheory_Beal_Mordell_piece821`, `OAI_NumberTheory_Beal_Mordell_piece822`, `OAI_NumberTheory_Beal_Mordell_piece823`, `OAI_NumberTheory_Beal_Mordell_piece824`, `OAI_NumberTheory_Beal_Mordell_piece825`, `OAI_NumberTheory_Beal_Mordell_piece826`, `OAI_NumberTheory_Beal_Mordell_piece827`, `OAI_NumberTheory_Beal_Mordell_piece828`, `OAI_NumberTheory_Beal_Mordell_piece829`, `OAI_NumberTheory_Beal_Mordell_piece830`, `OAI_NumberTheory_Beal_Mordell_piece839`, `OAI_NumberTheory_Beal_Mordell_piece843`, `OAI_NumberTheory_Beal_Mordell_piece844`, `OAI_NumberTheory_Beal_Mordell_piece846`, `OAI_NumberTheory_Beal_Mordell_piece847`, `OAI_NumberTheory_Beal_Mordell_piece848`, `OAI_NumberTheory_Beal_Mordell_piece849`, `OAI_NumberTheory_Beal_Mordell_piece850`, `OAI_NumberTheory_Beal_Mordell_piece851`, `OAI_NumberTheory_Beal_Mordell_piece853`, `OAI_NumberTheory_Beal_Mordell_piece854`, `OAI_NumberTheory_Beal_Mordell_piece855`, `OAI_NumberTheory_Beal_Mordell_piece856`, `OAI_NumberTheory_Beal_Mordell_piece857`, `OAI_NumberTheory_Beal_Mordell_piece858`, `OAI_NumberTheory_Beal_Mordell_piece859`, `OAI_NumberTheory_Beal_Mordell_piece860`, `OAI_NumberTheory_Beal_Mordell_piece861`, `OAI_NumberTheory_Beal_Mordell_piece862`, `OAI_NumberTheory_Beal_Mordell_piece863`, `OAI_NumberTheory_Beal_Mordell_piece864`, `OAI_NumberTheory_Beal_Mordell_piece87`, `OAI_NumberTheory_Beal_Mordell_piece878`, `OAI_NumberTheory_Beal_Mordell_piece880`, `OAI_NumberTheory_Beal_Mordell_piece882`, `OAI_NumberTheory_Beal_Mordell_piece883`, `OAI_NumberTheory_Beal_Mordell_piece884`, `OAI_NumberTheory_Beal_Mordell_piece886`, `OAI_NumberTheory_Beal_Mordell_piece887`, `OAI_NumberTheory_Beal_Mordell_piece888`, `OAI_NumberTheory_Beal_Mordell_piece890`, `OAI_NumberTheory_Beal_Mordell_piece891`, `OAI_NumberTheory_Beal_Mordell_piece892`, `OAI_NumberTheory_Beal_Mordell_piece894`, `OAI_NumberTheory_Beal_Mordell_piece897`, `OAI_NumberTheory_Beal_Mordell_piece899`, `OAI_NumberTheory_Beal_Mordell_piece90`, `OAI_NumberTheory_Beal_Mordell_piece901`, `OAI_NumberTheory_Beal_Mordell_piece902`, `OAI_NumberTheory_Beal_Mordell_piece91`, `OAI_NumberTheory_Beal_Mordell_piece95`, `OAI_NumberTheory_Beal_Mordell_piece96`, `OAI_NumberTheory_Beal_Mordell_piece97`, `OAI_NumberTheory_Beal_Mordell_piece98`, `OAI_NumberTheory_Beal_Mordell_piece99`, `OAI_NumberTheory_Beal_Pair_exclude`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_CompressionImpliesPhaseA_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.posting_q852`, `OAI_NumberTheory_Transcendence_Tensor_WireGeometry_MetricResults_assemblyStep` and `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep_q852`.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory at commit d8a83e9

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Subring.Basic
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
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Northcott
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.WithTop
import Definitions.hex_c5.hex_bb.Def_OAIQ852BL000
import Definitions.hex_b1.hex_67.Def_OAIQ852BL001
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Definitions.hex_6a.hex_1f.Def_OAIQ852BL003
import Definitions.hex_85.hex_88.Def_OAIQ852BL004

section
-- module Solutions.OAIQ852BL.Beal_Bose_Regular
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

def cost (x : ℝ) := boseCost x 1

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_ResidueLabels
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel
open Filter Polynomial

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

section split

open Finset
variable {D : Type} [Fintype D] {x : D → B} {P : Polynomial B}

structure Good (P : Polynomial B) (x : D → B) : Prop where
  monic : P.Monic
  deg : P.natDegree = Fintype.card D
  inj : Function.Injective x
  root : ∀ i, P.eval (x i) = 0
  mem : ∀ i, x i ∈ L.O
  der : ∀ i, L.av ((derivative P).eval (x i)) = 1

end split

section

open Seed

end
end OAI.NumberTheory.Beal.LocalModel
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

/-! ## Wires -/

namespace Wires

def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet

end Wires

/-! ## Exact supply -/

/-! ## Short sums -/

/-! ## Tensor price upper bounds -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable (v : Profile) {s : Finset Plane}

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

lemma smul_le (L : Layout Plane X) (T) (c : ℂ) : v.ρ L (c • T) ≤ v.ρ L T := by
  rw [show c • T = fun x => T x * c from funext (fun x => mul_comm ..)]
  exact v.mono (Layout.res_mul T (L.pure_const c))

/-! ### Selector scaling -/

/-! ### Sharp sum bounds -/

variable {I : Type} [Fintype I] {n : ℕ}

/-! ### Direct sum -/

def Block (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j

end Profile

/-! ### Dropping labels -/

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepNoise
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

open OAI.NumberTheory.Transcendence.Arith Sweep SectorTap Filter

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {g : Rate}
variable {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)]
variable (L : Series u) {v : FinPlace K}

theorem resPrime_ne (v : FinPlace K) : NeZero v.resPrime.val :=
  ⟨v.resPrime.property.ne_zero⟩

attribute [local instance] resPrime_ne

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_BridgeMetric
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

def adjQuad (F : Flag) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  (a ᵥ* M.adjugate) ⬝ᵥ a

open Filter Topology

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_BridgeFrame
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable {s}

variable {ι : Type} [Fintype ι]

def rebate (s : Shape) (y : Fin 2 → K) (σ : K →+* ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  log ‖M.det‖ / 2 - log (size s σ y)

end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_BridgeStability
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

def depth (A : Flag) (y : Fin 2 → K) (v : FinPlace K) : ℝ :=
  -log (v.abv (A.cross y)) - delta v y

end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_BridgeBounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

def lp (v : FinPlace K) := log v.resPrime.val

def content (s : Shape) (a b : K) (v : FinPlace K) : ℝ :=
  s.padMin (v.embedding a) (v.embedding b)

def corr (s : Shape) (w z : K) (v : FinPlace K) : ℝ :=
  s.corr (v.embedding w) (v.embedding z)

variable {s : Shape} {w z a b : K}

def payment (s : Shape) (a b : K) (d : FinPlace K → ℝ) (v : FinPlace K) : ℝ :=
  (d v + content s a b v) * lp v

end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_BridgeCyclicFrame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

/-- Symmetries and exclusions needed for a frame. -/
structure Orbit (s : Shape) (w : K) (Z : Finset K) : Prop where
  root : s.Root w
  regular : ∀ z ∈ Z, z ≠ 0 ∧ z ≠ 1
  rotate : ∀ η : K, η ^ s.n = 1 → ∀ z ∈ Z, η * z ∈ Z
  galois : ∀ τ : Gal(K/ℚ), ∀ z ∈ Z,
    (τ w = w → τ z ∈ Z) ∧ (τ w ≠ w → (τ z)⁻¹ ∈ Z)

attribute [local instance] qbar_alg

end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_FiberGlobal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable {ι : Type}

variable {X Y : ι → Qbar}

def OK (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

structure Roots (F : Fiber) (X Y : Qbar) where
  a : Bool → Qbar
  b : Bool → Qbar
  ha : ∀ i, (a i)^F.k = X
  hb : ∀ i, (b i)^F.k = Y
  mate : a false / b false = F.mate (a true / b true)

end OAI.NumberTheory.Beal.Cyclic.Fiber
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_LocalNearest
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Finset

variable {p : ℕ} [Fact p.Prime] {s : Shape} {w z x : PadicAlgCl p} {b : Bool}

def geom (s : Shape) (z y : PadicAlgCl p) :=
  ∑ j ∈ range s.n, z ^ j * y ^ (s.n - 1 - j)

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Determinant
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Real Matrix

section hinge

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
variable {v : AbsoluteValue K ℝ}
variable {A B : GL n K} {d e : n → Kˣ}

def energy (v : AbsoluteValue K ℝ) (d : n → Kˣ) : ℝ :=
  ∑ j, ∑ i, |sp v (d i) - sp v (d j)|

end hinge

section SAT

variable {J K : Type} [Fintype J] [Field K]
variable {D : J → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

variable {v : AbsoluteValue K ℝ} {f : (∀ j, GL (D j) K) → ℝ}

def total (v : AbsoluteValue K ℝ) (d : ∀ j, D j → Kˣ) : ℝ := ∑ j, energy v (d j)

open Filter Topology

end SAT

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Klein
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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


@[reducible] noncomputable def ec21138_6589_1_19 :
    List.{0} Real → Fin (nat_lit 5) → Real :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.varsOfList.{0} Real Real.commRing (nat_lit 5)

@[reducible] noncomputable def ec21138_6589_1_32 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 56))

@[reducible] noncomputable def ec21138_6589_1_34 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 4))

@[reducible] noncomputable def ec21138_6589_1_35 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 32))

@[reducible] noncomputable def ec21138_6589_1_36 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 165))

@[reducible] noncomputable def ec21138_6589_1_37 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 400))

@[reducible] noncomputable def ec21138_6589_1_39 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 7))

@[reducible] noncomputable def ec21138_6589_1_40 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 126))

@[reducible] noncomputable def ec21138_6589_1_41 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 2))

@[reducible] noncomputable def ec21138_6589_1_42 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 120))

@[reducible] noncomputable def ec21138_6589_1_43 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 225))

@[reducible] noncomputable def ec21138_6589_1_46 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 55))

@[reducible] noncomputable def ec21138_6589_1_48 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 10))

@[reducible] noncomputable def ec21138_6589_1_53 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 105))

@[reducible] noncomputable def ec21138_6589_1_56 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 220))

@[reducible] noncomputable def ec21138_6589_1_59 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 330))

@[reducible] noncomputable def ec21138_6589_1_60 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 15))

@[reducible] noncomputable def ec21138_6589_1_64 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 21))

@[reducible] noncomputable def ec21138_6589_1_67 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 495))

@[reducible] noncomputable def ec21138_6589_1_68 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 5))

@[reducible] noncomputable def ec21138_6589_1_69 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 9))

@[reducible] noncomputable def ec21138_6589_1_71 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 30))

@[reducible] noncomputable def ec21138_6589_1_72 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 12))

@[reducible] noncomputable def ec21138_6589_1_74 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 42))

@[reducible] noncomputable def ec21138_6589_1_78 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 3))

@[reducible] noncomputable def ec21138_6589_1_79 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 36))

@[reducible] noncomputable def ec21138_6589_1_82 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 54))

@[reducible] noncomputable def ec21138_6589_1_83 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 50))

@[reducible] noncomputable def ec21138_6589_1_87 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 60))

@[reducible] noncomputable def ec21138_6589_1_88 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 8))

@[reducible] noncomputable def ec21138_6589_1_89 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 792))

@[reducible] noncomputable def ec21138_6589_1_90 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 66))

@[reducible] noncomputable def ec21138_6589_1_94 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 45))

@[reducible] noncomputable def ec21138_6589_1_99 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 35))

@[reducible] noncomputable def ec21138_6589_1_102 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 72))

@[reducible] noncomputable def ec21138_6589_1_106 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 11))

@[reducible] noncomputable def ec21138_6589_1_114 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 1728)))

@[reducible] noncomputable def ec21138_6589_1_115 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 5) (nat_lit 144)))

@[reducible] noncomputable def ec21138_6589_1_258 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (ec21138_6589_1_116 (nat_lit 4) (@ec21138_6589_1_162 (nat_lit 4)))

@[reducible] noncomputable def ec21138_6589_1_259 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (ec21138_6589_1_116 (nat_lit 0) (@ec21138_6589_1_162 (nat_lit 0)))

@[reducible] noncomputable def ec21138_6589_1_260 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (ec21138_6589_1_116 (nat_lit 2) (@ec21138_6589_1_162 (nat_lit 2)))

@[reducible] noncomputable def ec21138_6589_1_261 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (ec21138_6589_1_116 (nat_lit 1) (@ec21138_6589_1_162 (nat_lit 1)))

@[reducible] noncomputable def ec21138_6589_1_262 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (ec21138_6589_1_116 (nat_lit 3) (@ec21138_6589_1_162 (nat_lit 3)))

@[reducible] noncomputable def ec21138_6589_1_263 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) ec21138_6589_1_259

@[reducible] noncomputable def ec21138_6589_1_264 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 5) ec21138_6589_1_261

@[reducible] noncomputable def ec21138_6589_1_265 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 5) ec21138_6589_1_260

@[reducible] noncomputable def ec21138_6589_1_266 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 5) ec21138_6589_1_259

@[reducible] noncomputable def ec21138_6589_1_267 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_261

@[reducible] noncomputable def ec21138_6589_1_268 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_258

@[reducible] noncomputable def ec21138_6589_1_269 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) ec21138_6589_1_260

@[reducible] noncomputable def ec21138_6589_1_270 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 5) ec21138_6589_1_258

@[reducible] noncomputable def ec21138_6589_1_271 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_262

@[reducible] noncomputable def ec21138_6589_1_272 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_259

@[reducible] noncomputable def ec21138_6589_1_273 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 5) ec21138_6589_1_262

@[reducible] noncomputable def ec21138_6589_1_274 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_260

@[reducible] noncomputable def ec21138_6589_1_275 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_264 (nat_lit 8)

@[reducible] noncomputable def ec21138_6589_1_276 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_273 (nat_lit 8)

@[reducible] noncomputable def ec21138_6589_1_277 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_270 (nat_lit 9)

@[reducible] noncomputable def ec21138_6589_1_278 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_266 (nat_lit 5)

@[reducible] noncomputable def ec21138_6589_1_279 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_265 (nat_lit 8)

@[reducible] noncomputable def ec21138_6589_1_280 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_270 (nat_lit 3)

@[reducible] noncomputable def ec21138_6589_1_281 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_270 (nat_lit 10)

@[reducible] noncomputable def ec21138_6589_1_282 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_265 (nat_lit 9)

@[reducible] noncomputable def ec21138_6589_1_283 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_266 (nat_lit 7)

@[reducible] noncomputable def ec21138_6589_1_284 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_266 (nat_lit 9)

@[reducible] noncomputable def ec21138_6589_1_285 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_266 (nat_lit 2)

@[reducible] noncomputable def ec21138_6589_1_286 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_265 (nat_lit 3)

@[reducible] noncomputable def ec21138_6589_1_287 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_273 (nat_lit 10)

@[reducible] noncomputable def ec21138_6589_1_288 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_265 (nat_lit 11)

@[reducible] noncomputable def ec21138_6589_1_289 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_273 (nat_lit 5)

@[reducible] noncomputable def ec21138_6589_1_290 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_273 (nat_lit 9)

@[reducible] noncomputable def ec21138_6589_1_291 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_264 (nat_lit 7)

@[reducible] noncomputable def ec21138_6589_1_292 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_270 (nat_lit 8)

@[reducible] noncomputable def ec21138_6589_1_293 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_270 (nat_lit 5)

@[reducible] noncomputable def ec21138_6589_1_294 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_266 (nat_lit 3)

@[reducible] noncomputable def ec21138_6589_1_295 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_270 (nat_lit 11)

@[reducible] noncomputable def ec21138_6589_1_296 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_265 (nat_lit 5)

@[reducible] noncomputable def ec21138_6589_1_297 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_270 (nat_lit 6)

@[reducible] noncomputable def ec21138_6589_1_298 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_264 (nat_lit 4)

@[reducible] noncomputable def ec21138_6589_1_299 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_270 (nat_lit 2)

@[reducible] noncomputable def ec21138_6589_1_300 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_264 (nat_lit 11)

@[reducible] noncomputable def ec21138_6589_1_301 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_266 (nat_lit 11)

@[reducible] noncomputable def ec21138_6589_1_302 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_270 (nat_lit 7)

@[reducible] noncomputable def ec21138_6589_1_303 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_265 (nat_lit 2)

@[reducible] noncomputable def ec21138_6589_1_304 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_273 (nat_lit 7)

@[reducible] noncomputable def ec21138_6589_1_305 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_264 (nat_lit 5)

@[reducible] noncomputable def ec21138_6589_1_306 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_264 (nat_lit 6)

@[reducible] noncomputable def ec21138_6589_1_307 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_273 (nat_lit 4)

@[reducible] noncomputable def ec21138_6589_1_308 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_265 (nat_lit 6)

@[reducible] noncomputable def ec21138_6589_1_309 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_270 (nat_lit 4)

@[reducible] noncomputable def ec21138_6589_1_310 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_273 (nat_lit 2)

@[reducible] noncomputable def ec21138_6589_1_311 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_264 (nat_lit 9)

@[reducible] noncomputable def ec21138_6589_1_312 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_264 (nat_lit 10)

@[reducible] noncomputable def ec21138_6589_1_313 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_266 (nat_lit 8)

@[reducible] noncomputable def ec21138_6589_1_314 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_264 (nat_lit 3)

@[reducible] noncomputable def ec21138_6589_1_315 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_265 (nat_lit 4)

@[reducible] noncomputable def ec21138_6589_1_316 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_273 (nat_lit 6)

@[reducible] noncomputable def ec21138_6589_1_317 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_265 (nat_lit 10)

@[reducible] noncomputable def ec21138_6589_1_318 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_266 (nat_lit 6)

@[reducible] noncomputable def ec21138_6589_1_319 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_266 (nat_lit 10)

@[reducible] noncomputable def ec21138_6589_1_320 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_265 (nat_lit 7)

@[reducible] noncomputable def ec21138_6589_1_321 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_266 (nat_lit 4)

@[reducible] noncomputable def ec21138_6589_1_322 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_264 (nat_lit 2)

@[reducible] noncomputable def ec21138_6589_1_323 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_273 (nat_lit 3)

@[reducible] noncomputable def ec21138_6589_1_324 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_273 (nat_lit 11)

@[reducible] noncomputable def ec21138_6589_1_391 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_318

@[reducible] noncomputable def ec21138_6589_1_392 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_289

@[reducible] noncomputable def ec21138_6589_1_393 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_296

@[reducible] noncomputable def ec21138_6589_1_394 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_301

@[reducible] noncomputable def ec21138_6589_1_395 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_278

@[reducible] noncomputable def ec21138_6589_1_396 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_308

@[reducible] noncomputable def ec21138_6589_1_397 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_293

@[reducible] noncomputable def ec21138_6589_1_399 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_60 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_400 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_106 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_402 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_90 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_403 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_78 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_404 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_102 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_405 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_106 ec21138_6589_1_260)

@[reducible] noncomputable def ec21138_6589_1_406 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_90 ec21138_6589_1_260)

@[reducible] noncomputable def ec21138_6589_1_407 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_90 ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_408 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_41 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_409 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_34 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_410 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_106 ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_411 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_82 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_412 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_68 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_413 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_35 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_414 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_34 ec21138_6589_1_294)

@[reducible] noncomputable def ec21138_6589_1_415 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_48 ec21138_6589_1_310)

@[reducible] noncomputable def ec21138_6589_1_416 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_72 ec21138_6589_1_294)

@[reducible] noncomputable def ec21138_6589_1_417 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_34 ec21138_6589_1_309)

@[reducible] noncomputable def ec21138_6589_1_418 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_69 ec21138_6589_1_294)

@[reducible] noncomputable def ec21138_6589_1_419 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_71 ec21138_6589_1_285)

@[reducible] noncomputable def ec21138_6589_1_420 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_88 ec21138_6589_1_315)

@[reducible] noncomputable def ec21138_6589_1_421 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_34 ec21138_6589_1_321)

@[reducible] noncomputable def ec21138_6589_1_422 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_74 ec21138_6589_1_308)

@[reducible] noncomputable def ec21138_6589_1_423 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_83 ec21138_6589_1_294)

@[reducible] noncomputable def ec21138_6589_1_424 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_72 ec21138_6589_1_280)

@[reducible] noncomputable def ec21138_6589_1_425 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_39 ec21138_6589_1_296)

@[reducible] noncomputable def ec21138_6589_1_426 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_72 ec21138_6589_1_323)

@[reducible] noncomputable def ec21138_6589_1_427 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_68 ec21138_6589_1_321)

@[reducible] noncomputable def ec21138_6589_1_428 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_83 ec21138_6589_1_285)

@[reducible] noncomputable def ec21138_6589_1_429 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_35 ec21138_6589_1_294)

@[reducible] noncomputable def ec21138_6589_1_430 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_48 ec21138_6589_1_299)

@[reducible] noncomputable def ec21138_6589_1_431 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_82 ec21138_6589_1_285)

@[reducible] noncomputable def ec21138_6589_1_432 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_39 ec21138_6589_1_293)

@[reducible] noncomputable def ec21138_6589_1_433 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_48 ec21138_6589_1_303)

@[reducible] noncomputable def ec21138_6589_1_434 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_48 ec21138_6589_1_285)

@[reducible] noncomputable def ec21138_6589_1_435 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_88 ec21138_6589_1_321)

@[reducible] noncomputable def ec21138_6589_1_436 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_34 ec21138_6589_1_307)

@[reducible] noncomputable def ec21138_6589_1_437 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_71 ec21138_6589_1_303)

@[reducible] noncomputable def ec21138_6589_1_438 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_106 ec21138_6589_1_318)

@[reducible] noncomputable def ec21138_6589_1_439 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_74 ec21138_6589_1_318)

@[reducible] noncomputable def ec21138_6589_1_440 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_39 ec21138_6589_1_278)

@[reducible] noncomputable def ec21138_6589_1_441 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_87 ec21138_6589_1_285)

@[reducible] noncomputable def ec21138_6589_1_442 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_72 ec21138_6589_1_286)

@[reducible] noncomputable def ec21138_6589_1_443 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_69 ec21138_6589_1_280)

@[reducible] noncomputable def ec21138_6589_1_444 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_78 ec21138_6589_1_285)

@[reducible] noncomputable def ec21138_6589_1_445 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_60 ec21138_6589_1_321)

@[reducible] noncomputable def ec21138_6589_1_446 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_69 ec21138_6589_1_323)

@[reducible] noncomputable def ec21138_6589_1_447 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_88 ec21138_6589_1_307)

@[reducible] noncomputable def ec21138_6589_1_448 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_71 ec21138_6589_1_310)

@[reducible] noncomputable def ec21138_6589_1_449 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_71 ec21138_6589_1_299)

@[reducible] noncomputable def ec21138_6589_1_450 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_69 ec21138_6589_1_286)

@[reducible] noncomputable def ec21138_6589_1_451 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_39 ec21138_6589_1_289)

@[reducible] noncomputable def ec21138_6589_1_452 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_34 ec21138_6589_1_315)

@[reducible] noncomputable def ec21138_6589_1_453 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_88 ec21138_6589_1_309)

@[reducible] noncomputable def ec21138_6589_1_565 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_272 ec21138_6589_1_295

@[reducible] noncomputable def ec21138_6589_1_566 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_271 ec21138_6589_1_301

@[reducible] noncomputable def ec21138_6589_1_633 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_305 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_636 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_408 ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_637 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_41 ec21138_6589_1_262) ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_638 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_408 ec21138_6589_1_260)

@[reducible] noncomputable def ec21138_6589_1_639 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_404 ec21138_6589_1_260)

@[reducible] noncomputable def ec21138_6589_1_640 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_106 ec21138_6589_1_262) ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_641 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_41 ec21138_6589_1_261) ec21138_6589_1_262)

@[reducible] noncomputable def ec21138_6589_1_642 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_102 ec21138_6589_1_262) ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_643 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_392 ec21138_6589_1_318)

@[reducible] noncomputable def ec21138_6589_1_644 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_431 ec21138_6589_1_260)

@[reducible] noncomputable def ec21138_6589_1_645 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_68 ec21138_6589_1_307) ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_646 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_68 ec21138_6589_1_261) ec21138_6589_1_307)

@[reducible] noncomputable def ec21138_6589_1_647 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_403 ec21138_6589_1_303)

@[reducible] noncomputable def ec21138_6589_1_648 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_446 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_649 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_427 ec21138_6589_1_260)

@[reducible] noncomputable def ec21138_6589_1_650 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_78 ec21138_6589_1_310) ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_651 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_399 ec21138_6589_1_315)

@[reducible] noncomputable def ec21138_6589_1_652 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_35 ec21138_6589_1_323) ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_653 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_413 ec21138_6589_1_286)

@[reducible] noncomputable def ec21138_6589_1_654 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_68 ec21138_6589_1_262) ec21138_6589_1_309)

@[reducible] noncomputable def ec21138_6589_1_655 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_82 ec21138_6589_1_310) ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_656 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_35 ec21138_6589_1_262) ec21138_6589_1_280)

@[reducible] noncomputable def ec21138_6589_1_657 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_78 ec21138_6589_1_261) ec21138_6589_1_310)

@[reducible] noncomputable def ec21138_6589_1_658 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_90 ec21138_6589_1_261) ec21138_6589_1_278)

@[reducible] noncomputable def ec21138_6589_1_659 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_74 ec21138_6589_1_259) ec21138_6589_1_296)

@[reducible] noncomputable def ec21138_6589_1_660 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_447 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_661 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_34 ec21138_6589_1_262) ec21138_6589_1_280)

@[reducible] noncomputable def ec21138_6589_1_662 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_414 ec21138_6589_1_260)

@[reducible] noncomputable def ec21138_6589_1_663 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_415 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_664 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_106 ec21138_6589_1_261) ec21138_6589_1_319)

@[reducible] noncomputable def ec21138_6589_1_665 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_451 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_666 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_34 ec21138_6589_1_261) ec21138_6589_1_323)

@[reducible] noncomputable def ec21138_6589_1_667 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_411 ec21138_6589_1_303)

@[reducible] noncomputable def ec21138_6589_1_668 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_412 ec21138_6589_1_315)

@[reducible] noncomputable def ec21138_6589_1_669 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_444 ec21138_6589_1_260)

@[reducible] noncomputable def ec21138_6589_1_670 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_409 ec21138_6589_1_286)

@[reducible] noncomputable def ec21138_6589_1_671 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_74 ec21138_6589_1_278) ec21138_6589_1_260)

@[reducible] noncomputable def ec21138_6589_1_672 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_78 ec21138_6589_1_262) ec21138_6589_1_299)

@[reducible] noncomputable def ec21138_6589_1_673 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_60 ec21138_6589_1_262) ec21138_6589_1_309)

@[reducible] noncomputable def ec21138_6589_1_674 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_82 ec21138_6589_1_262) ec21138_6589_1_299)

@[reducible] noncomputable def ec21138_6589_1_675 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_79 ec21138_6589_1_259) ec21138_6589_1_296)

@[reducible] noncomputable def ec21138_6589_1_676 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_79 ec21138_6589_1_278) ec21138_6589_1_260)

@[reducible] noncomputable def ec21138_6589_1_677 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_90 ec21138_6589_1_262) ec21138_6589_1_318)

@[reducible] noncomputable def ec21138_6589_1_678 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_60 ec21138_6589_1_307) ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_679 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_429 ec21138_6589_1_260)

@[reducible] noncomputable def ec21138_6589_1_680 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_34 ec21138_6589_1_323) ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_681 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_445 ec21138_6589_1_260)

@[reducible] noncomputable def ec21138_6589_1_682 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_423 ec21138_6589_1_303)

@[reducible] noncomputable def ec21138_6589_1_683 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_88 ec21138_6589_1_298) ec21138_6589_1_283)

@[reducible] noncomputable def ec21138_6589_1_684 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_448 ec21138_6589_1_318)

@[reducible] noncomputable def ec21138_6589_1_685 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_37 ec21138_6589_1_294) ec21138_6589_1_286)

@[reducible] noncomputable def ec21138_6589_1_686 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_69 ec21138_6589_1_314) ec21138_6589_1_313)

@[reducible] noncomputable def ec21138_6589_1_687 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_87 ec21138_6589_1_310) ec21138_6589_1_299)

@[reducible] noncomputable def ec21138_6589_1_688 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_83 ec21138_6589_1_310) ec21138_6589_1_280)

@[reducible] noncomputable def ec21138_6589_1_689 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_436 ec21138_6589_1_318)

@[reducible] noncomputable def ec21138_6589_1_690 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_72 ec21138_6589_1_314) ec21138_6589_1_294)

@[reducible] noncomputable def ec21138_6589_1_691 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_428 ec21138_6589_1_286)

@[reducible] noncomputable def ec21138_6589_1_692 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_426 ec21138_6589_1_318)

@[reducible] noncomputable def ec21138_6589_1_693 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_34 ec21138_6589_1_298) ec21138_6589_1_285)

@[reducible] noncomputable def ec21138_6589_1_694 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_43 ec21138_6589_1_321) ec21138_6589_1_303)

@[reducible] noncomputable def ec21138_6589_1_695 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_43 ec21138_6589_1_285) ec21138_6589_1_315)

@[reducible] noncomputable def ec21138_6589_1_696 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_71 ec21138_6589_1_322) ec21138_6589_1_321)

@[reducible] noncomputable def ec21138_6589_1_697 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_441 ec21138_6589_1_303)

@[reducible] noncomputable def ec21138_6589_1_698 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_83 ec21138_6589_1_323) ec21138_6589_1_299)

@[reducible] noncomputable def ec21138_6589_1_699 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_39 ec21138_6589_1_305) ec21138_6589_1_318)

@[reducible] noncomputable def ec21138_6589_1_700 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_48 ec21138_6589_1_322) ec21138_6589_1_284)

@[reducible] noncomputable def ec21138_6589_1_731 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_269 (ec21138_6589_1_267 ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_732 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_263 (ec21138_6589_1_268 ec21138_6589_1_261)

@[reducible] noncomputable def ec21138_6589_1_733 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) ec21138_6589_1_262 (ec21138_6589_1_274 ec21138_6589_1_258)

@[reducible] noncomputable def ec21138_6589_1_734 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_269 (ec21138_6589_1_268 ec21138_6589_1_262)

@[reducible] noncomputable def ec21138_6589_1_735 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) ec21138_6589_1_261 (ec21138_6589_1_274 ec21138_6589_1_259)

@[reducible] noncomputable def ec21138_6589_1_736 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_263 (ec21138_6589_1_267 ec21138_6589_1_262)

@[reducible] noncomputable def ec21138_6589_1_737 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 5) ec21138_6589_1_733

@[reducible] noncomputable def ec21138_6589_1_738 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 5) ec21138_6589_1_734

@[reducible] noncomputable def ec21138_6589_1_739 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 5) ec21138_6589_1_735

@[reducible] noncomputable def ec21138_6589_1_740 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 5) ec21138_6589_1_736

@[reducible] noncomputable def ec21138_6589_1_741 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 5) ec21138_6589_1_732

@[reducible] noncomputable def ec21138_6589_1_742 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 5) ec21138_6589_1_731

@[reducible] noncomputable def ec21138_6589_1_743 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_740 (nat_lit 8)

@[reducible] noncomputable def ec21138_6589_1_744 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_740 (nat_lit 3)

@[reducible] noncomputable def ec21138_6589_1_745 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_742 (nat_lit 7)

@[reducible] noncomputable def ec21138_6589_1_746 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_742 (nat_lit 9)

@[reducible] noncomputable def ec21138_6589_1_747 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_742 (nat_lit 4)

@[reducible] noncomputable def ec21138_6589_1_748 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_742 (nat_lit 6)

@[reducible] noncomputable def ec21138_6589_1_749 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_742 (nat_lit 3)

@[reducible] noncomputable def ec21138_6589_1_750 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_740 (nat_lit 5)

@[reducible] noncomputable def ec21138_6589_1_751 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_740 (nat_lit 4)

@[reducible] noncomputable def ec21138_6589_1_752 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_740 (nat_lit 7)

@[reducible] noncomputable def ec21138_6589_1_753 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_742 (nat_lit 5)

@[reducible] noncomputable def ec21138_6589_1_754 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_740 (nat_lit 6)

@[reducible] noncomputable def ec21138_6589_1_755 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_740 (nat_lit 2)

@[reducible] noncomputable def ec21138_6589_1_756 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_742 (nat_lit 8)

@[reducible] noncomputable def ec21138_6589_1_757 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_740 (nat_lit 9)

@[reducible] noncomputable def ec21138_6589_1_758 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_742 (nat_lit 2)

@[reducible] noncomputable def ec21138_6589_1_769 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_641 ec21138_6589_1_319

@[reducible] noncomputable def ec21138_6589_1_770 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_638 ec21138_6589_1_287

@[reducible] noncomputable def ec21138_6589_1_771 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_102 ec21138_6589_1_261) ec21138_6589_1_262) ec21138_6589_1_278)

@[reducible] noncomputable def ec21138_6589_1_772 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_68 ec21138_6589_1_298) ec21138_6589_1_262) ec21138_6589_1_283

@[reducible] noncomputable def ec21138_6589_1_773 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_34 ec21138_6589_1_314) ec21138_6589_1_262) ec21138_6589_1_313

@[reducible] noncomputable def ec21138_6589_1_774 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_78 ec21138_6589_1_322) ec21138_6589_1_262) ec21138_6589_1_284

@[reducible] noncomputable def ec21138_6589_1_775 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_82 ec21138_6589_1_261) ec21138_6589_1_310) ec21138_6589_1_278)

@[reducible] noncomputable def ec21138_6589_1_776 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_35 ec21138_6589_1_314) ec21138_6589_1_262) ec21138_6589_1_294)

@[reducible] noncomputable def ec21138_6589_1_777 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_60 ec21138_6589_1_298) ec21138_6589_1_262) ec21138_6589_1_285)

@[reducible] noncomputable def ec21138_6589_1_778 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_60 ec21138_6589_1_261) ec21138_6589_1_307) ec21138_6589_1_278)

@[reducible] noncomputable def ec21138_6589_1_779 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_82 ec21138_6589_1_322) ec21138_6589_1_262) ec21138_6589_1_321)

@[reducible] noncomputable def ec21138_6589_1_780 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_35 ec21138_6589_1_261) ec21138_6589_1_323) ec21138_6589_1_278)

@[reducible] noncomputable def ec21138_6589_1_782 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_87 ec21138_6589_1_322) ec21138_6589_1_310) ec21138_6589_1_321)

@[reducible] noncomputable def ec21138_6589_1_783 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_83 ec21138_6589_1_314) ec21138_6589_1_310) ec21138_6589_1_294)

@[reducible] noncomputable def ec21138_6589_1_784 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_83 ec21138_6589_1_322) ec21138_6589_1_323) ec21138_6589_1_321)

@[reducible] noncomputable def ec21138_6589_1_805 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Hints (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.hintsOfList (nat_lit 5) (ec21138_6589_1_109 (ec21138_6589_1_109 (ec21138_6589_1_24 (ec21138_6589_1_6 (ec21138_6589_1_117 (ec21138_6589_1_117 (ec21138_6589_1_117 (ec21138_6589_1_112 ec21138_6589_1_122))))) (ec21138_6589_1_109 (ec21138_6589_1_24 (ec21138_6589_1_6 (ec21138_6589_1_112 (ec21138_6589_1_147 (ec21138_6589_1_112 (ec21138_6589_1_117 ec21138_6589_1_120))))) ec21138_6589_1_27)))))

@[reducible] noncomputable def ec21138_6589_1_842 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_41 ec21138_6589_1_736) ec21138_6589_1_731)

@[reducible] noncomputable def ec21138_6589_1_847 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_440 ec21138_6589_1_306) ec21138_6589_1_262) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_395 ec21138_6589_1_261) ec21138_6589_1_316))

@[reducible] noncomputable def ec21138_6589_1_849 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_114 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) ec21138_6589_1_324 ec21138_6589_1_258) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_106 ec21138_6589_1_316) ec21138_6589_1_297)) (ec21138_6589_1_271 ec21138_6589_1_295))

@[reducible] noncomputable def ec21138_6589_1_850 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_434 ec21138_6589_1_311) ec21138_6589_1_262) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_419 ec21138_6589_1_298) ec21138_6589_1_316))

@[reducible] noncomputable def ec21138_6589_1_851 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_435 ec21138_6589_1_291) ec21138_6589_1_262) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_421 ec21138_6589_1_322) ec21138_6589_1_316))

@[reducible] noncomputable def ec21138_6589_1_852 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_418 ec21138_6589_1_275) ec21138_6589_1_262) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_416 ec21138_6589_1_314) ec21138_6589_1_316))

@[reducible] noncomputable def ec21138_6589_1_883 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_267 ec21138_6589_1_849

@[reducible] noncomputable def ec21138_6589_1_899 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_400 ec21138_6589_1_312) ec21138_6589_1_262) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_402 ec21138_6589_1_305) ec21138_6589_1_316)) (ec21138_6589_1_272 ec21138_6589_1_324))

@[reducible] noncomputable def ec21138_6589_1_993 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_115 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_400 ec21138_6589_1_287) ec21138_6589_1_258) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_402 ec21138_6589_1_289) ec21138_6589_1_297)) ec21138_6589_1_565) (ec21138_6589_1_274 ec21138_6589_1_324)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_406 ec21138_6589_1_316) ec21138_6589_1_293)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_405 ec21138_6589_1_262) ec21138_6589_1_281))

@[reducible] noncomputable def ec21138_6589_1_1015 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_115 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_434 ec21138_6589_1_290) ec21138_6589_1_258) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_419 ec21138_6589_1_307) ec21138_6589_1_297)) ec21138_6589_1_770) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_639 ec21138_6589_1_289) ec21138_6589_1_293)) (ec21138_6589_1_638 ec21138_6589_1_281)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_437 ec21138_6589_1_316) ec21138_6589_1_309)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_433 ec21138_6589_1_262) ec21138_6589_1_277))

@[reducible] noncomputable def ec21138_6589_1_1019 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_115 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_446 ec21138_6589_1_313) ec21138_6589_1_260) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_426 ec21138_6589_1_294) ec21138_6589_1_308)) (ec21138_6589_1_650 ec21138_6589_1_284)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_655 ec21138_6589_1_321) ec21138_6589_1_296)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_674 ec21138_6589_1_278) ec21138_6589_1_315)) (ec21138_6589_1_672 ec21138_6589_1_282)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_424 ec21138_6589_1_318) ec21138_6589_1_286)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_443 ec21138_6589_1_259) ec21138_6589_1_279))

@[reducible] noncomputable def ec21138_6589_1_1020 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_115 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_418 ec21138_6589_1_276) ec21138_6589_1_258) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_416 ec21138_6589_1_323) ec21138_6589_1_297)) (ec21138_6589_1_669 ec21138_6589_1_290)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_644 ec21138_6589_1_307) ec21138_6589_1_293)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_667 ec21138_6589_1_289) ec21138_6589_1_309)) (ec21138_6589_1_647 ec21138_6589_1_277)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_442 ec21138_6589_1_316) ec21138_6589_1_280)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_450 ec21138_6589_1_262) ec21138_6589_1_292))

@[reducible] noncomputable def ec21138_6589_1_1021 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_115 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_435 ec21138_6589_1_304) ec21138_6589_1_258) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_421 ec21138_6589_1_310) ec21138_6589_1_297)) (ec21138_6589_1_662 ec21138_6589_1_276)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_679 ec21138_6589_1_323) ec21138_6589_1_293)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_697 ec21138_6589_1_307) ec21138_6589_1_309)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_653 ec21138_6589_1_289) ec21138_6589_1_280)) (ec21138_6589_1_670 ec21138_6589_1_292)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_452 ec21138_6589_1_316) ec21138_6589_1_299)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_420 ec21138_6589_1_262) ec21138_6589_1_302))

@[reducible] noncomputable def ec21138_6589_1_1022 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_115 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_447 ec21138_6589_1_283) ec21138_6589_1_260) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_436 ec21138_6589_1_285) ec21138_6589_1_308)) (ec21138_6589_1_680 ec21138_6589_1_313)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_652 ec21138_6589_1_294) ec21138_6589_1_296)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_687 ec21138_6589_1_321) ec21138_6589_1_315)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_656 ec21138_6589_1_278) ec21138_6589_1_286)) (ec21138_6589_1_661 ec21138_6589_1_279)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_417 ec21138_6589_1_318) ec21138_6589_1_303)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_453 ec21138_6589_1_259) ec21138_6589_1_320))

@[reducible] noncomputable def ec21138_6589_1_1023 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_115 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_451 ec21138_6589_1_318) ec21138_6589_1_260) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_392 ec21138_6589_1_259) ec21138_6589_1_308)) (ec21138_6589_1_645 ec21138_6589_1_283)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_678 ec21138_6589_1_285) ec21138_6589_1_296)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_698 ec21138_6589_1_294) ec21138_6589_1_315)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_688 ec21138_6589_1_321) ec21138_6589_1_286)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_673 ec21138_6589_1_278) ec21138_6589_1_303)) (ec21138_6589_1_654 ec21138_6589_1_320)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_397 ec21138_6589_1_318) ec21138_6589_1_260)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_432 ec21138_6589_1_259) ec21138_6589_1_308))

@[reducible] noncomputable def ec21138_6589_1_1024 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_115 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_440 ec21138_6589_1_316) ec21138_6589_1_258) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_395 ec21138_6589_1_262) ec21138_6589_1_297)) (ec21138_6589_1_649 ec21138_6589_1_304)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_681 ec21138_6589_1_310) ec21138_6589_1_293)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_682 ec21138_6589_1_323) ec21138_6589_1_309)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_691 ec21138_6589_1_307) ec21138_6589_1_280)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_651 ec21138_6589_1_289) ec21138_6589_1_299)) (ec21138_6589_1_668 ec21138_6589_1_302)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_393 ec21138_6589_1_316) ec21138_6589_1_258)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_425 ec21138_6589_1_262) ec21138_6589_1_297))

@[reducible] noncomputable def ec21138_6589_1_1025 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  ec21138_6589_1_115 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_439 ec21138_6589_1_289) ec21138_6589_1_258) (ec21138_6589_1_391 ec21138_6589_1_297)) (ec21138_6589_1_671 ec21138_6589_1_316)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_676 ec21138_6589_1_262) ec21138_6589_1_293)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_694 ec21138_6589_1_310) ec21138_6589_1_309)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_685 ec21138_6589_1_323) ec21138_6589_1_280)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_695 ec21138_6589_1_307) ec21138_6589_1_299)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_675 ec21138_6589_1_289) ec21138_6589_1_258)) (ec21138_6589_1_659 ec21138_6589_1_297)) (ec21138_6589_1_396 ec21138_6589_1_316)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (ec21138_6589_1_422 ec21138_6589_1_262) ec21138_6589_1_293))

@[reducible] noncomputable def ec21138_6589_1_1026 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 5) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) ec21138_6589_1_1025

@[reducible] noncomputable def ec21138_6666_1_1 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 144)

@[reducible] noncomputable def ec21138_6666_1_11 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 4))

@[reducible] noncomputable def ec21138_6666_1_12 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 72))

@[reducible] noncomputable def ec21138_6666_1_15 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 9))

@[reducible] noncomputable def ec21138_6666_1_16 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 10))

@[reducible] noncomputable def ec21138_6666_1_17 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 36))

@[reducible] noncomputable def ec21138_6666_1_18 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 12))

@[reducible] noncomputable def ec21138_6666_1_20 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 10005))

@[reducible] noncomputable def ec21138_6666_1_21 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 60))

@[reducible] noncomputable def ec21138_6666_1_22 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 522))

@[reducible] noncomputable def ec21138_6666_1_24 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 11))

@[reducible] noncomputable def ec21138_6666_1_28 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 42))

@[reducible] noncomputable def ec21138_6666_1_31 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 54))

@[reducible] noncomputable def ec21138_6666_1_32 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 5))

@[reducible] noncomputable def ec21138_6666_1_33 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 228))

@[reducible] noncomputable def ec21138_6666_1_34 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 2))

@[reducible] noncomputable def ec21138_6666_1_35 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 8))

@[reducible] noncomputable def ec21138_6666_1_37 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 66))

@[reducible] noncomputable def ec21138_6666_1_39 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 30))

@[reducible] noncomputable def ec21138_6666_1_40 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 15))

@[reducible] noncomputable def ec21138_6666_1_42 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 3))

@[reducible] noncomputable def ec21138_6666_1_44 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 7))

@[reducible] noncomputable def ec21138_6666_1_47 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 50))

@[reducible] noncomputable def ec21138_6666_1_50 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 225))

@[reducible] noncomputable def ec21138_6666_1_51 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 32))

@[reducible] noncomputable def ec21138_6666_1_63 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 2) ec21138_6666_1_1)

@[reducible] noncomputable def ec21138_6666_1_65 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 1728)))

@[reducible] noncomputable def ec21138_6666_1_81 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 2) (ec21138_6666_1_61 (nat_lit 0) (@ec21138_6666_1_70 (nat_lit 0)))

@[reducible] noncomputable def ec21138_6666_1_84 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 2) (ec21138_6666_1_61 (nat_lit 1) (@ec21138_6666_1_70 (nat_lit 1)))

@[reducible] noncomputable def ec21138_6666_1_87 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6666_1_84

@[reducible] noncomputable def ec21138_6666_1_88 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6666_1_81

@[reducible] noncomputable def ec21138_6666_1_90 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6666_1_81

@[reducible] noncomputable def ec21138_6666_1_91 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_88 (nat_lit 11)

@[reducible] noncomputable def ec21138_6666_1_92 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_87 (nat_lit 11)

@[reducible] noncomputable def ec21138_6666_1_93 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_87 (nat_lit 10)

@[reducible] noncomputable def ec21138_6666_1_94 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_88 (nat_lit 7)

@[reducible] noncomputable def ec21138_6666_1_95 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_88 (nat_lit 3)

@[reducible] noncomputable def ec21138_6666_1_96 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_88 (nat_lit 8)

@[reducible] noncomputable def ec21138_6666_1_97 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_87 (nat_lit 5)

@[reducible] noncomputable def ec21138_6666_1_98 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_88 (nat_lit 20)

@[reducible] noncomputable def ec21138_6666_1_99 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_88 (nat_lit 9)

@[reducible] noncomputable def ec21138_6666_1_100 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_88 (nat_lit 4)

@[reducible] noncomputable def ec21138_6666_1_101 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_88 (nat_lit 6)

@[reducible] noncomputable def ec21138_6666_1_102 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_88 (nat_lit 10)

@[reducible] noncomputable def ec21138_6666_1_103 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_88 (nat_lit 5)

@[reducible] noncomputable def ec21138_6666_1_104 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_87 (nat_lit 3)

@[reducible] noncomputable def ec21138_6666_1_105 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_87 (nat_lit 2)

@[reducible] noncomputable def ec21138_6666_1_106 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_87 (nat_lit 7)

@[reducible] noncomputable def ec21138_6666_1_107 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_88 (nat_lit 2)

@[reducible] noncomputable def ec21138_6666_1_108 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_87 (nat_lit 8)

@[reducible] noncomputable def ec21138_6666_1_109 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_87 (nat_lit 4)

@[reducible] noncomputable def ec21138_6666_1_110 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_87 (nat_lit 20)

@[reducible] noncomputable def ec21138_6666_1_111 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_87 (nat_lit 6)

@[reducible] noncomputable def ec21138_6666_1_112 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_87 (nat_lit 9)

@[reducible] noncomputable def ec21138_6666_1_115 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_24 ec21138_6666_1_81)

@[reducible] noncomputable def ec21138_6666_1_124 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Hints (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.hintsOfList (nat_lit 2) (ec21138_6666_1_9 (@Option.none.{0} (List.{0} Int)) (ec21138_6666_1_9 (@Option.some.{0} (List.{0} Int) (ec21138_6666_1_59 (ec21138_6666_1_59 (@List.nil.{0} Int)))) (@List.nil.{0} (Option.{0} (List.{0} Int)))))

@[reducible] noncomputable def ec21138_6666_1_146 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_34 ec21138_6666_1_81) ec21138_6666_1_84)

@[reducible] noncomputable def ec21138_6666_1_195 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6666_1_1 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) ec21138_6666_1_91 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_37 ec21138_6666_1_101) ec21138_6666_1_97)) (ec21138_6666_1_115 ec21138_6666_1_93))

@[reducible] noncomputable def ec21138_6666_1_196 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6666_1_195

@[reducible] noncomputable def ec21138_6666_1_197 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6666_1_195

@[reducible] noncomputable def ec21138_6666_1_198 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_63 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_24 ec21138_6666_1_102) ec21138_6666_1_84) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_37 ec21138_6666_1_103) ec21138_6666_1_111)) ec21138_6666_1_92)

@[reducible] noncomputable def ec21138_6666_1_199 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_196 (nat_lit 9)

@[reducible] noncomputable def ec21138_6666_1_200 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_196 (nat_lit 11)

@[reducible] noncomputable def ec21138_6666_1_201 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_196 (nat_lit 7)

@[reducible] noncomputable def ec21138_6666_1_202 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_196 (nat_lit 8)

@[reducible] noncomputable def ec21138_6666_1_203 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_196 (nat_lit 5)

@[reducible] noncomputable def ec21138_6666_1_204 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_196 (nat_lit 4)

@[reducible] noncomputable def ec21138_6666_1_205 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_196 (nat_lit 2)

@[reducible] noncomputable def ec21138_6666_1_206 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_196 (nat_lit 3)

@[reducible] noncomputable def ec21138_6666_1_207 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_196 (nat_lit 10)

@[reducible] noncomputable def ec21138_6666_1_208 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_196 (nat_lit 6)

@[reducible] noncomputable def ec21138_6666_1_209 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6666_1_198

@[reducible] noncomputable def ec21138_6666_1_210 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_209 (nat_lit 5)

@[reducible] noncomputable def ec21138_6666_1_211 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_209 (nat_lit 6)

@[reducible] noncomputable def ec21138_6666_1_212 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_209 (nat_lit 9)

@[reducible] noncomputable def ec21138_6666_1_213 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_209 (nat_lit 3)

@[reducible] noncomputable def ec21138_6666_1_214 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_209 (nat_lit 11)

@[reducible] noncomputable def ec21138_6666_1_215 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_209 (nat_lit 2)

@[reducible] noncomputable def ec21138_6666_1_216 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_209 (nat_lit 4)

@[reducible] noncomputable def ec21138_6666_1_217 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_209 (nat_lit 8)

@[reducible] noncomputable def ec21138_6666_1_218 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_209 (nat_lit 7)

@[reducible] noncomputable def ec21138_6666_1_219 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_209 (nat_lit 10)

@[reducible] noncomputable def ec21138_6666_1_222 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_65 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6666_1_91 ec21138_6666_1_84) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_24 ec21138_6666_1_101) ec21138_6666_1_111)) (ec21138_6666_1_90 ec21138_6666_1_92))

@[reducible] noncomputable def ec21138_6666_1_224 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6666_1_222

@[reducible] noncomputable def ec21138_6666_1_225 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_224 (nat_lit 6)

@[reducible] noncomputable def ec21138_6666_1_230 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 20736))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) ec21138_6666_1_98 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_33 (ec21138_6666_1_88 (nat_lit 15))) ec21138_6666_1_97)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 494)) ec21138_6666_1_102) ec21138_6666_1_93)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_33 ec21138_6666_1_103) (ec21138_6666_1_87 (nat_lit 15)))) ec21138_6666_1_110)

@[reducible] noncomputable def ec21138_6666_1_231 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6666_1_230

@[reducible] noncomputable def ec21138_6666_1_232 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6666_1_230

@[reducible] noncomputable def ec21138_6666_1_233 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_232 (nat_lit 4)

@[reducible] noncomputable def ec21138_6666_1_234 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_232 (nat_lit 3)

@[reducible] noncomputable def ec21138_6666_1_235 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6666_1_232 (nat_lit 2)

@[reducible] noncomputable def ec21138_6666_1_236 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6666_1_235

@[reducible] noncomputable def ec21138_6666_1_237 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6666_1_234

@[reducible] noncomputable def ec21138_6666_1_239 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 2985984)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 2) (ec21138_6666_1_88 (nat_lit 30))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_22 (ec21138_6666_1_88 (nat_lit 25))) ec21138_6666_1_97)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_20 ec21138_6666_1_98) ec21138_6666_1_93)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_20 ec21138_6666_1_102) ec21138_6666_1_110)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_22 ec21138_6666_1_103) (ec21138_6666_1_87 (nat_lit 25)))) (ec21138_6666_1_87 (nat_lit 30))))

@[reducible] noncomputable def ec21138_6666_1_240 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_34 ec21138_6666_1_195) ec21138_6666_1_198)

@[reducible] noncomputable def ec21138_6666_1_241 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6666_1_239 ec21138_6666_1_230)

@[reducible] noncomputable def ec21138_6743_1_0 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 144)

@[reducible] noncomputable def ec21138_6743_1_2 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 20736)

@[reducible] noncomputable def ec21138_6743_1_3 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 57)

@[reducible] noncomputable def ec21138_6743_1_10 :
    List.{0} Real → Fin (nat_lit 2) → Real :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.varsOfList.{0} Real Real.commRing (nat_lit 2)

@[reducible] noncomputable def ec21138_6743_1_17 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6743_1_3

@[reducible] noncomputable def ec21138_6743_1_18 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 4))

@[reducible] noncomputable def ec21138_6743_1_22 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 494))

@[reducible] noncomputable def ec21138_6743_1_25 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 10005))

@[reducible] noncomputable def ec21138_6743_1_26 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 60))

@[reducible] noncomputable def ec21138_6743_1_27 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 522))

@[reducible] noncomputable def ec21138_6743_1_29 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 11))

@[reducible] noncomputable def ec21138_6743_1_33 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 3))

@[reducible] noncomputable def ec21138_6743_1_34 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 42))

@[reducible] noncomputable def ec21138_6743_1_35 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 247))

@[reducible] noncomputable def ec21138_6743_1_37 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 5))

@[reducible] noncomputable def ec21138_6743_1_41 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 54))

@[reducible] noncomputable def ec21138_6743_1_42 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 171))

@[reducible] noncomputable def ec21138_6743_1_46 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 228))

@[reducible] noncomputable def ec21138_6743_1_47 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 225))

@[reducible] noncomputable def ec21138_6743_1_50 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 2))

@[reducible] noncomputable def ec21138_6743_1_51 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 8))

@[reducible] noncomputable def ec21138_6743_1_52 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 2985984))

@[reducible] noncomputable def ec21138_6743_1_53 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 66))

@[reducible] noncomputable def ec21138_6743_1_54 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 36))

@[reducible] noncomputable def ec21138_6743_1_55 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 15))

@[reducible] noncomputable def ec21138_6743_1_60 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 7))

@[reducible] noncomputable def ec21138_6743_1_64 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 50))

@[reducible] noncomputable def ec21138_6743_1_65 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 72))

@[reducible] noncomputable def ec21138_6743_1_66 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 30))

@[reducible] noncomputable def ec21138_6743_1_69 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 32))

@[reducible] noncomputable def ec21138_6743_1_71 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6743_1_2

@[reducible] noncomputable def ec21138_6743_1_72 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 10))

@[reducible] noncomputable def ec21138_6743_1_73 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 9))

@[reducible] noncomputable def ec21138_6743_1_75 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 12))

@[reducible] noncomputable def ec21138_6743_1_78 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 2) ec21138_6743_1_0)

@[reducible] noncomputable def ec21138_6743_1_80 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 2) ec21138_6743_1_2)

@[reducible] noncomputable def ec21138_6743_1_82 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 2) (nat_lit 1728)))

@[reducible] noncomputable def ec21138_6743_1_84 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 2) ec21138_6743_1_3)

@[reducible] noncomputable def ec21138_6743_1_102 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 2) (ec21138_6743_1_79 (nat_lit 1) (@ec21138_6743_1_90 (nat_lit 1)))

@[reducible] noncomputable def ec21138_6743_1_105 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 2) (ec21138_6743_1_79 (nat_lit 0) (@ec21138_6743_1_90 (nat_lit 0)))

@[reducible] noncomputable def ec21138_6743_1_115 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6743_1_102

@[reducible] noncomputable def ec21138_6743_1_116 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6743_1_105

@[reducible] noncomputable def ec21138_6743_1_117 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6743_1_105

@[reducible] noncomputable def ec21138_6743_1_118 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6743_1_102

@[reducible] noncomputable def ec21138_6743_1_119 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 15)

@[reducible] noncomputable def ec21138_6743_1_120 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 25)

@[reducible] noncomputable def ec21138_6743_1_121 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 11)

@[reducible] noncomputable def ec21138_6743_1_122 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 6)

@[reducible] noncomputable def ec21138_6743_1_123 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 15)

@[reducible] noncomputable def ec21138_6743_1_124 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 2)

@[reducible] noncomputable def ec21138_6743_1_125 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 7)

@[reducible] noncomputable def ec21138_6743_1_126 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 30)

@[reducible] noncomputable def ec21138_6743_1_127 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 2)

@[reducible] noncomputable def ec21138_6743_1_128 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 10)

@[reducible] noncomputable def ec21138_6743_1_129 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 7)

@[reducible] noncomputable def ec21138_6743_1_130 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 3)

@[reducible] noncomputable def ec21138_6743_1_131 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 8)

@[reducible] noncomputable def ec21138_6743_1_132 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 8)

@[reducible] noncomputable def ec21138_6743_1_133 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 20)

@[reducible] noncomputable def ec21138_6743_1_134 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 6)

@[reducible] noncomputable def ec21138_6743_1_135 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 5)

@[reducible] noncomputable def ec21138_6743_1_136 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 4)

@[reducible] noncomputable def ec21138_6743_1_137 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 5)

@[reducible] noncomputable def ec21138_6743_1_138 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 10)

@[reducible] noncomputable def ec21138_6743_1_139 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 3)

@[reducible] noncomputable def ec21138_6743_1_140 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 20)

@[reducible] noncomputable def ec21138_6743_1_141 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 11)

@[reducible] noncomputable def ec21138_6743_1_142 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 9)

@[reducible] noncomputable def ec21138_6743_1_143 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 30)

@[reducible] noncomputable def ec21138_6743_1_144 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 25)

@[reducible] noncomputable def ec21138_6743_1_145 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_115 (nat_lit 9)

@[reducible] noncomputable def ec21138_6743_1_146 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_117 (nat_lit 4)

@[reducible] noncomputable def ec21138_6743_1_156 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_71 ec21138_6743_1_146)

@[reducible] noncomputable def ec21138_6743_1_157 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_71 ec21138_6743_1_136)

@[reducible] noncomputable def ec21138_6743_1_158 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Hints (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.hintsOfList (nat_lit 2) (ec21138_6743_1_14 (@Option.none.{0} (List.{0} Int)) (ec21138_6743_1_14 (@Option.some.{0} (List.{0} Int) (ec21138_6743_1_77 (ec21138_6743_1_77 (@List.nil.{0} Int)))) (@List.nil.{0} (Option.{0} (List.{0} Int)))))

@[reducible] noncomputable def ec21138_6743_1_178 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_50 ec21138_6743_1_105) ec21138_6743_1_102)

@[reducible] noncomputable def ec21138_6743_1_263 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_82 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6743_1_141 ec21138_6743_1_102) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_29 ec21138_6743_1_122) ec21138_6743_1_134)) (ec21138_6743_1_116 ec21138_6743_1_121))

@[reducible] noncomputable def ec21138_6743_1_264 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_82 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6743_1_121 ec21138_6743_1_105) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_29 ec21138_6743_1_134) ec21138_6743_1_122)) (ec21138_6743_1_118 ec21138_6743_1_141))

@[reducible] noncomputable def ec21138_6743_1_265 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6743_1_264

@[reducible] noncomputable def ec21138_6743_1_266 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6743_1_263

@[reducible] noncomputable def ec21138_6743_1_267 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_265 (nat_lit 4)

@[reducible] noncomputable def ec21138_6743_1_282 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_157 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (ec21138_6743_1_84 ec21138_6743_1_123) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_35 ec21138_6743_1_128) ec21138_6743_1_137)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_42 ec21138_6743_1_135) ec21138_6743_1_138)) ec21138_6743_1_119)

@[reducible] noncomputable def ec21138_6743_1_283 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_157 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 2) ec21138_6743_1_119) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_42 ec21138_6743_1_138) ec21138_6743_1_135)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_35 ec21138_6743_1_137) ec21138_6743_1_128)) (ec21138_6743_1_17 ec21138_6743_1_123))

@[reducible] noncomputable def ec21138_6743_1_284 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_156 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 2) ec21138_6743_1_123) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_42 ec21138_6743_1_128) ec21138_6743_1_137)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_35 ec21138_6743_1_135) ec21138_6743_1_138)) (ec21138_6743_1_17 ec21138_6743_1_119))

@[reducible] noncomputable def ec21138_6743_1_285 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_156 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (ec21138_6743_1_84 ec21138_6743_1_119) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_35 ec21138_6743_1_138) ec21138_6743_1_135)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_42 ec21138_6743_1_137) ec21138_6743_1_128)) ec21138_6743_1_123)

@[reducible] noncomputable def ec21138_6743_1_286 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6743_1_285

@[reducible] noncomputable def ec21138_6743_1_287 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6743_1_284

@[reducible] noncomputable def ec21138_6743_1_288 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6743_1_283

@[reducible] noncomputable def ec21138_6743_1_289 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6743_1_285

@[reducible] noncomputable def ec21138_6743_1_290 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) ec21138_6743_1_282

@[reducible] noncomputable def ec21138_6743_1_291 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_286 (nat_lit 3)

@[reducible] noncomputable def ec21138_6743_1_292 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_287 (nat_lit 2)

@[reducible] noncomputable def ec21138_6743_1_293 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_286 (nat_lit 4)

@[reducible] noncomputable def ec21138_6743_1_294 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_287 (nat_lit 5)

@[reducible] noncomputable def ec21138_6743_1_295 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_286 (nat_lit 6)

@[reducible] noncomputable def ec21138_6743_1_296 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_287 (nat_lit 4)

@[reducible] noncomputable def ec21138_6743_1_297 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_290 (nat_lit 2)

@[reducible] noncomputable def ec21138_6743_1_298 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_290 (nat_lit 6)

@[reducible] noncomputable def ec21138_6743_1_299 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_288 (nat_lit 2)

@[reducible] noncomputable def ec21138_6743_1_300 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_290 (nat_lit 4)

@[reducible] noncomputable def ec21138_6743_1_301 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_288 (nat_lit 3)

@[reducible] noncomputable def ec21138_6743_1_302 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_286 (nat_lit 2)

@[reducible] noncomputable def ec21138_6743_1_303 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_290 (nat_lit 10)

@[reducible] noncomputable def ec21138_6743_1_304 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_290 (nat_lit 7)

@[reducible] noncomputable def ec21138_6743_1_305 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_286 (nat_lit 5)

@[reducible] noncomputable def ec21138_6743_1_306 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_290 (nat_lit 3)

@[reducible] noncomputable def ec21138_6743_1_307 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_287 (nat_lit 7)

@[reducible] noncomputable def ec21138_6743_1_308 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_290 (nat_lit 8)

@[reducible] noncomputable def ec21138_6743_1_309 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_290 (nat_lit 5)

@[reducible] noncomputable def ec21138_6743_1_310 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_287 (nat_lit 8)

@[reducible] noncomputable def ec21138_6743_1_311 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_287 (nat_lit 6)

@[reducible] noncomputable def ec21138_6743_1_312 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_288 (nat_lit 5)

@[reducible] noncomputable def ec21138_6743_1_313 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_287 (nat_lit 9)

@[reducible] noncomputable def ec21138_6743_1_314 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_288 (nat_lit 6)

@[reducible] noncomputable def ec21138_6743_1_315 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_287 (nat_lit 10)

@[reducible] noncomputable def ec21138_6743_1_316 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_290 (nat_lit 9)

@[reducible] noncomputable def ec21138_6743_1_317 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_288 (nat_lit 4)

@[reducible] noncomputable def ec21138_6743_1_318 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_287 (nat_lit 3)

@[reducible] noncomputable def ec21138_6743_1_327 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) (ec21138_6743_1_80 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) ec21138_6743_1_133 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_46 ec21138_6743_1_119) ec21138_6743_1_135)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_22 ec21138_6743_1_138) ec21138_6743_1_128)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_46 ec21138_6743_1_137) ec21138_6743_1_123)) ec21138_6743_1_140))

@[reducible] noncomputable def ec21138_6743_1_328 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 2) (ec21138_6743_1_80 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) ec21138_6743_1_140 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_46 ec21138_6743_1_123) ec21138_6743_1_137)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_22 ec21138_6743_1_128) ec21138_6743_1_138)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_46 ec21138_6743_1_135) ec21138_6743_1_119)) ec21138_6743_1_133))

@[reducible] noncomputable def ec21138_6743_1_329 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_328 (nat_lit 6)

@[reducible] noncomputable def ec21138_6743_1_330 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_327 (nat_lit 3)

@[reducible] noncomputable def ec21138_6743_1_331 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_328 (nat_lit 3)

@[reducible] noncomputable def ec21138_6743_1_332 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_327 (nat_lit 6)

@[reducible] noncomputable def ec21138_6743_1_333 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_328 (nat_lit 9)

@[reducible] noncomputable def ec21138_6743_1_334 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6743_1_330

@[reducible] noncomputable def ec21138_6743_1_335 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6743_1_331

@[reducible] noncomputable def ec21138_6743_1_336 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6743_1_329

@[reducible] noncomputable def ec21138_6743_1_344 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  ec21138_6743_1_52 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 2) ec21138_6743_1_143) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_27 ec21138_6743_1_144) ec21138_6743_1_135)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_25 ec21138_6743_1_133) ec21138_6743_1_128)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_25 ec21138_6743_1_138) ec21138_6743_1_140)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_27 ec21138_6743_1_137) ec21138_6743_1_120)) ec21138_6743_1_126)

@[reducible] noncomputable def ec21138_6743_1_346 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_52 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 2) ec21138_6743_1_126) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_27 ec21138_6743_1_120) ec21138_6743_1_137)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_25 ec21138_6743_1_140) ec21138_6743_1_138)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_25 ec21138_6743_1_128) ec21138_6743_1_133)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_27 ec21138_6743_1_135) ec21138_6743_1_144)) ec21138_6743_1_143))

@[reducible] noncomputable def ec21138_6743_1_347 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) ec21138_6743_1_344

@[reducible] noncomputable def ec21138_6743_1_352 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_50 ec21138_6743_1_285) ec21138_6743_1_283)

@[reducible] noncomputable def ec21138_6743_1_353 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_346 ec21138_6743_1_329)

@[reducible] noncomputable def ec21138_6743_1_354 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 2) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 2) (ec21138_6743_1_346 ec21138_6743_1_331)

@[reducible] noncomputable def ec21138_7043_1_15 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 66))

@[reducible] noncomputable def ec21138_7043_1_16 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 12))

@[reducible] noncomputable def ec21138_7043_1_18 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 32))

@[reducible] noncomputable def ec21138_7043_1_21 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 9))

@[reducible] noncomputable def ec21138_7043_1_22 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 54))

@[reducible] noncomputable def ec21138_7043_1_23 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 30))

@[reducible] noncomputable def ec21138_7043_1_24 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 252))

@[reducible] noncomputable def ec21138_7043_1_25 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 60))

@[reducible] noncomputable def ec21138_7043_1_27 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 4))

@[reducible] noncomputable def ec21138_7043_1_28 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 120))

@[reducible] noncomputable def ec21138_7043_1_29 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 5))

@[reducible] noncomputable def ec21138_7043_1_31 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 8))

@[reducible] noncomputable def ec21138_7043_1_32 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 11))

@[reducible] noncomputable def ec21138_7043_1_33 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 7))

@[reducible] noncomputable def ec21138_7043_1_34 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 72))

@[reducible] noncomputable def ec21138_7043_1_35 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 45))

@[reducible] noncomputable def ec21138_7043_1_36 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 210))

@[reducible] noncomputable def ec21138_7043_1_37 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 50))

@[reducible] noncomputable def ec21138_7043_1_38 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 15))

@[reducible] noncomputable def ec21138_7043_1_39 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 2))

@[reducible] noncomputable def ec21138_7043_1_41 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 36))

@[reducible] noncomputable def ec21138_7043_1_43 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 225))

@[reducible] noncomputable def ec21138_7043_1_44 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 3))

@[reducible] noncomputable def ec21138_7043_1_45 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 42))

@[reducible] noncomputable def ec21138_7043_1_46 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 10))

@[reducible] noncomputable def ec21138_7043_1_47 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 1728)))

@[reducible] noncomputable def ec21138_7043_1_50 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 144)))

@[reducible] noncomputable def ec21138_7043_1_53 :
    Real → Real → Real :=
  ec21138_7043_1_13 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec21138_7043_1_60 :
    Real → Real → Real :=
  fun (t : Real) ↦ ec21138_7043_1_59 t

@[reducible] noncomputable def ec21138_7043_1_62 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 6) (ec21138_7043_1_48 (nat_lit 3) (@ec21138_7043_1_58 (nat_lit 3)))

@[reducible] noncomputable def ec21138_7043_1_63 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 6) (ec21138_7043_1_48 (nat_lit 2) (@ec21138_7043_1_58 (nat_lit 2)))

@[reducible] noncomputable def ec21138_7043_1_64 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 6) (ec21138_7043_1_48 (nat_lit 4) (@ec21138_7043_1_58 (nat_lit 4)))

@[reducible] noncomputable def ec21138_7043_1_65 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 6) (ec21138_7043_1_48 (nat_lit 1) (@ec21138_7043_1_58 (nat_lit 1)))

@[reducible] noncomputable def ec21138_7043_1_66 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 6) (ec21138_7043_1_48 (nat_lit 0) (@ec21138_7043_1_58 (nat_lit 0)))

@[reducible] noncomputable def ec21138_7043_1_67 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) ec21138_7043_1_66

@[reducible] noncomputable def ec21138_7043_1_68 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) ec21138_7043_1_63

@[reducible] noncomputable def ec21138_7043_1_69 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 6) (ec21138_7043_1_48 (nat_lit 5) (@ec21138_7043_1_58 (nat_lit 5))))

@[reducible] noncomputable def ec21138_7043_1_70 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) ec21138_7043_1_65

@[reducible] noncomputable def ec21138_7043_1_71 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) ec21138_7043_1_64

@[reducible] noncomputable def ec21138_7043_1_72 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_66

@[reducible] noncomputable def ec21138_7043_1_73 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_64

@[reducible] noncomputable def ec21138_7043_1_74 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) ec21138_7043_1_62

@[reducible] noncomputable def ec21138_7043_1_75 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_63

@[reducible] noncomputable def ec21138_7043_1_76 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_68 (nat_lit 2)

@[reducible] noncomputable def ec21138_7043_1_77 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_68 (nat_lit 5)

@[reducible] noncomputable def ec21138_7043_1_78 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_67 (nat_lit 6)

@[reducible] noncomputable def ec21138_7043_1_79 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_70 (nat_lit 9)

@[reducible] noncomputable def ec21138_7043_1_80 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_74 (nat_lit 11)

@[reducible] noncomputable def ec21138_7043_1_81 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_70 (nat_lit 10)

@[reducible] noncomputable def ec21138_7043_1_82 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_70 (nat_lit 2)

@[reducible] noncomputable def ec21138_7043_1_83 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_68 (nat_lit 4)

@[reducible] noncomputable def ec21138_7043_1_84 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_70 (nat_lit 8)

@[reducible] noncomputable def ec21138_7043_1_85 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_70 (nat_lit 4)

@[reducible] noncomputable def ec21138_7043_1_86 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_74 (nat_lit 3)

@[reducible] noncomputable def ec21138_7043_1_87 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_74 (nat_lit 5)

@[reducible] noncomputable def ec21138_7043_1_88 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_68 (nat_lit 11)

@[reducible] noncomputable def ec21138_7043_1_89 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_74 (nat_lit 6)

@[reducible] noncomputable def ec21138_7043_1_90 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_67 (nat_lit 8)

@[reducible] noncomputable def ec21138_7043_1_91 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_68 (nat_lit 10)

@[reducible] noncomputable def ec21138_7043_1_92 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_67 (nat_lit 4)

@[reducible] noncomputable def ec21138_7043_1_93 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_74 (nat_lit 4)

@[reducible] noncomputable def ec21138_7043_1_94 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_67 (nat_lit 10)

@[reducible] noncomputable def ec21138_7043_1_95 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_68 (nat_lit 9)

@[reducible] noncomputable def ec21138_7043_1_96 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_70 (nat_lit 3)

@[reducible] noncomputable def ec21138_7043_1_97 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_67 (nat_lit 2)

@[reducible] noncomputable def ec21138_7043_1_98 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_74 (nat_lit 9)

@[reducible] noncomputable def ec21138_7043_1_99 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_67 (nat_lit 9)

@[reducible] noncomputable def ec21138_7043_1_100 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_67 (nat_lit 5)

@[reducible] noncomputable def ec21138_7043_1_101 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_70 (nat_lit 6)

@[reducible] noncomputable def ec21138_7043_1_102 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_74 (nat_lit 7)

@[reducible] noncomputable def ec21138_7043_1_103 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_74 (nat_lit 10)

@[reducible] noncomputable def ec21138_7043_1_104 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_70 (nat_lit 7)

@[reducible] noncomputable def ec21138_7043_1_105 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_68 (nat_lit 3)

@[reducible] noncomputable def ec21138_7043_1_106 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_74 (nat_lit 8)

@[reducible] noncomputable def ec21138_7043_1_107 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_68 (nat_lit 6)

@[reducible] noncomputable def ec21138_7043_1_108 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_70 (nat_lit 5)

@[reducible] noncomputable def ec21138_7043_1_109 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_68 (nat_lit 7)

@[reducible] noncomputable def ec21138_7043_1_110 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_70 (nat_lit 11)

@[reducible] noncomputable def ec21138_7043_1_111 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_67 (nat_lit 11)

@[reducible] noncomputable def ec21138_7043_1_112 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_68 (nat_lit 8)

@[reducible] noncomputable def ec21138_7043_1_113 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_67 (nat_lit 7)

@[reducible] noncomputable def ec21138_7043_1_114 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_67 (nat_lit 3)

@[reducible] noncomputable def ec21138_7043_1_115 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_74 (nat_lit 2)

@[reducible] noncomputable def ec21138_7043_1_116 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_71 (nat_lit 5))

@[reducible] noncomputable def ec21138_7043_1_117 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_71 (nat_lit 6))

@[reducible] noncomputable def ec21138_7043_1_118 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_71 (nat_lit 9))

@[reducible] noncomputable def ec21138_7043_1_119 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_71 (nat_lit 10))

@[reducible] noncomputable def ec21138_7043_1_120 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_71 (nat_lit 3))

@[reducible] noncomputable def ec21138_7043_1_121 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_71 (nat_lit 1))

@[reducible] noncomputable def ec21138_7043_1_122 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_71 (nat_lit 4))

@[reducible] noncomputable def ec21138_7043_1_123 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_71 (nat_lit 7))

@[reducible] noncomputable def ec21138_7043_1_124 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_71 (nat_lit 2))

@[reducible] noncomputable def ec21138_7043_1_125 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_71 (nat_lit 8))

@[reducible] noncomputable def ec21138_7043_1_126 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1_53 (ec21138_7043_1_61 m (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))

@[reducible] noncomputable def ec21138_7043_1_127 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1_53 (ec21138_7043_1_61 m (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))

@[reducible] noncomputable def ec21138_7043_1_128 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1_53 (ec21138_7043_1_61 m (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))

@[reducible] noncomputable def ec21138_7043_1_129 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1_53 (ec21138_7043_1_61 m ec21138_7043_1_26)

@[reducible] noncomputable def ec21138_7043_1_130 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1_53 (ec21138_7043_1_61 m ec21138_7043_1_30)

@[reducible] noncomputable def ec21138_7043_1_131 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1_53 (ec21138_7043_1_61 m ec21138_7043_1_42)

@[reducible] noncomputable def ec21138_7043_1_132 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1_53 (ec21138_7043_1_61 m (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))

@[reducible] noncomputable def ec21138_7043_1_133 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1_53 (ec21138_7043_1_61 m ec21138_7043_1_20)

@[reducible] noncomputable def ec21138_7043_1_134 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1_53 (ec21138_7043_1_61 m (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))

@[reducible] noncomputable def ec21138_7043_1_135 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1_53 (ec21138_7043_1_61 m ec21138_7043_1_19)

@[reducible] noncomputable def ec21138_7043_1_136 :
    Real → Real :=
  ec21138_7043_1_59 (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) ec21138_7043_1_55 (@Nat.instAtLeastTwoHAddOfNat ec21138_7043_1_26 (@Nat.instNeZeroSucc ec21138_7043_1_20))))

@[reducible] noncomputable def ec21138_7043_1_137 :
    Real → Real :=
  ec21138_7043_1_59 (@OfNat.ofNat.{0} Real (nat_lit 210) (@instOfNatAtLeastTwo.{0} Real (nat_lit 210) ec21138_7043_1_55 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 209) (instOfNatNat (nat_lit 209))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 208) (instOfNatNat (nat_lit 208)))))))

@[reducible] noncomputable def ec21138_7043_1_138 :
    Real → Real :=
  ec21138_7043_1_59 (@OfNat.ofNat.{0} Real (nat_lit 45) (@instOfNatAtLeastTwo.{0} Real (nat_lit 45) ec21138_7043_1_55 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 44) (instOfNatNat (nat_lit 44))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 43) (instOfNatNat (nat_lit 43)))))))

@[reducible] noncomputable def ec21138_7043_1_139 :
    Real → Real :=
  ec21138_7043_1_59 (@OfNat.ofNat.{0} Real (nat_lit 120) (@instOfNatAtLeastTwo.{0} Real (nat_lit 120) ec21138_7043_1_55 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 119) (instOfNatNat (nat_lit 119))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 118) (instOfNatNat (nat_lit 118)))))))

@[reducible] noncomputable def ec21138_7043_1_140 :
    Real → Real :=
  ec21138_7043_1_59 (@OfNat.ofNat.{0} Real (nat_lit 252) (@instOfNatAtLeastTwo.{0} Real (nat_lit 252) ec21138_7043_1_55 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 251) (instOfNatNat (nat_lit 251))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 250) (instOfNatNat (nat_lit 250)))))))

@[reducible] noncomputable def ec21138_7043_1_142 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_39 ec21138_7043_1_66) ec21138_7043_1_65)

@[reducible] noncomputable def ec21138_7043_1_143 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_39 ec21138_7043_1_63) ec21138_7043_1_62)

@[reducible] noncomputable def ec21138_7043_1_144 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_73 ec21138_7043_1_65) (ec21138_7043_1_69 ec21138_7043_1_62)

@[reducible] noncomputable def ec21138_7043_1_145 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_73 ec21138_7043_1_66) (ec21138_7043_1_69 ec21138_7043_1_63)

@[reducible] noncomputable def ec21138_7043_1_146 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) ec21138_7043_1_145

@[reducible] noncomputable def ec21138_7043_1_147 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) ec21138_7043_1_144

@[reducible] noncomputable def ec21138_7043_1_148 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_50 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_32 ec21138_7043_1_66) ec21138_7043_1_91) ec21138_7043_1_62) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_15 ec21138_7043_1_66) ec21138_7043_1_77) ec21138_7043_1_89)) (ec21138_7043_1_72 ec21138_7043_1_80)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_65 ec21138_7043_1_88)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_15 ec21138_7043_1_65) ec21138_7043_1_107) ec21138_7043_1_87)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_32 ec21138_7043_1_65) ec21138_7043_1_63) ec21138_7043_1_103))

@[reducible] noncomputable def ec21138_7043_1_149 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_50 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_32 ec21138_7043_1_63) ec21138_7043_1_94) ec21138_7043_1_65) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_15 ec21138_7043_1_63) ec21138_7043_1_100) ec21138_7043_1_101)) (ec21138_7043_1_75 ec21138_7043_1_110)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_62 ec21138_7043_1_111)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_15 ec21138_7043_1_62) ec21138_7043_1_78) ec21138_7043_1_108)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_32 ec21138_7043_1_62) ec21138_7043_1_66) ec21138_7043_1_81))

@[reducible] noncomputable def ec21138_7043_1_150 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_50 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_46 ec21138_7043_1_97) ec21138_7043_1_95) ec21138_7043_1_62) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_23 ec21138_7043_1_97) ec21138_7043_1_83) ec21138_7043_1_89)) (ec21138_7043_1_142 ec21138_7043_1_91)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_34 ec21138_7043_1_66) ec21138_7043_1_65) ec21138_7043_1_77) ec21138_7043_1_87)) (ec21138_7043_1_142 ec21138_7043_1_103)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_23 ec21138_7043_1_82) ec21138_7043_1_107) ec21138_7043_1_93)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_46 ec21138_7043_1_82) ec21138_7043_1_63) ec21138_7043_1_98))

@[reducible] noncomputable def ec21138_7043_1_151 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_50 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_46 ec21138_7043_1_76) ec21138_7043_1_99) ec21138_7043_1_65) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_23 ec21138_7043_1_76) ec21138_7043_1_92) ec21138_7043_1_101)) (ec21138_7043_1_143 ec21138_7043_1_94)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_34 ec21138_7043_1_63) ec21138_7043_1_62) ec21138_7043_1_100) ec21138_7043_1_108)) (ec21138_7043_1_143 ec21138_7043_1_81)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_23 ec21138_7043_1_115) ec21138_7043_1_78) ec21138_7043_1_85)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_46 ec21138_7043_1_115) ec21138_7043_1_66) ec21138_7043_1_79))

@[reducible] noncomputable def ec21138_7043_1_152 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_50 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_21 ec21138_7043_1_114) ec21138_7043_1_112) ec21138_7043_1_62) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_16 ec21138_7043_1_114) ec21138_7043_1_105) ec21138_7043_1_89)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_44 ec21138_7043_1_97) ec21138_7043_1_65) ec21138_7043_1_95)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_22 ec21138_7043_1_97) ec21138_7043_1_65) ec21138_7043_1_83) ec21138_7043_1_87)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_22 ec21138_7043_1_66) ec21138_7043_1_82) ec21138_7043_1_77) ec21138_7043_1_93)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_44 ec21138_7043_1_66) ec21138_7043_1_82) ec21138_7043_1_98)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_16 ec21138_7043_1_96) ec21138_7043_1_107) ec21138_7043_1_86)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_21 ec21138_7043_1_96) ec21138_7043_1_63) ec21138_7043_1_106))

@[reducible] noncomputable def ec21138_7043_1_153 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_50 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_21 ec21138_7043_1_105) ec21138_7043_1_90) ec21138_7043_1_65) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_16 ec21138_7043_1_105) ec21138_7043_1_114) ec21138_7043_1_101)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_44 ec21138_7043_1_76) ec21138_7043_1_62) ec21138_7043_1_99)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_22 ec21138_7043_1_76) ec21138_7043_1_62) ec21138_7043_1_92) ec21138_7043_1_108)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_22 ec21138_7043_1_63) ec21138_7043_1_115) ec21138_7043_1_100) ec21138_7043_1_85)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_44 ec21138_7043_1_63) ec21138_7043_1_115) ec21138_7043_1_79)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_16 ec21138_7043_1_86) ec21138_7043_1_78) ec21138_7043_1_96)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_21 ec21138_7043_1_86) ec21138_7043_1_66) ec21138_7043_1_84))

@[reducible] noncomputable def ec21138_7043_1_154 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_50 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_31 ec21138_7043_1_83) ec21138_7043_1_113) ec21138_7043_1_65) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_27 ec21138_7043_1_83) ec21138_7043_1_97) ec21138_7043_1_101)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_27 ec21138_7043_1_105) ec21138_7043_1_62) ec21138_7043_1_90)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_18 ec21138_7043_1_105) ec21138_7043_1_62) ec21138_7043_1_114) ec21138_7043_1_108)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_25 ec21138_7043_1_76) ec21138_7043_1_115) ec21138_7043_1_92) ec21138_7043_1_85)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_18 ec21138_7043_1_63) ec21138_7043_1_86) ec21138_7043_1_100) ec21138_7043_1_96)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_27 ec21138_7043_1_63) ec21138_7043_1_86) ec21138_7043_1_84)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_27 ec21138_7043_1_93) ec21138_7043_1_78) ec21138_7043_1_82)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_31 ec21138_7043_1_93) ec21138_7043_1_66) ec21138_7043_1_104))

@[reducible] noncomputable def ec21138_7043_1_155 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_50 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_31 ec21138_7043_1_92) ec21138_7043_1_109) ec21138_7043_1_62) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_27 ec21138_7043_1_92) ec21138_7043_1_76) ec21138_7043_1_89)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_27 ec21138_7043_1_114) ec21138_7043_1_65) ec21138_7043_1_112)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_18 ec21138_7043_1_114) ec21138_7043_1_65) ec21138_7043_1_105) ec21138_7043_1_87)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_25 ec21138_7043_1_97) ec21138_7043_1_82) ec21138_7043_1_83) ec21138_7043_1_93)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_18 ec21138_7043_1_66) ec21138_7043_1_96) ec21138_7043_1_77) ec21138_7043_1_86)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_27 ec21138_7043_1_66) ec21138_7043_1_96) ec21138_7043_1_106)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_27 ec21138_7043_1_85) ec21138_7043_1_107) ec21138_7043_1_115)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_31 ec21138_7043_1_85) ec21138_7043_1_63) ec21138_7043_1_102))

@[reducible] noncomputable def ec21138_7043_1_156 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_50 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_33 ec21138_7043_1_100) ec21138_7043_1_107) ec21138_7043_1_62) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_100 ec21138_7043_1_63) ec21138_7043_1_89)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_29 ec21138_7043_1_92) ec21138_7043_1_65) ec21138_7043_1_109)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_38 ec21138_7043_1_92) ec21138_7043_1_65) ec21138_7043_1_76) ec21138_7043_1_87)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_37 ec21138_7043_1_114) ec21138_7043_1_82) ec21138_7043_1_105) ec21138_7043_1_93)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_37 ec21138_7043_1_97) ec21138_7043_1_96) ec21138_7043_1_83) ec21138_7043_1_86)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_38 ec21138_7043_1_66) ec21138_7043_1_85) ec21138_7043_1_77) ec21138_7043_1_115)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_29 ec21138_7043_1_66) ec21138_7043_1_85) ec21138_7043_1_102)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_108 ec21138_7043_1_107) ec21138_7043_1_62)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_33 ec21138_7043_1_108) ec21138_7043_1_63) ec21138_7043_1_89))

@[reducible] noncomputable def ec21138_7043_1_157 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_50 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_33 ec21138_7043_1_77) ec21138_7043_1_78) ec21138_7043_1_65) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_77 ec21138_7043_1_66) ec21138_7043_1_101)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_29 ec21138_7043_1_83) ec21138_7043_1_62) ec21138_7043_1_113)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_38 ec21138_7043_1_83) ec21138_7043_1_62) ec21138_7043_1_97) ec21138_7043_1_108)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_37 ec21138_7043_1_105) ec21138_7043_1_115) ec21138_7043_1_114) ec21138_7043_1_85)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_37 ec21138_7043_1_76) ec21138_7043_1_86) ec21138_7043_1_92) ec21138_7043_1_96)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_38 ec21138_7043_1_63) ec21138_7043_1_93) ec21138_7043_1_100) ec21138_7043_1_82)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_29 ec21138_7043_1_63) ec21138_7043_1_93) ec21138_7043_1_104)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_87 ec21138_7043_1_78) ec21138_7043_1_65)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_33 ec21138_7043_1_87) ec21138_7043_1_66) ec21138_7043_1_101))

@[reducible] noncomputable def ec21138_7043_1_158 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_50 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_45 ec21138_7043_1_107) ec21138_7043_1_100) ec21138_7043_1_65) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_107 ec21138_7043_1_101)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_45 ec21138_7043_1_77) ec21138_7043_1_62) ec21138_7043_1_78)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_41 ec21138_7043_1_77) ec21138_7043_1_62) ec21138_7043_1_66) ec21138_7043_1_108)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_43 ec21138_7043_1_83) ec21138_7043_1_115) ec21138_7043_1_97) ec21138_7043_1_85)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 400)) ec21138_7043_1_105) ec21138_7043_1_86) ec21138_7043_1_114) ec21138_7043_1_96)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_43 ec21138_7043_1_76) ec21138_7043_1_93) ec21138_7043_1_92) ec21138_7043_1_82)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_41 ec21138_7043_1_63) ec21138_7043_1_87) ec21138_7043_1_100) ec21138_7043_1_65)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_45 ec21138_7043_1_63) ec21138_7043_1_87) ec21138_7043_1_101)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_89 ec21138_7043_1_78)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_45 ec21138_7043_1_89) ec21138_7043_1_66) ec21138_7043_1_108))

@[reducible] noncomputable def ec21138_7043_1_159 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_23 ec21138_7043_1_158

@[reducible] noncomputable def ec21138_7043_1_160 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_124 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_119 (ec21138_7043_1_47 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_111 ec21138_7043_1_65) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_32 ec21138_7043_1_78) ec21138_7043_1_101)) (ec21138_7043_1_72 ec21138_7043_1_110)))) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_118 (ec21138_7043_1_46 ec21138_7043_1_149)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_125 (ec21138_7043_1_35 ec21138_7043_1_151)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_123 (ec21138_7043_1_28 ec21138_7043_1_153)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_117 (ec21138_7043_1_36 ec21138_7043_1_154)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_116 (ec21138_7043_1_24 ec21138_7043_1_157)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_122 ec21138_7043_1_159) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_120 (ec21138_7043_1_28 ec21138_7043_1_156)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_124 (ec21138_7043_1_35 ec21138_7043_1_155)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_121 (ec21138_7043_1_46 ec21138_7043_1_152)) (ec21138_7043_1_69 ec21138_7043_1_150))))))))))))))))))))) (ec21138_7043_1_69 (ec21138_7043_1_39 (ec21138_7043_1_73 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_119 ec21138_7043_1_149) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_118 (ec21138_7043_1_46 ec21138_7043_1_151)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_125 (ec21138_7043_1_35 ec21138_7043_1_153)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_123 (ec21138_7043_1_28 ec21138_7043_1_154)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_117 (ec21138_7043_1_36 ec21138_7043_1_157)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_116 (ec21138_7043_1_41 ec21138_7043_1_158)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_122 (ec21138_7043_1_36 ec21138_7043_1_156)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_120 (ec21138_7043_1_28 ec21138_7043_1_155)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_124 (ec21138_7043_1_35 ec21138_7043_1_152)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_121 (ec21138_7043_1_46 ec21138_7043_1_150)) (ec21138_7043_1_69 ec21138_7043_1_148)))))))))))))))))))))))

@[reducible] noncomputable def ec21138_7043_1_161 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) ec21138_7043_1_160

@[reducible] noncomputable def ec21138_7043_1_162 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1_161 (ec21138_7043_1_69 (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_119 ec21138_7043_1_151) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_118 (ec21138_7043_1_46 ec21138_7043_1_153)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_125 (ec21138_7043_1_35 ec21138_7043_1_154)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_123 (ec21138_7043_1_28 ec21138_7043_1_157)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_117 ec21138_7043_1_159) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_116 (ec21138_7043_1_24 ec21138_7043_1_156)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_122 (ec21138_7043_1_36 ec21138_7043_1_155)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_120 (ec21138_7043_1_28 ec21138_7043_1_152)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_124 (ec21138_7043_1_35 ec21138_7043_1_150)) (ec21138_7043_1_69 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1_121 (ec21138_7043_1_46 ec21138_7043_1_148)) (ec21138_7043_1_69 (ec21138_7043_1_47 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1_88 ec21138_7043_1_62) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1_32 ec21138_7043_1_107) ec21138_7043_1_89)) (ec21138_7043_1_75 ec21138_7043_1_80)))))))))))))))))))))))))

@[reducible] noncomputable def ec21138_7043_1g1_17 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 11))

@[reducible] noncomputable def ec21138_7043_1g1_18 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 9))

@[reducible] noncomputable def ec21138_7043_1g1_19 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 30))

@[reducible] noncomputable def ec21138_7043_1g1_20 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 45))

@[reducible] noncomputable def ec21138_7043_1g1_21 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 252))

@[reducible] noncomputable def ec21138_7043_1g1_22 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 60))

@[reducible] noncomputable def ec21138_7043_1g1_23 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 4))

@[reducible] noncomputable def ec21138_7043_1g1_24 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 5))

@[reducible] noncomputable def ec21138_7043_1g1_25 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 66))

@[reducible] noncomputable def ec21138_7043_1g1_26 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 8))

@[reducible] noncomputable def ec21138_7043_1g1_27 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 7))

@[reducible] noncomputable def ec21138_7043_1g1_29 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 120))

@[reducible] noncomputable def ec21138_7043_1g1_31 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 210))

@[reducible] noncomputable def ec21138_7043_1g1_32 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 12))

@[reducible] noncomputable def ec21138_7043_1g1_34 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 54))

@[reducible] noncomputable def ec21138_7043_1g1_35 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 15))

@[reducible] noncomputable def ec21138_7043_1g1_37 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 225))

@[reducible] noncomputable def ec21138_7043_1g1_40 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 72))

@[reducible] noncomputable def ec21138_7043_1g1_41 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 50))

@[reducible] noncomputable def ec21138_7043_1g1_42 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 42))

@[reducible] noncomputable def ec21138_7043_1g1_44 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 36))

@[reducible] noncomputable def ec21138_7043_1g1_45 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 228))

@[reducible] noncomputable def ec21138_7043_1g1_46 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 2))

@[reducible] noncomputable def ec21138_7043_1g1_47 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 3))

@[reducible] noncomputable def ec21138_7043_1g1_48 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 10))

@[reducible] noncomputable def ec21138_7043_1g1_49 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 32))

@[reducible] noncomputable def ec21138_7043_1g1_51 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 1728)))

@[reducible] noncomputable def ec21138_7043_1g1_53 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 144)))

@[reducible] noncomputable def ec21138_7043_1g1_56 :
    Real → Real → Real :=
  ec21138_7043_1g1_16 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec21138_7043_1g1_63 :
    Real → Real → Real :=
  fun (t : Real) ↦ ec21138_7043_1g1_61 t

@[reducible] noncomputable def ec21138_7043_1g1_66 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 6) (ec21138_7043_1g1_54 (nat_lit 4) (@ec21138_7043_1g1_60 (nat_lit 4)))

@[reducible] noncomputable def ec21138_7043_1g1_67 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 6) (ec21138_7043_1g1_54 (nat_lit 3) (@ec21138_7043_1g1_60 (nat_lit 3)))

@[reducible] noncomputable def ec21138_7043_1g1_68 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 6) (ec21138_7043_1g1_54 (nat_lit 2) (@ec21138_7043_1g1_60 (nat_lit 2)))

@[reducible] noncomputable def ec21138_7043_1g1_69 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 6) (ec21138_7043_1g1_54 (nat_lit 5) (@ec21138_7043_1g1_60 (nat_lit 5)))

@[reducible] noncomputable def ec21138_7043_1g1_70 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 6) (ec21138_7043_1g1_54 (nat_lit 0) (@ec21138_7043_1g1_60 (nat_lit 0)))

@[reducible] noncomputable def ec21138_7043_1g1_71 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) ec21138_7043_1g1_70

@[reducible] noncomputable def ec21138_7043_1g1_72 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_66

@[reducible] noncomputable def ec21138_7043_1g1_73 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_70

@[reducible] noncomputable def ec21138_7043_1g1_74 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) ec21138_7043_1g1_67

@[reducible] noncomputable def ec21138_7043_1g1_75 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) ec21138_7043_1g1_66

@[reducible] noncomputable def ec21138_7043_1g1_76 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) ec21138_7043_1g1_68

@[reducible] noncomputable def ec21138_7043_1g1_77 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) ec21138_7043_1g1_69

@[reducible] noncomputable def ec21138_7043_1g1_78 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_68

@[reducible] noncomputable def ec21138_7043_1g1_79 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 6) (ec21138_7043_1g1_54 (nat_lit 1) (@ec21138_7043_1g1_60 (nat_lit 1))))

@[reducible] noncomputable def ec21138_7043_1g1_80 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_67

@[reducible] noncomputable def ec21138_7043_1g1_81 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_75 (nat_lit 8)

@[reducible] noncomputable def ec21138_7043_1g1_82 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_77 (nat_lit 2)

@[reducible] noncomputable def ec21138_7043_1g1_83 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_77 (nat_lit 6)

@[reducible] noncomputable def ec21138_7043_1g1_84 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_76 (nat_lit 4)

@[reducible] noncomputable def ec21138_7043_1g1_85 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_77 (nat_lit 5)

@[reducible] noncomputable def ec21138_7043_1g1_86 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_75 (nat_lit 10)

@[reducible] noncomputable def ec21138_7043_1g1_87 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_74 (nat_lit 7)

@[reducible] noncomputable def ec21138_7043_1g1_88 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_75 (nat_lit 4)

@[reducible] noncomputable def ec21138_7043_1g1_89 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_74 (nat_lit 3)

@[reducible] noncomputable def ec21138_7043_1g1_90 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_76 (nat_lit 11)

@[reducible] noncomputable def ec21138_7043_1g1_91 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_74 (nat_lit 5)

@[reducible] noncomputable def ec21138_7043_1g1_92 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_76 (nat_lit 10)

@[reducible] noncomputable def ec21138_7043_1g1_93 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_75 (nat_lit 5)

@[reducible] noncomputable def ec21138_7043_1g1_94 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_75 (nat_lit 7)

@[reducible] noncomputable def ec21138_7043_1g1_95 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_75 (nat_lit 3)

@[reducible] noncomputable def ec21138_7043_1g1_96 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_74 (nat_lit 4)

@[reducible] noncomputable def ec21138_7043_1g1_97 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_77 (nat_lit 9)

@[reducible] noncomputable def ec21138_7043_1g1_98 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_77 (nat_lit 3)

@[reducible] noncomputable def ec21138_7043_1g1_99 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_75 (nat_lit 6)

@[reducible] noncomputable def ec21138_7043_1g1_100 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_75 (nat_lit 11)

@[reducible] noncomputable def ec21138_7043_1g1_101 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_75 (nat_lit 9)

@[reducible] noncomputable def ec21138_7043_1g1_102 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_77 (nat_lit 7)

@[reducible] noncomputable def ec21138_7043_1g1_103 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_74 (nat_lit 11)

@[reducible] noncomputable def ec21138_7043_1g1_104 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_76 (nat_lit 2)

@[reducible] noncomputable def ec21138_7043_1g1_105 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_76 (nat_lit 9)

@[reducible] noncomputable def ec21138_7043_1g1_106 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_74 (nat_lit 10)

@[reducible] noncomputable def ec21138_7043_1g1_107 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_77 (nat_lit 10)

@[reducible] noncomputable def ec21138_7043_1g1_108 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_76 (nat_lit 3)

@[reducible] noncomputable def ec21138_7043_1g1_109 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_74 (nat_lit 8)

@[reducible] noncomputable def ec21138_7043_1g1_110 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_74 (nat_lit 9)

@[reducible] noncomputable def ec21138_7043_1g1_111 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_75 (nat_lit 2)

@[reducible] noncomputable def ec21138_7043_1g1_112 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_74 (nat_lit 6)

@[reducible] noncomputable def ec21138_7043_1g1_113 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_77 (nat_lit 11)

@[reducible] noncomputable def ec21138_7043_1g1_114 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_77 (nat_lit 4)

@[reducible] noncomputable def ec21138_7043_1g1_115 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_76 (nat_lit 5)

@[reducible] noncomputable def ec21138_7043_1g1_116 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_76 (nat_lit 7)

@[reducible] noncomputable def ec21138_7043_1g1_117 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_77 (nat_lit 8)

@[reducible] noncomputable def ec21138_7043_1g1_118 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_76 (nat_lit 6)

@[reducible] noncomputable def ec21138_7043_1g1_119 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_76 (nat_lit 8)

@[reducible] noncomputable def ec21138_7043_1g1_120 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_74 (nat_lit 2)

@[reducible] noncomputable def ec21138_7043_1g1_121 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_71 (nat_lit 8))

@[reducible] noncomputable def ec21138_7043_1g1_122 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_71 (nat_lit 10))

@[reducible] noncomputable def ec21138_7043_1g1_123 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_71 (nat_lit 9))

@[reducible] noncomputable def ec21138_7043_1g1_124 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_71 (nat_lit 3))

@[reducible] noncomputable def ec21138_7043_1g1_125 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_71 (nat_lit 2))

@[reducible] noncomputable def ec21138_7043_1g1_126 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_71 (nat_lit 7))

@[reducible] noncomputable def ec21138_7043_1g1_127 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_71 (nat_lit 1))

@[reducible] noncomputable def ec21138_7043_1g1_128 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_71 (nat_lit 4))

@[reducible] noncomputable def ec21138_7043_1g1_129 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_71 (nat_lit 5))

@[reducible] noncomputable def ec21138_7043_1g1_130 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_71 (nat_lit 6))

@[reducible] noncomputable def ec21138_7043_1g1_131 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1g1_56 (ec21138_7043_1g1_65 m ec21138_7043_1g1_39)

@[reducible] noncomputable def ec21138_7043_1g1_132 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1g1_56 (ec21138_7043_1g1_65 m ec21138_7043_1g1_33)

@[reducible] noncomputable def ec21138_7043_1g1_133 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1g1_56 (ec21138_7043_1g1_65 m (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))

@[reducible] noncomputable def ec21138_7043_1g1_134 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1g1_56 (ec21138_7043_1g1_65 m (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))

@[reducible] noncomputable def ec21138_7043_1g1_135 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1g1_56 (ec21138_7043_1g1_65 m ec21138_7043_1g1_50)

@[reducible] noncomputable def ec21138_7043_1g1_136 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1g1_56 (ec21138_7043_1g1_65 m (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))

@[reducible] noncomputable def ec21138_7043_1g1_137 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1g1_56 (ec21138_7043_1g1_65 m (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))

@[reducible] noncomputable def ec21138_7043_1g1_138 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1g1_56 (ec21138_7043_1g1_65 m ec21138_7043_1g1_36)

@[reducible] noncomputable def ec21138_7043_1g1_139 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1g1_56 (ec21138_7043_1g1_65 m ec21138_7043_1g1_38)

@[reducible] noncomputable def ec21138_7043_1g1_140 :
    Real → Real → Real :=
  fun (m : Real) ↦ ec21138_7043_1g1_56 (ec21138_7043_1g1_65 m (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))

@[reducible] noncomputable def ec21138_7043_1g1_141 :
    Real → Real :=
  ec21138_7043_1g1_61 (@OfNat.ofNat.{0} Real (nat_lit 45) (@instOfNatAtLeastTwo.{0} Real (nat_lit 45) ec21138_7043_1g1_59 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 44) (instOfNatNat (nat_lit 44))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 43) (instOfNatNat (nat_lit 43)))))))

@[reducible] noncomputable def ec21138_7043_1g1_142 :
    Real → Real :=
  ec21138_7043_1g1_61 (@OfNat.ofNat.{0} Real (nat_lit 120) (@instOfNatAtLeastTwo.{0} Real (nat_lit 120) ec21138_7043_1g1_59 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 119) (instOfNatNat (nat_lit 119))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 118) (instOfNatNat (nat_lit 118)))))))

@[reducible] noncomputable def ec21138_7043_1g1_143 :
    Real → Real :=
  ec21138_7043_1g1_61 (@OfNat.ofNat.{0} Real (nat_lit 252) (@instOfNatAtLeastTwo.{0} Real (nat_lit 252) ec21138_7043_1g1_59 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 251) (instOfNatNat (nat_lit 251))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 250) (instOfNatNat (nat_lit 250)))))))

@[reducible] noncomputable def ec21138_7043_1g1_144 :
    Real → Real :=
  ec21138_7043_1g1_61 (@OfNat.ofNat.{0} Real (nat_lit 210) (@instOfNatAtLeastTwo.{0} Real (nat_lit 210) ec21138_7043_1g1_59 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 209) (instOfNatNat (nat_lit 209))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 208) (instOfNatNat (nat_lit 208)))))))

@[reducible] noncomputable def ec21138_7043_1g1_145 :
    Real → Real :=
  ec21138_7043_1g1_61 (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) ec21138_7043_1g1_59 (@Nat.instAtLeastTwoHAddOfNat ec21138_7043_1g1_36 (@Nat.instNeZeroSucc ec21138_7043_1g1_33))))

@[reducible] noncomputable def ec21138_7043_1g1_147 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_46 ec21138_7043_1g1_68) ec21138_7043_1g1_67)

@[reducible] noncomputable def ec21138_7043_1g1_148 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_46 ec21138_7043_1g1_66) ec21138_7043_1g1_69)

@[reducible] noncomputable def ec21138_7043_1g1_149 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_73 ec21138_7043_1g1_68) (ec21138_7043_1g1_79 ec21138_7043_1g1_66))

@[reducible] noncomputable def ec21138_7043_1g1_150 :
    Nat → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_73 ec21138_7043_1g1_67) (ec21138_7043_1g1_79 ec21138_7043_1g1_69))

@[reducible] noncomputable def ec21138_7043_1g1_151 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_53 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_17 ec21138_7043_1g1_68) ec21138_7043_1g1_86) ec21138_7043_1g1_69) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_25 ec21138_7043_1g1_68) ec21138_7043_1g1_93) ec21138_7043_1g1_83)) (ec21138_7043_1g1_78 ec21138_7043_1g1_113)) (ec21138_7043_1g1_80 ec21138_7043_1g1_100)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_25 ec21138_7043_1g1_67) ec21138_7043_1g1_99) ec21138_7043_1g1_85)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_17 ec21138_7043_1g1_67) ec21138_7043_1g1_66) ec21138_7043_1g1_107))

@[reducible] noncomputable def ec21138_7043_1g1_152 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_53 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_17 ec21138_7043_1g1_66) ec21138_7043_1g1_92) ec21138_7043_1g1_67) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_25 ec21138_7043_1g1_66) ec21138_7043_1g1_115) ec21138_7043_1g1_112)) (ec21138_7043_1g1_72 ec21138_7043_1g1_103)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_69 ec21138_7043_1g1_90)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_25 ec21138_7043_1g1_69) ec21138_7043_1g1_118) ec21138_7043_1g1_91)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_17 ec21138_7043_1g1_69) ec21138_7043_1g1_68) ec21138_7043_1g1_106))

@[reducible] noncomputable def ec21138_7043_1g1_153 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_53 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_48 ec21138_7043_1g1_111) ec21138_7043_1g1_105) ec21138_7043_1g1_67) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_19 ec21138_7043_1g1_111) ec21138_7043_1g1_84) ec21138_7043_1g1_112)) (ec21138_7043_1g1_148 ec21138_7043_1g1_92)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_40 ec21138_7043_1g1_66) ec21138_7043_1g1_69) ec21138_7043_1g1_115) ec21138_7043_1g1_91)) (ec21138_7043_1g1_148 ec21138_7043_1g1_106)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_19 ec21138_7043_1g1_82) ec21138_7043_1g1_118) ec21138_7043_1g1_96)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_48 ec21138_7043_1g1_82) ec21138_7043_1g1_68) ec21138_7043_1g1_110))

@[reducible] noncomputable def ec21138_7043_1g1_154 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_53 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_48 ec21138_7043_1g1_104) ec21138_7043_1g1_101) ec21138_7043_1g1_69) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_19 ec21138_7043_1g1_104) ec21138_7043_1g1_88) ec21138_7043_1g1_83)) (ec21138_7043_1g1_147 ec21138_7043_1g1_86)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_40 ec21138_7043_1g1_68) ec21138_7043_1g1_67) ec21138_7043_1g1_93) ec21138_7043_1g1_85)) (ec21138_7043_1g1_147 ec21138_7043_1g1_107)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_19 ec21138_7043_1g1_120) ec21138_7043_1g1_99) ec21138_7043_1g1_114)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_48 ec21138_7043_1g1_120) ec21138_7043_1g1_66) ec21138_7043_1g1_97))

@[reducible] noncomputable def ec21138_7043_1g1_155 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_53 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_18 ec21138_7043_1g1_95) ec21138_7043_1g1_119) ec21138_7043_1g1_67) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_32 ec21138_7043_1g1_95) ec21138_7043_1g1_108) ec21138_7043_1g1_112)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_47 ec21138_7043_1g1_111) ec21138_7043_1g1_69) ec21138_7043_1g1_105)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_34 ec21138_7043_1g1_111) ec21138_7043_1g1_69) ec21138_7043_1g1_84) ec21138_7043_1g1_91)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_34 ec21138_7043_1g1_66) ec21138_7043_1g1_82) ec21138_7043_1g1_115) ec21138_7043_1g1_96)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_47 ec21138_7043_1g1_66) ec21138_7043_1g1_82) ec21138_7043_1g1_110)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_32 ec21138_7043_1g1_98) ec21138_7043_1g1_118) ec21138_7043_1g1_89)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_18 ec21138_7043_1g1_98) ec21138_7043_1g1_68) ec21138_7043_1g1_109))

@[reducible] noncomputable def ec21138_7043_1g1_156 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_53 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_18 ec21138_7043_1g1_108) ec21138_7043_1g1_81) ec21138_7043_1g1_69) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_32 ec21138_7043_1g1_108) ec21138_7043_1g1_95) ec21138_7043_1g1_83)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_47 ec21138_7043_1g1_104) ec21138_7043_1g1_67) ec21138_7043_1g1_101)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_34 ec21138_7043_1g1_104) ec21138_7043_1g1_67) ec21138_7043_1g1_88) ec21138_7043_1g1_85)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_34 ec21138_7043_1g1_68) ec21138_7043_1g1_120) ec21138_7043_1g1_93) ec21138_7043_1g1_114)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_47 ec21138_7043_1g1_68) ec21138_7043_1g1_120) ec21138_7043_1g1_97)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_32 ec21138_7043_1g1_89) ec21138_7043_1g1_99) ec21138_7043_1g1_98)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_18 ec21138_7043_1g1_89) ec21138_7043_1g1_66) ec21138_7043_1g1_117))

@[reducible] noncomputable def ec21138_7043_1g1_157 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_53 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_26 ec21138_7043_1g1_88) ec21138_7043_1g1_116) ec21138_7043_1g1_67) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_23 ec21138_7043_1g1_88) ec21138_7043_1g1_104) ec21138_7043_1g1_112)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_23 ec21138_7043_1g1_95) ec21138_7043_1g1_69) ec21138_7043_1g1_119)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_49 ec21138_7043_1g1_95) ec21138_7043_1g1_69) ec21138_7043_1g1_108) ec21138_7043_1g1_91)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_22 ec21138_7043_1g1_111) ec21138_7043_1g1_82) ec21138_7043_1g1_84) ec21138_7043_1g1_96)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_49 ec21138_7043_1g1_66) ec21138_7043_1g1_98) ec21138_7043_1g1_115) ec21138_7043_1g1_89)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_23 ec21138_7043_1g1_66) ec21138_7043_1g1_98) ec21138_7043_1g1_109)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_23 ec21138_7043_1g1_114) ec21138_7043_1g1_118) ec21138_7043_1g1_120)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_26 ec21138_7043_1g1_114) ec21138_7043_1g1_68) ec21138_7043_1g1_87))

@[reducible] noncomputable def ec21138_7043_1g1_158 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_53 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_26 ec21138_7043_1g1_84) ec21138_7043_1g1_94) ec21138_7043_1g1_69) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_23 ec21138_7043_1g1_84) ec21138_7043_1g1_111) ec21138_7043_1g1_83)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_23 ec21138_7043_1g1_108) ec21138_7043_1g1_67) ec21138_7043_1g1_81)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_49 ec21138_7043_1g1_108) ec21138_7043_1g1_67) ec21138_7043_1g1_95) ec21138_7043_1g1_85)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_22 ec21138_7043_1g1_104) ec21138_7043_1g1_120) ec21138_7043_1g1_88) ec21138_7043_1g1_114)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_49 ec21138_7043_1g1_68) ec21138_7043_1g1_89) ec21138_7043_1g1_93) ec21138_7043_1g1_98)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_23 ec21138_7043_1g1_68) ec21138_7043_1g1_89) ec21138_7043_1g1_117)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_23 ec21138_7043_1g1_96) ec21138_7043_1g1_99) ec21138_7043_1g1_82)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_26 ec21138_7043_1g1_96) ec21138_7043_1g1_66) ec21138_7043_1g1_102))

@[reducible] noncomputable def ec21138_7043_1g1_159 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_53 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_27 ec21138_7043_1g1_115) ec21138_7043_1g1_99) ec21138_7043_1g1_69) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_115 ec21138_7043_1g1_66) ec21138_7043_1g1_83)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_24 ec21138_7043_1g1_84) ec21138_7043_1g1_67) ec21138_7043_1g1_94)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_35 ec21138_7043_1g1_84) ec21138_7043_1g1_67) ec21138_7043_1g1_111) ec21138_7043_1g1_85)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_41 ec21138_7043_1g1_108) ec21138_7043_1g1_120) ec21138_7043_1g1_95) ec21138_7043_1g1_114)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_41 ec21138_7043_1g1_104) ec21138_7043_1g1_89) ec21138_7043_1g1_88) ec21138_7043_1g1_98)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_35 ec21138_7043_1g1_68) ec21138_7043_1g1_96) ec21138_7043_1g1_93) ec21138_7043_1g1_82)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_24 ec21138_7043_1g1_68) ec21138_7043_1g1_96) ec21138_7043_1g1_102)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_91 ec21138_7043_1g1_99) ec21138_7043_1g1_69)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_27 ec21138_7043_1g1_91) ec21138_7043_1g1_66) ec21138_7043_1g1_83))

@[reducible] noncomputable def ec21138_7043_1g1_160 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_53 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_27 ec21138_7043_1g1_93) ec21138_7043_1g1_118) ec21138_7043_1g1_67) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_93 ec21138_7043_1g1_68) ec21138_7043_1g1_112)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_24 ec21138_7043_1g1_88) ec21138_7043_1g1_69) ec21138_7043_1g1_116)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_35 ec21138_7043_1g1_88) ec21138_7043_1g1_69) ec21138_7043_1g1_104) ec21138_7043_1g1_91)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_41 ec21138_7043_1g1_95) ec21138_7043_1g1_82) ec21138_7043_1g1_108) ec21138_7043_1g1_96)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_41 ec21138_7043_1g1_111) ec21138_7043_1g1_98) ec21138_7043_1g1_84) ec21138_7043_1g1_89)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_35 ec21138_7043_1g1_66) ec21138_7043_1g1_114) ec21138_7043_1g1_115) ec21138_7043_1g1_120)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_24 ec21138_7043_1g1_66) ec21138_7043_1g1_114) ec21138_7043_1g1_87)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_85 ec21138_7043_1g1_118) ec21138_7043_1g1_67)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_27 ec21138_7043_1g1_85) ec21138_7043_1g1_68) ec21138_7043_1g1_112))

@[reducible] noncomputable def ec21138_7043_1g1_161 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_53 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_42 ec21138_7043_1g1_99) ec21138_7043_1g1_115) ec21138_7043_1g1_67) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_99 ec21138_7043_1g1_112)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_42 ec21138_7043_1g1_93) ec21138_7043_1g1_69) ec21138_7043_1g1_118)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_44 ec21138_7043_1g1_93) ec21138_7043_1g1_69) ec21138_7043_1g1_68) ec21138_7043_1g1_91)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_37 ec21138_7043_1g1_88) ec21138_7043_1g1_82) ec21138_7043_1g1_104) ec21138_7043_1g1_96)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 6) (nat_lit 400)) ec21138_7043_1g1_95) ec21138_7043_1g1_98) ec21138_7043_1g1_108) ec21138_7043_1g1_89)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_37 ec21138_7043_1g1_111) ec21138_7043_1g1_114) ec21138_7043_1g1_84) ec21138_7043_1g1_120)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_44 ec21138_7043_1g1_66) ec21138_7043_1g1_85) ec21138_7043_1g1_115) ec21138_7043_1g1_67)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_42 ec21138_7043_1g1_66) ec21138_7043_1g1_85) ec21138_7043_1g1_112)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_83 ec21138_7043_1g1_118)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_42 ec21138_7043_1g1_83) ec21138_7043_1g1_68) ec21138_7043_1g1_91))

@[reducible] noncomputable def ec21138_7043_1g1_162 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_19 ec21138_7043_1g1_161

@[reducible] noncomputable def ec21138_7043_1g1_163 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_122 (ec21138_7043_1g1_51 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_90 ec21138_7043_1g1_67) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_17 ec21138_7043_1g1_118) ec21138_7043_1g1_112)) (ec21138_7043_1g1_78 ec21138_7043_1g1_103)))) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_123 (ec21138_7043_1g1_48 ec21138_7043_1g1_152)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_121 (ec21138_7043_1g1_20 ec21138_7043_1g1_153)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_126 (ec21138_7043_1g1_29 ec21138_7043_1g1_155)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_130 (ec21138_7043_1g1_31 ec21138_7043_1g1_157)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_129 (ec21138_7043_1g1_21 ec21138_7043_1g1_160)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_128 ec21138_7043_1g1_162) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_124 (ec21138_7043_1g1_29 ec21138_7043_1g1_159)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_125 (ec21138_7043_1g1_20 ec21138_7043_1g1_158)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_127 (ec21138_7043_1g1_48 ec21138_7043_1g1_156)) (ec21138_7043_1g1_79 ec21138_7043_1g1_154)))))))))))))))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_122 ec21138_7043_1g1_153) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_123 (ec21138_7043_1g1_48 ec21138_7043_1g1_155)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_121 (ec21138_7043_1g1_20 ec21138_7043_1g1_157)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_126 (ec21138_7043_1g1_29 ec21138_7043_1g1_160)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_130 ec21138_7043_1g1_162) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_129 (ec21138_7043_1g1_21 ec21138_7043_1g1_159)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_128 (ec21138_7043_1g1_31 ec21138_7043_1g1_158)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_124 (ec21138_7043_1g1_29 ec21138_7043_1g1_156)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_125 (ec21138_7043_1g1_20 ec21138_7043_1g1_154)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_127 (ec21138_7043_1g1_48 ec21138_7043_1g1_151)) (ec21138_7043_1g1_79 (ec21138_7043_1g1_51 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) ec21138_7043_1g1_100 ec21138_7043_1g1_69) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 6) (ec21138_7043_1g1_17 ec21138_7043_1g1_99) ec21138_7043_1g1_83)) (ec21138_7043_1g1_72 ec21138_7043_1g1_113)))))))))))))))))))))))

@[reducible] noncomputable def ec21138_7043_1g1_164 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) → OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  @OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 6) ec21138_7043_1g1_163

@[reducible] noncomputable def ec21138_7043_1g1_165 :
    OAI.NumberTheory.Beal.Tactic.PackedRing.Expr (nat_lit 6) :=
  ec21138_7043_1g1_164 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 6) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_122 ec21138_7043_1g1_152) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_123 (ec21138_7043_1g1_48 ec21138_7043_1g1_153)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_121 (ec21138_7043_1g1_20 ec21138_7043_1g1_155)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_126 (ec21138_7043_1g1_29 ec21138_7043_1g1_157)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_130 (ec21138_7043_1g1_31 ec21138_7043_1g1_160)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_129 (ec21138_7043_1g1_44 ec21138_7043_1g1_161)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_128 (ec21138_7043_1g1_31 ec21138_7043_1g1_159)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_124 (ec21138_7043_1g1_29 ec21138_7043_1g1_158)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_125 (ec21138_7043_1g1_20 ec21138_7043_1g1_156)) (ec21138_7043_1g1_79 (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 6) (ec21138_7043_1g1_127 (ec21138_7043_1g1_48 ec21138_7043_1g1_154)) (ec21138_7043_1g1_79 ec21138_7043_1g1_151)))))))))))))))))))) (nat_lit 2))

end
end OAI.NumberTheory.Beal.Edwards
end
end

section
-- module Solutions.OAIQ852BL.Beal_Eisenstein_Case334
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Eisenstein

open QuadraticAlgebra Descent334

/-- Tracing an Eisenstein fourth power. -/
def tr (z : Eisenstein) : ℤ := 2*z.re - z.im

end OAI.NumberTheory.Beal.Eisenstein
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Extend
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {ν A B : Type} [Field A] [Field B]

open MvPolynomial

section
variable [Algebra (MvPolynomial Vars A) B]

def label [Finite ν] (w : ν → ℝ) (j : ν) : Vars :=
  (w j, Arena.num ν j)

end

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Sign
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]

section
variable (s : ν → Bool)
open MvPolynomial

def reflect : MvPolynomial ν A →+* MvPolynomial ν A :=
  eval₂Hom C (signed s MvPolynomial.X)

end

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Box
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size of boxes for the final searches

Suppose we have a triple in Gamma giving the model specified by one of our boxes
and blocked at 2 and 3. The saturation result then gives integral coordinates for
the lift of the solution. This file shows that their size is ≤ 100, so we are within
the search region for that model. We use lower bounds for invariants to control each
of the three column lengths; Hadamard then does it.
-/

namespace OAI.NumberTheory.Beal.Klein.Box

set_option autoImplicit false
open Phys

/-! Small check, on the list of boxes. -/

/-- Integer bound on (d ‖v‖²)^42 for the vector with coordinates u. -/
def weight (b : Box) (u : Vec ℤ) : ℤ :=
  max ((18 * b.d * |b.A.q u|)^21)
    (max ((10 * b.d^2 * |b.A.h u|)^14)
      ((12 * b.d^5 * |b.A.t9 u|)^6))

def ok (b : Box) : Bool :=
  let pair := fun s t : ℤ => decide ((78^2)^42 * (s*t) ≤ (108 * 100^2)^42)
  let x := weight b .e1
  let y := weight b .e2
  let z := weight b .e3
  decide (b.g = b.d ∧ 0 < b.d) && pair y z && pair z x && pair x y

end OAI.NumberTheory.Beal.Klein.Box
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Conclude
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soundness of elimination certificates

Given a solution realizing a candidate, we get a realization of the chart by a
matrix `X`. Thus we can identify the meaning of all the `test` calls (see
`Realizes.test_iff`). After that:

* Good-prime certificates: apply the good prime criterion at `X z`.
* Triple certificates: the columns specified by the certificate, namely `X P / r`,
  are in Gamma. We know their volume and can verify p-blocking. Thus:
  * obstruction: contradict p-divisibility of the volume;
  * box: reduce to the box search via `Box.exclude`, having also checked the
    quartic tensor.

This is combined in `conclude`, ruling out solutions given the established theories,
sieve goals and verification.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Elimination
set_option autoImplicit false

open Phys

/-! ### Number checks -/

def re (x : Diff) : ℝ := x.val

/-! ### Realize the selected chart -/

variable {L X : Mat ℝ}

/-! ### Test on vectors -/

def point (X : Mat ℝ) (z : Vec Diff) (r : Diff) :=
  (X.mulVec (z.map re)).scale (re r)⁻¹

end OAI.NumberTheory.Beal.Klein.Elimination
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometrySaturation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## The mod-p saturation test

Part of the finite exclusion of (3,4,7).
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Vec Mat
variable {L X : Mat ℝ} {p : ℕ}

/-- The X-lattice contains m times Gamma. -/
def Covers (L X : Mat ℝ) (m : ℤ) : Prop :=
  ∀ x, Gamma L x → InL X (x.scale (m:ℝ))

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalBounds
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

section
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ] [NatCast R]

def high (v : Vec R) : Dir → R
  | .kp => 171 * v.sq^2 - 500 * K v
  | .kn => 171 * v.sq^2 + 500 * K v
  | .hp => 27 * v.sq^3 - 100 * h v
  | .hn => 27 * v.sq^3 + 100 * h v
  | .tp => 18 * v.sq^7 - 25 * T v
  | .tn => 6 * v.sq^7 + 5 * T v

def low (v : Vec R) : Dir → R
  | .kp => 6 * K v - v.sq^2
  | .kn => -(6 * K v) - v.sq^2
  | .hp => 10 * h v - v.sq^3
  | .hn => -(10 * h v) - v.sq^3
  | .tp => 25 * T v - 3 * v.sq^7
  | .tn => -(25 * T v) - 3 * v.sq^7

def poly (t : Task) (v : Vec R) (d : Dir) : R := t.elim (low v d) (high v)
end

def Target (t : Task) (v : Vec ℝ) : Prop := ∃ d : Dir, 0 ≤ poly t v d

/-! ### Cone certificate -/

def rot {R} (v : Vec R) : Vec R := ⟨v.y,v.z,v.x⟩
def left {R} [Add R] (v : Vec R) : Vec R := ⟨v.x+v.y,v.y,v.z⟩
def right {R} [Add R] (v : Vec R) : Vec R := ⟨v.x,v.x+v.y,v.z⟩

attribute [local instance] OAI.NumberTheory.Beal.Klein.Phys.instAddE
attribute [local instance] OAI.NumberTheory.Beal.Klein.Phys.instSubE
attribute [local instance] OAI.NumberTheory.Beal.Klein.Phys.instNegE
attribute [local instance] OAI.NumberTheory.Beal.Klein.Phys.instMulE
attribute [local instance] OAI.NumberTheory.Beal.Klein.Phys.instPowENat
attribute [local instance] OAI.NumberTheory.Beal.Klein.Phys.instNatCastE
def xyz : Vec E := ⟨.var 0,.var 1,.var 2⟩

def verify (t : Task) : Cert → (Vec E → Vec E) → Bool
  | .leaf d, f =>
    E.check (ternary 14 128) (some 8) (.num 0) (poly t (f xyz) d)
  | .cycle c, f => verify t c (f ∘ rot)
  | .fork a b, f => verify t a (f ∘ left) && verify t b (f ∘ right)

/-! ### Two fundamental cones -/

def coneP {R} [Add R] (v : Vec R) : Vec R := ⟨v.x+v.z,v.y+v.z,v.z⟩
def coneN {R} [Neg R] (v : Vec R) : Vec R := ⟨v.x,v.y,-v.z⟩

def check (t : Task) (c : Cert × Cert) :=
  verify t c.1 coneP && verify t c.2 coneN

def Sector (v : Vec ℝ) : Prop :=
  0 ≤ v.x ∧ 0 ≤ v.y ∧ v.z ≤ v.x ∧ v.z ≤ v.y

end OAI.NumberTheory.Beal.Klein.Phys
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalCovariance
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein

open Mat Pack

/-! ### Congruence and dual transformations -/

/-! ### Quartic tensor under basis change -/

namespace Form

/- Packing plan for the key tensor identity.
Variables are A (tensor), u,v (vectors), X (column-major), g (scalar).
Each output entry is checked separately. On a monomial, let e be the
matrix of exponents for X.

* Row sums of e are given by the index counts of the A-entry in that
  monomial: e.g., xxyz gives (2,1,1).
* Column sums are determined by which u and v entries it uses (and which
  output entry we are checking).

Thus after packing A,u,v (linear groups), we only need to pack the upper
left 2×2 block of X. Moreover we only need radix 3, not 5: with the row
and column totals fixed, each exponent's spread is at most 2. Certify
using that twice an entry minus the row sum minus the column sum has
spread at most 4.
-/

def changeBasis (A : Form ℝ) (X : Mat ℝ) (g : ℝ) :=
  (A.pull X).scale g

/-! ### Covariants -/

section
variable {R : Type} [CommRing R]

def contractVec (A : Form R) (S : Mat R) (u : Vec R) : Vec R :=
  (A.partials u).map (fun P => -(S.dot P))

def contract (A : Form R) (S : Mat R) : Mat R :=
  ⟨A.contractVec S .e1, A.contractVec S .e2, A.contractVec S .e3⟩

/-- Contract the tensor against minus adjugate of M. -/
def N (A : Form R) (u : Vec R) : Mat R :=
  A.contract (A.M u).adj.transpose

def d (A : Form R) (u : Vec R) : Vec R := (A.M u).mulVec u

-- At volume 1, kCol is 3k, wCol is 3w.
def kCol (A : Form R) (u : Vec R) : Vec R := (A.M u).adj.mulVec (A.g3 u)

def wCol (A : Form R) (u : Vec R) : Vec R := (A.d u).cross (A.g3 u)

def extra (A : Form R) (u : Vec R) : Vec R := (A.N u).adj.mulVec (A.d u)

-- At volume 1, 9l. (The two terms separately covariant.)
def lCol (A : Form R) (u : Vec R) : Vec R :=
  (A.extra u).scale (-1) + u.scale (-351*A.q u*A.h u)

end

/-! ### Integral formulas -/

end Form

/-! ### Specializing to the Klein tensor -/

namespace Phys

@[reducible] noncomputable def ec5179_10969_1_0 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))

@[reducible] noncomputable def ec5179_10969_1_1 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec5179_10969_1_2 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 5))

@[reducible] noncomputable def ec5179_10969_1_3 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec5179_10969_1_4 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 2))

@[reducible] noncomputable def ec5179_10969_1_5 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 10))

@[reducible] noncomputable def ec5179_10969_1_6 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))

@[reducible] noncomputable def ec5179_10969_1_7 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))

@[reducible] noncomputable def ec5179_10969_1_8 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))

@[reducible] noncomputable def ec5179_10969_1_9 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_10969_1_4 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec5179_10969_1_12 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.divN (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1))) (nat_lit 5)

@[reducible] noncomputable def ec5179_10969_1_13 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_10969_1_7 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec5179_10969_1_14 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_10969_1_3 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec5179_10969_1_16 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_10969_1_0 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0)))

@[reducible] noncomputable def ec5179_10969_1_17 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_10969_1_3 ec5179_10969_1_12

@[reducible] noncomputable def ec5179_10969_1_18 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec5179_10969_1_4 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))

@[reducible] noncomputable def ec5179_10969_1_19 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_10969_1_6 ec5179_10969_1_15

@[reducible] noncomputable def ec5179_10969_1_20 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_10969_1_7 ec5179_10969_1_12

@[reducible] noncomputable def ec5179_10969_1_21 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec5179_10969_1_4 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec5179_10969_1_22 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_10969_1_8 ec5179_10969_1_15

@[reducible] noncomputable def ec5179_10969_1_23 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_10969_1_1 ec5179_10969_1_15

@[reducible] noncomputable def ec5179_10969_1_24 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec5179_10969_1_4 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))

@[reducible] noncomputable def ec5179_10969_1_25 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_10969_1_19

@[reducible] noncomputable def ec5179_10969_1_26 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_10969_1_22

@[reducible] noncomputable def ec5179_10969_1_27 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_10969_1_21

@[reducible] noncomputable def ec5179_10969_1_28 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_10969_1_18

@[reducible] noncomputable def ec5179_10969_1_29 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_10969_1_24

@[reducible] noncomputable def ec5179_10969_1_30 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_10969_1_23

@[reducible] noncomputable def ec5179_10969_1_31 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_10969_1_16 ec5179_10969_1_13)

@[reducible] noncomputable def ec5179_10969_1_32 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_10969_1_0 ec5179_10969_1_12) ec5179_10969_1_13)

end Phys
end OAI.NumberTheory.Beal.Klein
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_Clip
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

instance instDecidableClip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L w N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DSL
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_Map
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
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

variable {I V W α β : Type}

namespace Map

variable (G : Map V)

variable {G} {x y z : V}

theorem Adj.symm (h : G.Adj x y) : G.Adj y x := by
  rcases h with ⟨i, rfl⟩
  simpa using G.adj_flip (G.flip (x, i))

theorem Reach.symm (h : G.Reach x y) : G.Reach y x :=
  h.induct (P := (G.Reach · x)) (.refl _) fun v i hv => (G.adj_flip (v, i)).symm.reach.trans hv

end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_Disk
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

/-- Closed port map of limited genus (at most k linear constraints
suffice to test that a flow pairs trivially with everything). -/
def Limited (G : Map V) (k : ℕ) : Prop :=
  ∃ test : (Dart V → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ u : Dart V → Plane,
    G.Flow [] u → test (fun d => (u d).1) = 0 → totalArea u = 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DiskBasic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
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

variable (a b : List Plane)


theorem area_append_closed (h : a.sum + b.sum = 0) :
    area (a ++ b) = area a + area b := by
  rw [area_append]
  simp [eq_neg_of_add_eq_zero_left h]

end Area

/-! ## Flow identities -/

section Flow

variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}

variable [IsAddTorsionFree A]

theorem Flow.zero (h : G.Flow b u) (d : Dart V) (hd : d ∉ b) (hs : G.flip d = d) :
    u d = 0 :=
  neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)

end Flow

/-! ## Change of names -/

/-! ## Join

Given a family of maps with marked stubs, and a wiring of those stubs (an
involution of the combined stub set, again with fixed points allowed), join
the maps to a single map by connecting as indicated. -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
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

def toFlow {x : Dart V → ℚ} (hx : n.g.Flow n.boundary x) : LinearMap.ker n.B :=
  ⟨⟨x,hx.neg⟩, (n.flow_iff _).mp hx⟩

theorem sum_single_port (d : Dart V) (v : V) :
    ∑ p, single d (v,p) = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [single, h]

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

end Area

theorem finrank_restrict [Fintype V] (S : Submodule ℚ (Dart V → ℚ)) (P : Dart V → Prop)
    (h : Bijective (fun c : S => fun d : Subtype P => c.val d.val)) :
    finrank ℚ S = Nat.card (Subtype P) := by
  let f : S →ₗ[ℚ] (Subtype P → ℚ) := {
    toFun := fun c d => c.val d.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  rw [(LinearEquiv.ofBijective f h).finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

theorem finrank_A [Fintype V] {K : Type} [LinearOrder K]
    (key : Dart V → K) (hi : Injective key) (P : Dart V → Prop)
    (hp : ∀ d, P d ↔ d ∈ n.boundary ∨ key d < key (n.g.flip d)) :
    finrank ℚ n.A = Nat.card (Subtype P) := by
  rw [finrank_restrict n.A P]
  constructor
  · intro x y e
    have h d (hd : P d) : x.val d = y.val d := congrFun e ⟨d,hd⟩
    ext d
    by_cases hd : d ∈ n.boundary
    · exact h d ((hp d).mpr (.inl hd))
    rcases lt_trichotomy (key d) (key (n.g.flip d)) with hlt|he|hgt
    · exact h d ((hp d).mpr (.inr hlt))
    · have zero (z : n.A) : z.val d = 0 := neg_eq_self.mp
        (by rw [← z.property _ hd, ← hi he])
      rw [zero, zero]
    · rw [← neg_inj, ← x.property d hd, ← y.property d hd]
      apply h; rw [hp, flip_flip]; exact .inr hgt
  · intro f
    let x d := if h : P d then f ⟨d,h⟩ else
      if h : P (n.g.flip d) then -f ⟨_,h⟩ else 0
    refine ⟨⟨x,?_⟩, ?_⟩
    · intro d hd
      simp only [x, flip_flip]
      have : P d → ¬ P (n.g.flip d) := by
        simp [hp, hd, n.other hd]
        exact fun h => h.le
      split_ifs <;> simp_all
    · funext d
      exact dite_eq_left d.property

end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

namespace Net

variable {M b : ℕ}
  (n : Net V b)
  (r : Runs (Dart V) M b)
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

end Net

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DiskSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port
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


section Criterion

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)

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

end Proof

end PanelChecker

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_Soup
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

namespace Soup

variable {s : Scale} (S : Soup s)

/-- `pinCounts x i` collects coefficients (net signed counts) at exponent `-i`. -/
def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -(i : ℤ) then S.weights m.val else 0

end Soup

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_HostPacket
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

/-! ## Casting admissibility (except sorting) as cargo -/

/-! ## Complexity -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchCrossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

open Crossing

class NoCrossing : Prop where
  impossible : ¬ CrossingRule

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchNetwork
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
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

variable {w s : ℕ}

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

/-! ## Cut compression -/

def Piece.small (t : Piece s) (b : ℕ) : Prop := ∀ v, (t.rule v).Small b

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchPolygon
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchUncross
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

namespace Spot

/-! Auxiliary endpoint states, in square order. -/

variable (t : Term k)

abbrev Color := Label t.u × Label t.v
abbrev Tuple := Color t × Color t × Color t × Color t

/-- Constraints on new strands. -/
def linked (r : Tuple t) : Prop :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

/-! ## The new polygon -/

end Spot
end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchFinish
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

namespace Sorted

variable {f : Fin n → C × Signed b}

theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · exact fun j _ hji => ite_eq_right fun e => hji (h e.symm)

end Sorted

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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SeparatorProgress
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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
/-- Unique solution of a triangular recursion. -/
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dite_eq_left hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)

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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SeparatorBlock
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

section histogram
variable (w : Fin M → ℕ)

theorem window (i : ℕ) (t : Fin M)
    (h : i < 1024 * (below w t + w t)) :
    ∃ x, 1024 * below w x ≤ i ∧ i < 1024 * (below w x + w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases le_or_gt (1024 * below w t) i with hi | hi
    · exact ⟨t, hi, h⟩
    have pos : 0 < t.val := by
      by_contra he
      have : below w t = 0 := sum_eq_zero fun j _ => ite_eq_right (by omega)
      omega
    let x : Fin M := ⟨t.val-1, by omega⟩
    have : x.val = t.val - 1 := rfl
    apply ih x (by omega)
    rw [below_plus, show (∑ j, if j ≤ x then w j else 0) = below w t from
      sum_congr rfl fun j _ => if_congr (by omega) rfl rfl]
    exact hi

theorem hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  let last : Fin M := ⟨M-1, by have := i.isLt; omega⟩
  have : last.val = M-1 := rfl
  obtain ⟨x, hx, hx'⟩ := window w (k.val * ∑ j, w j) last (by
    rw [below_plus]
    rw [show (∑ j, if j ≤ last then w j else 0) = ∑ j, w j from
      sum_congr rfl fun j _ => ite_eq_left (by omega)]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))

  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · have := below_lt w lt; omega
  · exact eq
  · have := below_lt w gt; omega

def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose

theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩

theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by split <;> omega
  have hd : 0 < d := by dsimp only [t] at ht; omega
  have ht' : 0 < t := by dsimp only [t]; omega
  let k := (1024*t-1)/d
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t

  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  rw [add_mul, one_mul] at k2
  have : t = below w x + w x := rfl
  omega

end histogram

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

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SeparatorConstruction
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)

abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))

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

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SeparatorMeso
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Robust_Routes
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building routes

We price zero-one relations under conjunction, unique quantification
and local pullback. We also provide product and reindexing rules
for routes. Finally, we have a general way of proving the routing
uniqueness conditions by working with differences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}

theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Tropical_Separation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

lemma SupDistrib.mul_sup [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm, SupDistrib.sup_mul, mul_comm b, mul_comm c]

variable {R : A → A → Prop} {u x y z a b : A}

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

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

/-! ### Comparison -/

/-! ### Price extension -/

variable {L U : A → ℝ → Prop} {c p : ℝ}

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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Tropical_Object
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

/-- A raw nonzero tensor. -/
structure Raw (S : Type) where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → ℂ
  ne_zero : val ≠ 0

attribute [instance] Raw.finite

variable {r s t : Raw S}

namespace Raw

abbrev of [Finite X] (L : Layout S X) (T : X → ℂ) (h : T ≠ 0) : Raw S := ⟨X, L, T, h⟩

lemma exists_ne (r : Raw S) : ∃ x, r.val x ≠ 0 := by
  by_contra! h
  exact r.ne_zero (funext h)

instance instNonemptyX (r : Raw S) : Nonempty r.X :=
  let ⟨x, _⟩ := r.exists_ne
  ⟨x⟩

def Iso (r s : Raw S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)

lemma Iso.refl (r : Raw S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩

lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩

lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩

def isoSetoid (S : Type) : Setoid (Raw S) :=
  ⟨Iso, Iso.refl, Iso.symm, Iso.trans⟩

end Raw

/-- Object (tensor up to layout isomorphism). -/
def Obj (S : Type) := Quotient (Raw.isoSetoid S)

def Raw.obj (r : Raw S) : Obj S := Quotient.mk _ r

lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Iso r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid S) r s⟩

@[elab_as_elim]
lemma Obj.induct {motive : Obj S → Prop} (o : Obj S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk

lemma Obj.exists_rep (o : Obj S) : ∃ r : Raw S, r.obj = o :=
  Quotient.mk_surjective o

/-! ### Commutative monoid -/

abbrev Raw.one (S : Type) : Raw S :=
  .of (.subsingle S Unit) (fun _ => 1) fun h => one_ne_zero (congrFun h ())

abbrev Raw.prod (r s : Raw S) : Raw S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val) fun h => by
    obtain ⟨x, hx⟩ := r.exists_ne
    obtain ⟨y, hy⟩ := s.exists_ne
    exact mul_ne_zero hx hy (congrFun h (x, y))

instance instOneObj : One (Obj S) := ⟨(Raw.one S).obj⟩

instance instMulObj : Mul (Obj S) where
  mul := Quotient.lift₂ (fun r s : Raw S => (r.prod s).obj) (by
    rintro r s r' s' ⟨e, he, hv⟩ ⟨f, hf, hw⟩
    exact Raw.obj_eq.mpr ⟨e.prodCongr f,
      fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
      fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩)

@[simp] lemma Raw.one_obj : (Raw.one S).obj = 1 := rfl

@[simp] lemma Raw.prod_obj (r s : Raw S) : (r.prod s).obj = r.obj * s.obj := rfl

instance instCommMonoidObj : CommMonoid (Obj S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩

namespace Raw

abbrev pi [Fintype I] (R : I → Raw S) : Raw S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val) fun h => by
    choose x hx using fun i => (R i).exists_ne
    have g : ∏ i, (R i).val (x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    exact g (congrFun h x)

@[simp] lemma pi_obj [Fintype I] (R : I → Raw S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩

abbrev power (r : Raw S) (n : ℕ) := pi (fun _ : Fin n => r)

@[simp] lemma power_obj (r : Raw S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Mapping sites -/

abbrev map (f : S → S') (r : Raw S) : Raw S' :=
  .of (r.lay.map f) r.val r.ne_zero

lemma map_prod (f : S → S') (r s : Raw S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L _ (r.prod s).ne_zero) (Layout.map_prod ..)

lemma map_one (f : S → S') : map f (one S) = one S' := by
  refine congrArg (fun L => of L _ (one S).ne_zero)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  ext
  simp

lemma map_map (f : S → S') (g : S' → S'') (r : Raw S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_comp ..).symm

lemma map_id (r : Raw S) : r.map id = r :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_id _)

end Raw

/-! ### Bounds -/

/-! ### Allowed objects -/

/-! ### Wires -/

open Classical

/-! ### One bounded restriction -/

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_WireGeometry_Defs
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable {I J : Type}

abbrev IsPseudo.space {d : Distance I} (h : IsPseudo d) : PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle

/-- Strict violation of the four-point condition. -/
def NonTree (d : Distance I) : Prop :=
  ∃ a b c e, max (d a c + d b e) (d a e + d b c) < d a b + d c e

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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

lemma bits_fin_two : bits (Fin 2) = 1 := by norm_num [bits_eq]

variable [Fintype S] [Nonempty S]

/-! ### Ordinary sums -/

/-! ### The family for metric geometry -/

/-! ### Upper bounds from the synthetic predicate -/

/-- A set of all the endpoints. -/
def endpoints (W : Wires S') : Set S' :=
  Set.range W.src ∪ Set.range W.dst

lemma endpoints_finite (W : Wires S') : (endpoints W).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

lemma src_mem (W : Wires S') (i) : W.src i ∈ endpoints W := .inl ⟨_, rfl⟩
lemma dst_mem (W : Wires S') (i) : W.dst i ∈ endpoints W := .inr ⟨_, rfl⟩

/-- Model a finite subset of sites by a finite type, with a retraction onto it. -/
lemma finite_sites (A : Set Plane) (h : A.Finite) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (q : J → Plane) (r : Plane → J),
      Function.Injective q ∧ ∀ x ∈ A, q (r x) = x := by
  let D := insert (0 : Plane) A
  let q : D → Plane := Subtype.val
  have : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D, (h.insert 0).fintype, inferInstance, q, r, Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x, Set.mem_insert_of_mem _ hx⟩)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_WireGeometry_Realize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable {F : Family}

/-! ## Compactness -/

open Term

def req (v : Request I) : Set (Distance (Term I)) :=
  {d | Between d v.a v.b v.z v.t}

/-! ## Passing to a metric space -/

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_WireGeometry_Comparison
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_WireGeometry_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Filter Topology

abbrev W (X : Type) := wire X ℂ
abbrev wl {S : Type} := @Layout.wire S

variable {X Y R R' : Type}

def Works [Fintype R] [Fintype R'] (f : Cut X Y R) (g : Cut X Y R') :=
  tmul (W X) (W Y) = f.eval + g.eval ∘ rev

/-! ## The shifted decomposition -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-- Predicate on dimension rates and scale, with all the types existential. -/
def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut X Y R) (g : Cut X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g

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
abbrev placed (X Z : Type) (L : Layout S I) (x y : S) :=
  (Layout.atom x X).prod ((Layout.atom y Z).prod L)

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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_WireGeometry_Kirsz
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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


