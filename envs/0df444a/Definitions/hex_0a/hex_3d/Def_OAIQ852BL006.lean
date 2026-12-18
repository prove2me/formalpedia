-- Prove2me | Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
-- name    : OAIQ852BL006
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T02:39:09.688711+00:00
-- url     : https://prove2.me/theorems/0a3d2c1c-a087-5922-a806-f8cafc5fb10e
-- title:
--   Definitions bundle OAIQ852BL006 of the split of OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math) at commit d8a83e9, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 220 declarations of OpenAI's Lean: 128 definitions, 8 inductive types or structures, 3 instances and 81 theorems. The definitions and types are `OAI.NumberTheory.Beal.Jets.Fontaine.dualEv`, `OAI.NumberTheory.Beal.Jets.Fontaine.eta`, `OAI.NumberTheory.Beal.Jets.Fontaine.prism`, `OAI.NumberTheory.Beal.Jets.Fontaine.radius`, `OAI.NumberTheory.Beal.Jets.Fontaine.teich`, `OAI.NumberTheory.Beal.Jets.Fontaine.test`, `OAI.NumberTheory.Beal.Jets.Fontaine.v`, `OAI.NumberTheory.Beal.Jets.GermRing.descW`, `OAI.NumberTheory.Beal.Jets.GermRing.rawW`, `OAI.NumberTheory.Beal.Jets.GermRing.witt`, `OAI.NumberTheory.Beal.Jets.WittBuild.model`, `OAI.NumberTheory.Beal.Jets.density`, `OAI.NumberTheory.Beal.Klein.Elimination.Cert`, `OAI.NumberTheory.Beal.Klein.Elimination.Chart`, `OAI.NumberTheory.Beal.Klein.Elimination.Triple`, `OAI.NumberTheory.Beal.Klein.Elimination.Verified`, `OAI.NumberTheory.Beal.Klein.Elimination.basis`, `OAI.NumberTheory.Beal.Klein.Elimination.blocked`, `OAI.NumberTheory.Beal.Klein.Elimination.box`, `OAI.NumberTheory.Beal.Klein.Elimination.divides`, `OAI.NumberTheory.Beal.Klein.Elimination.formEq`, `OAI.NumberTheory.Beal.Klein.Elimination.good`, `OAI.NumberTheory.Beal.Klein.Elimination.mainForm`, `OAI.NumberTheory.Beal.Klein.Elimination.method`, `OAI.NumberTheory.Beal.Klein.Elimination.mulVec`, `OAI.NumberTheory.Beal.Klein.Elimination.nonzero`, `OAI.NumberTheory.Beal.Klein.Elimination.obstruction`, `OAI.NumberTheory.Beal.Klein.Elimination.pull`, `OAI.NumberTheory.Beal.Klein.Elimination.select`, `OAI.NumberTheory.Beal.Klein.Elimination.test`, `OAI.NumberTheory.Beal.Klein.Elimination.testSpec`, `OAI.NumberTheory.Beal.Klein.Elimination.verify`, `OAI.NumberTheory.Beal.Klein.Sieve.Boxes.lineSlow`, `OAI.NumberTheory.Beal.Klein.Sieve.Boxes.plane`, `OAI.NumberTheory.Beal.Klein.Sieve.Boxes.sieve`, `OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.cell`, `OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.cellSlow`, `OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.initial`, `OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.localRow`, `OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.row` and 96 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory, in whole or in part: `Beal_Bose_Angular`, `Beal_Bose_Measure`, `Beal_Bose_SeedBasic`, `Beal_JetBounds_Folding`, `Beal_Jets_FontaineDual`, `Beal_Jets_FontaineWitt`, `Beal_Jets_PrismConstruction`, `Beal_Jets_PrismSeparation`, `Beal_Jets_PrismTensor`, `Beal_Jets_WittGerm`, `Beal_Klein_Certificate`, `Beal_Klein_SieveBoxes`, `Beal_Klein_SieveCommon`, `Beal_Klein_SieveSyzygy`, `Beal_LocalModel`, `Beal_Mordell_Fast`, `Beal_NeutralSubstitution_Cooling`, `Beal_NeutralSubstitution_Denominators`, `Beal_NeutralSubstitution_LocalBoxes`, `Beal_NeutralSubstitution_Minkowski`, `Beal_NeutralSubstitution_Periods`, `Beal_Pair_Sieve`, `Beal_Pair_Wheel`, `Beal_PowerPrice_Cost`, `Beal_PowerPrice_PowerSensors`, `Beal_PowerPrice_Torus`, `Beal_PrimeEstimate_Desmooth`, `Beal_PrimeEstimate_ErrorTerm`, `Beal_PrimeEstimate_Main`, `Beal_ProbeCalculus_ProbeElementary`, `Beal_ProbeCalculus_ProbeShift`, `Beal_ProbeCalculus_ProbeValuation`, `Beal_ProbeCalculus_ReadInterpolation`, `Beal_ProbeCalculus_ReadRaise`, `Beal_ProbeCalculus_ReadRealization`, `Beal_ProbeCalculus_ReadSplit`, `Beal_ProbeCalculus_SaturationAssignments`, `Beal_ProbeCalculus_SaturationTyping`, `Beal_Profile_LogHaar`, `Beal_Rate_Ladder`, `Beal_Rate_Pair`, `Beal_Rate_Upper`, `Beal_Residue`, `Beal_Segre_Mesh`, `Beal_Spectral`, `Beal_TwoCubes_Data`, `Beal_Weighted`, `Beal_Width_Shape`, `Beal_Width_Sphere`, `Beal_WindowPrice_Test`, `Transcendence_Arith_Gauge_NF`, `Transcendence_Arith_Place_Approx`, `Transcendence_Arith_Place_Infinity`, `Transcendence_Arith_Place_Value`, `Transcendence_Schanuel_TensorPrice_Labels`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PhaseA`.
--
--   **Imports.** It imports the bundles `OAIQ852BL000`, `OAIQ852BL001`, `OAIQ852BL002` and `OAIQ852BL003` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ852BL010`, `OAIQ852BL011`, `OAIQ852BL012` and `OAIQ852BL013`; the statements `OAI.NumberTheory.Beal.Calibration.State.marks_pure_q852`, `OAI.NumberTheory.Beal.Calibration.State.oldMarks_pure_q852`, `OAI.NumberTheory.Beal.Calibration.State.reserve_taps_q852`, `OAI.NumberTheory.Beal.Calibration.State.taps_taps_q852`, `OAI.NumberTheory.Beal.Klein.Elimination.verified_q852`, `OAI.NumberTheory.Beal.Mordell.Check.fast_eq_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.div_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.natNN_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.sq_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.viaN_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.zero_q852`, `OAI.NumberTheory.Beal.WindowPrice.Test.Taps.fee_q852`, `OAI.NumberTheory.Beal.WindowPrice.Test.Taps.pure_q852` and `OAI_NumberTheory_Transcendence_Schanuel_TensorHeight_HeightObstruction_of_estimates_q852`; the proofs of `OAI.NumberTheory.Beal.Calibration.State.marks_pure_q852`, `OAI.NumberTheory.Beal.Calibration.State.oldMarks_pure_q852`, `OAI.NumberTheory.Beal.Calibration.State.reserve_taps_q852`, `OAI.NumberTheory.Beal.Calibration.State.taps_taps_q852`, `OAI.NumberTheory.Beal.Mordell.Check.fast_eq_q852`, `OAI.NumberTheory.Beal.Mordell.exclusion_q852`, `OAI.NumberTheory.Beal.Mordell.piece100_q852`, `OAI.NumberTheory.Beal.Mordell.piece101_q852`, `OAI.NumberTheory.Beal.Mordell.piece102_q852`, `OAI.NumberTheory.Beal.Mordell.piece103_q852`, `OAI.NumberTheory.Beal.Mordell.piece104_q852`, `OAI.NumberTheory.Beal.Mordell.piece105_q852`, `OAI.NumberTheory.Beal.Mordell.piece106_q852`, `OAI.NumberTheory.Beal.Mordell.piece107_q852`, `OAI.NumberTheory.Beal.Mordell.piece108_q852`, `OAI.NumberTheory.Beal.Mordell.piece109_q852`, `OAI.NumberTheory.Beal.Mordell.piece10_q852`, `OAI.NumberTheory.Beal.Mordell.piece110_q852`, `OAI.NumberTheory.Beal.Mordell.piece111_q852`, `OAI.NumberTheory.Beal.Mordell.piece112_q852`, `OAI.NumberTheory.Beal.Mordell.piece113_q852`, `OAI.NumberTheory.Beal.Mordell.piece114_q852`, `OAI.NumberTheory.Beal.Mordell.piece115_q852`, `OAI.NumberTheory.Beal.Mordell.piece116_q852`, `OAI.NumberTheory.Beal.Mordell.piece117_q852`, `OAI.NumberTheory.Beal.Mordell.piece118_q852`, `OAI.NumberTheory.Beal.Mordell.piece119_q852`, `OAI.NumberTheory.Beal.Mordell.piece11_q852`, `OAI.NumberTheory.Beal.Mordell.piece120_q852`, `OAI.NumberTheory.Beal.Mordell.piece121_q852`, `OAI.NumberTheory.Beal.Mordell.piece122_q852`, `OAI.NumberTheory.Beal.Mordell.piece123_q852`, `OAI.NumberTheory.Beal.Mordell.piece124_q852`, `OAI.NumberTheory.Beal.Mordell.piece125_q852`, `OAI.NumberTheory.Beal.Mordell.piece126_q852`, `OAI.NumberTheory.Beal.Mordell.piece127_q852`, `OAI.NumberTheory.Beal.Mordell.piece128_q852`, `OAI.NumberTheory.Beal.Mordell.piece129_q852`, `OAI.NumberTheory.Beal.Mordell.piece12_q852`, `OAI.NumberTheory.Beal.Mordell.piece130_q852`, `OAI.NumberTheory.Beal.Mordell.piece131_q852`, `OAI.NumberTheory.Beal.Mordell.piece132_q852`, `OAI.NumberTheory.Beal.Mordell.piece133_q852`, `OAI.NumberTheory.Beal.Mordell.piece134_q852`, `OAI.NumberTheory.Beal.Mordell.piece135_q852`, `OAI.NumberTheory.Beal.Mordell.piece136_q852`, `OAI.NumberTheory.Beal.Mordell.piece137_q852`, `OAI.NumberTheory.Beal.Mordell.piece138_q852`, `OAI.NumberTheory.Beal.Mordell.piece139_q852`, `OAI.NumberTheory.Beal.Mordell.piece13_q852`, `OAI.NumberTheory.Beal.Mordell.piece140_q852`, `OAI.NumberTheory.Beal.Mordell.piece141_q852`, `OAI.NumberTheory.Beal.Mordell.piece142_q852`, `OAI.NumberTheory.Beal.Mordell.piece143_q852`, `OAI.NumberTheory.Beal.Mordell.piece144_q852`, `OAI.NumberTheory.Beal.Mordell.piece145_q852`, `OAI.NumberTheory.Beal.Mordell.piece146_q852`, `OAI.NumberTheory.Beal.Mordell.piece147_q852`, `OAI.NumberTheory.Beal.Mordell.piece148_q852`, `OAI.NumberTheory.Beal.Mordell.piece149_q852`, `OAI.NumberTheory.Beal.Mordell.piece14_q852`, `OAI.NumberTheory.Beal.Mordell.piece150_q852`, `OAI.NumberTheory.Beal.Mordell.piece151_q852`, `OAI.NumberTheory.Beal.Mordell.piece152_q852`, `OAI.NumberTheory.Beal.Mordell.piece153_q852`, `OAI.NumberTheory.Beal.Mordell.piece154_q852`, `OAI.NumberTheory.Beal.Mordell.piece155_q852`, `OAI.NumberTheory.Beal.Mordell.piece156_q852`, `OAI.NumberTheory.Beal.Mordell.piece157_q852`, `OAI.NumberTheory.Beal.Mordell.piece158_q852`, `OAI.NumberTheory.Beal.Mordell.piece159_q852`, `OAI.NumberTheory.Beal.Mordell.piece15_q852`, `OAI.NumberTheory.Beal.Mordell.piece160_q852`, `OAI.NumberTheory.Beal.Mordell.piece161_q852`, `OAI.NumberTheory.Beal.Mordell.piece162_q852`, `OAI.NumberTheory.Beal.Mordell.piece163_q852`, `OAI.NumberTheory.Beal.Mordell.piece164_q852`, `OAI.NumberTheory.Beal.Mordell.piece165_q852`, `OAI.NumberTheory.Beal.Mordell.piece167_q852`, `OAI.NumberTheory.Beal.Mordell.piece168_q852`, `OAI.NumberTheory.Beal.Mordell.piece169_q852`, `OAI.NumberTheory.Beal.Mordell.piece16_q852`, `OAI.NumberTheory.Beal.Mordell.piece170_q852`, `OAI.NumberTheory.Beal.Mordell.piece171_q852`, `OAI.NumberTheory.Beal.Mordell.piece172_q852`, `OAI.NumberTheory.Beal.Mordell.piece173_q852`, `OAI.NumberTheory.Beal.Mordell.piece174_q852`, `OAI.NumberTheory.Beal.Mordell.piece175_q852`, `OAI.NumberTheory.Beal.Mordell.piece176_q852`, `OAI.NumberTheory.Beal.Mordell.piece177_q852`, `OAI.NumberTheory.Beal.Mordell.piece178_q852`, `OAI.NumberTheory.Beal.Mordell.piece179_q852`, `OAI.NumberTheory.Beal.Mordell.piece17_q852`, `OAI.NumberTheory.Beal.Mordell.piece180_q852`, `OAI.NumberTheory.Beal.Mordell.piece181_q852`, `OAI.NumberTheory.Beal.Mordell.piece182_q852`, `OAI.NumberTheory.Beal.Mordell.piece183_q852`, `OAI.NumberTheory.Beal.Mordell.piece184_q852`, `OAI.NumberTheory.Beal.Mordell.piece185_q852`, `OAI.NumberTheory.Beal.Mordell.piece186_q852`, `OAI.NumberTheory.Beal.Mordell.piece187_q852`, `OAI.NumberTheory.Beal.Mordell.piece188_q852`, `OAI.NumberTheory.Beal.Mordell.piece189_q852`, `OAI.NumberTheory.Beal.Mordell.piece190_q852`, `OAI.NumberTheory.Beal.Mordell.piece191_q852`, `OAI.NumberTheory.Beal.Mordell.piece192_q852`, `OAI.NumberTheory.Beal.Mordell.piece193_q852`, `OAI.NumberTheory.Beal.Mordell.piece194_q852`, `OAI.NumberTheory.Beal.Mordell.piece195_q852`, `OAI.NumberTheory.Beal.Mordell.piece196_q852`, `OAI.NumberTheory.Beal.Mordell.piece197_q852`, `OAI.NumberTheory.Beal.Mordell.piece198_q852`, `OAI.NumberTheory.Beal.Mordell.piece199_q852`, `OAI.NumberTheory.Beal.Mordell.piece19_q852`, `OAI.NumberTheory.Beal.Mordell.piece200_q852`, `OAI.NumberTheory.Beal.Mordell.piece201_q852`, `OAI.NumberTheory.Beal.Mordell.piece202_q852`, `OAI.NumberTheory.Beal.Mordell.piece203_q852`, `OAI.NumberTheory.Beal.Mordell.piece204_q852`, `OAI.NumberTheory.Beal.Mordell.piece205_q852`, `OAI.NumberTheory.Beal.Mordell.piece206_q852`, `OAI.NumberTheory.Beal.Mordell.piece207_q852`, `OAI.NumberTheory.Beal.Mordell.piece208_q852`, `OAI.NumberTheory.Beal.Mordell.piece209_q852`, `OAI.NumberTheory.Beal.Mordell.piece210_q852`, `OAI.NumberTheory.Beal.Mordell.piece211_q852`, `OAI.NumberTheory.Beal.Mordell.piece212_q852`, `OAI.NumberTheory.Beal.Mordell.piece213_q852`, `OAI.NumberTheory.Beal.Mordell.piece214_q852`, `OAI.NumberTheory.Beal.Mordell.piece215_q852`, `OAI.NumberTheory.Beal.Mordell.piece216_q852`, `OAI.NumberTheory.Beal.Mordell.piece217_q852`, `OAI.NumberTheory.Beal.Mordell.piece218_q852`, `OAI.NumberTheory.Beal.Mordell.piece219_q852`, `OAI.NumberTheory.Beal.Mordell.piece220_q852`, `OAI.NumberTheory.Beal.Mordell.piece221_q852`, `OAI.NumberTheory.Beal.Mordell.piece222_q852`, `OAI.NumberTheory.Beal.Mordell.piece223_q852`, `OAI.NumberTheory.Beal.Mordell.piece224_q852`, `OAI.NumberTheory.Beal.Mordell.piece225_q852`, `OAI.NumberTheory.Beal.Mordell.piece226_q852`, `OAI.NumberTheory.Beal.Mordell.piece227_q852`, `OAI.NumberTheory.Beal.Mordell.piece228_q852`, `OAI.NumberTheory.Beal.Mordell.piece229_q852`, `OAI.NumberTheory.Beal.Mordell.piece230_q852`, `OAI.NumberTheory.Beal.Mordell.piece231_q852`, `OAI.NumberTheory.Beal.Mordell.piece232_q852`, `OAI.NumberTheory.Beal.Mordell.piece233_q852`, `OAI.NumberTheory.Beal.Mordell.piece234_q852`, `OAI.NumberTheory.Beal.Mordell.piece235_q852`, `OAI.NumberTheory.Beal.Mordell.piece236_q852`, `OAI.NumberTheory.Beal.Mordell.piece237_q852`, `OAI.NumberTheory.Beal.Mordell.piece238_q852`, `OAI.NumberTheory.Beal.Mordell.piece239_q852`, `OAI.NumberTheory.Beal.Mordell.piece240_q852`, `OAI.NumberTheory.Beal.Mordell.piece241_q852`, `OAI.NumberTheory.Beal.Mordell.piece242_q852`, `OAI.NumberTheory.Beal.Mordell.piece243_q852`, `OAI.NumberTheory.Beal.Mordell.piece244_q852`, `OAI.NumberTheory.Beal.Mordell.piece245_q852`, `OAI.NumberTheory.Beal.Mordell.piece246_q852`, `OAI.NumberTheory.Beal.Mordell.piece247_q852`, `OAI.NumberTheory.Beal.Mordell.piece248_q852`, `OAI.NumberTheory.Beal.Mordell.piece249_q852`, `OAI.NumberTheory.Beal.Mordell.piece250_q852`, `OAI.NumberTheory.Beal.Mordell.piece251_q852`, `OAI.NumberTheory.Beal.Mordell.piece252_q852`, `OAI.NumberTheory.Beal.Mordell.piece253_q852`, `OAI.NumberTheory.Beal.Mordell.piece254_q852`, `OAI.NumberTheory.Beal.Mordell.piece255_q852`, `OAI.NumberTheory.Beal.Mordell.piece256_q852`, `OAI.NumberTheory.Beal.Mordell.piece257_q852`, `OAI.NumberTheory.Beal.Mordell.piece258_q852`, `OAI.NumberTheory.Beal.Mordell.piece259_q852`, `OAI.NumberTheory.Beal.Mordell.piece260_q852`, `OAI.NumberTheory.Beal.Mordell.piece261_q852`, `OAI.NumberTheory.Beal.Mordell.piece262_q852`, `OAI.NumberTheory.Beal.Mordell.piece263_q852`, `OAI.NumberTheory.Beal.Mordell.piece264_q852`, `OAI.NumberTheory.Beal.Mordell.piece265_q852`, `OAI.NumberTheory.Beal.Mordell.piece266_q852`, `OAI.NumberTheory.Beal.Mordell.piece267_q852`, `OAI.NumberTheory.Beal.Mordell.piece268_q852`, `OAI.NumberTheory.Beal.Mordell.piece269_q852`, `OAI.NumberTheory.Beal.Mordell.piece270_q852`, `OAI.NumberTheory.Beal.Mordell.piece271_q852`, `OAI.NumberTheory.Beal.Mordell.piece272_q852`, `OAI.NumberTheory.Beal.Mordell.piece273_q852`, `OAI.NumberTheory.Beal.Mordell.piece275_q852`, `OAI.NumberTheory.Beal.Mordell.piece276_q852`, `OAI.NumberTheory.Beal.Mordell.piece277_q852`, `OAI.NumberTheory.Beal.Mordell.piece279_q852`, `OAI.NumberTheory.Beal.Mordell.piece280_q852`, `OAI.NumberTheory.Beal.Mordell.piece281_q852`, `OAI.NumberTheory.Beal.Mordell.piece283_q852`, `OAI.NumberTheory.Beal.Mordell.piece284_q852`, `OAI.NumberTheory.Beal.Mordell.piece285_q852`, `OAI.NumberTheory.Beal.Mordell.piece286_q852`, `OAI.NumberTheory.Beal.Mordell.piece287_q852`, `OAI.NumberTheory.Beal.Mordell.piece288_q852`, `OAI.NumberTheory.Beal.Mordell.piece289_q852`, `OAI.NumberTheory.Beal.Mordell.piece290_q852`, `OAI.NumberTheory.Beal.Mordell.piece291_q852`, `OAI.NumberTheory.Beal.Mordell.piece292_q852`, `OAI.NumberTheory.Beal.Mordell.piece293_q852`, `OAI.NumberTheory.Beal.Mordell.piece294_q852`, `OAI.NumberTheory.Beal.Mordell.piece295_q852`, `OAI.NumberTheory.Beal.Mordell.piece296_q852`, `OAI.NumberTheory.Beal.Mordell.piece297_q852`, `OAI.NumberTheory.Beal.Mordell.piece298_q852`, `OAI.NumberTheory.Beal.Mordell.piece299_q852`, `OAI.NumberTheory.Beal.Mordell.piece300_q852`, `OAI.NumberTheory.Beal.Mordell.piece301_q852`, `OAI.NumberTheory.Beal.Mordell.piece302_q852`, `OAI.NumberTheory.Beal.Mordell.piece303_q852`, `OAI.NumberTheory.Beal.Mordell.piece304_q852`, `OAI.NumberTheory.Beal.Mordell.piece305_q852`, `OAI.NumberTheory.Beal.Mordell.piece306_q852`, `OAI.NumberTheory.Beal.Mordell.piece307_q852`, `OAI.NumberTheory.Beal.Mordell.piece312_q852`, `OAI.NumberTheory.Beal.Mordell.piece313_q852`, `OAI.NumberTheory.Beal.Mordell.piece314_q852`, `OAI.NumberTheory.Beal.Mordell.piece315_q852`, `OAI.NumberTheory.Beal.Mordell.piece316_q852`, `OAI.NumberTheory.Beal.Mordell.piece317_q852`, `OAI.NumberTheory.Beal.Mordell.piece318_q852`, `OAI.NumberTheory.Beal.Mordell.piece319_q852`, `OAI.NumberTheory.Beal.Mordell.piece320_q852`, `OAI.NumberTheory.Beal.Mordell.piece321_q852`, `OAI.NumberTheory.Beal.Mordell.piece322_q852`, `OAI.NumberTheory.Beal.Mordell.piece323_q852`, `OAI.NumberTheory.Beal.Mordell.piece324_q852`, `OAI.NumberTheory.Beal.Mordell.piece325_q852`, `OAI.NumberTheory.Beal.Mordell.piece326_q852`, `OAI.NumberTheory.Beal.Mordell.piece327_q852`, `OAI.NumberTheory.Beal.Mordell.piece328_q852`, `OAI.NumberTheory.Beal.Mordell.piece329_q852`, `OAI.NumberTheory.Beal.Mordell.piece330_q852`, `OAI.NumberTheory.Beal.Mordell.piece331_q852`, `OAI.NumberTheory.Beal.Mordell.piece332_q852`, `OAI.NumberTheory.Beal.Mordell.piece333_q852`, `OAI.NumberTheory.Beal.Mordell.piece334_q852`, `OAI.NumberTheory.Beal.Mordell.piece335_q852`, `OAI.NumberTheory.Beal.Mordell.piece336_q852`, `OAI.NumberTheory.Beal.Mordell.piece337_q852`, `OAI.NumberTheory.Beal.Mordell.piece338_q852`, `OAI.NumberTheory.Beal.Mordell.piece339_q852`, `OAI.NumberTheory.Beal.Mordell.piece340_q852`, `OAI.NumberTheory.Beal.Mordell.piece341_q852`, `OAI.NumberTheory.Beal.Mordell.piece342_q852`, `OAI.NumberTheory.Beal.Mordell.piece343_q852`, `OAI.NumberTheory.Beal.Mordell.piece344_q852`, `OAI.NumberTheory.Beal.Mordell.piece345_q852`, `OAI.NumberTheory.Beal.Mordell.piece346_q852`, `OAI.NumberTheory.Beal.Mordell.piece347_q852`, `OAI.NumberTheory.Beal.Mordell.piece348_q852`, `OAI.NumberTheory.Beal.Mordell.piece349_q852`, `OAI.NumberTheory.Beal.Mordell.piece350_q852`, `OAI.NumberTheory.Beal.Mordell.piece351_q852`, `OAI.NumberTheory.Beal.Mordell.piece352_q852`, `OAI.NumberTheory.Beal.Mordell.piece353_q852`, `OAI.NumberTheory.Beal.Mordell.piece354_q852`, `OAI.NumberTheory.Beal.Mordell.piece355_q852`, `OAI.NumberTheory.Beal.Mordell.piece356_q852`, `OAI.NumberTheory.Beal.Mordell.piece357_q852`, `OAI.NumberTheory.Beal.Mordell.piece358_q852`, `OAI.NumberTheory.Beal.Mordell.piece359_q852`, `OAI.NumberTheory.Beal.Mordell.piece360_q852`, `OAI.NumberTheory.Beal.Mordell.piece361_q852`, `OAI.NumberTheory.Beal.Mordell.piece362_q852`, `OAI.NumberTheory.Beal.Mordell.piece363_q852`, `OAI.NumberTheory.Beal.Mordell.piece364_q852`, `OAI.NumberTheory.Beal.Mordell.piece365_q852`, `OAI.NumberTheory.Beal.Mordell.piece366_q852`, `OAI.NumberTheory.Beal.Mordell.piece367_q852`, `OAI.NumberTheory.Beal.Mordell.piece368_q852`, `OAI.NumberTheory.Beal.Mordell.piece369_q852`, `OAI.NumberTheory.Beal.Mordell.piece370_q852`, `OAI.NumberTheory.Beal.Mordell.piece371_q852`, `OAI.NumberTheory.Beal.Mordell.piece372_q852`, `OAI.NumberTheory.Beal.Mordell.piece373_q852`, `OAI.NumberTheory.Beal.Mordell.piece374_q852`, `OAI.NumberTheory.Beal.Mordell.piece375_q852`, `OAI.NumberTheory.Beal.Mordell.piece376_q852`, `OAI.NumberTheory.Beal.Mordell.piece377_q852`, `OAI.NumberTheory.Beal.Mordell.piece378_q852`, `OAI.NumberTheory.Beal.Mordell.piece379_q852`, `OAI.NumberTheory.Beal.Mordell.piece380_q852`, `OAI.NumberTheory.Beal.Mordell.piece381_q852`, `OAI.NumberTheory.Beal.Mordell.piece382_q852`, `OAI.NumberTheory.Beal.Mordell.piece383_q852`, `OAI.NumberTheory.Beal.Mordell.piece384_q852`, `OAI.NumberTheory.Beal.Mordell.piece385_q852`, `OAI.NumberTheory.Beal.Mordell.piece386_q852`, `OAI.NumberTheory.Beal.Mordell.piece387_q852`, `OAI.NumberTheory.Beal.Mordell.piece388_q852`, `OAI.NumberTheory.Beal.Mordell.piece389_q852`, `OAI.NumberTheory.Beal.Mordell.piece390_q852`, `OAI.NumberTheory.Beal.Mordell.piece391_q852`, `OAI.NumberTheory.Beal.Mordell.piece392_q852`, `OAI.NumberTheory.Beal.Mordell.piece393_q852`, `OAI.NumberTheory.Beal.Mordell.piece394_q852`, `OAI.NumberTheory.Beal.Mordell.piece395_q852`, `OAI.NumberTheory.Beal.Mordell.piece396_q852`, `OAI.NumberTheory.Beal.Mordell.piece397_q852`, `OAI.NumberTheory.Beal.Mordell.piece398_q852`, `OAI.NumberTheory.Beal.Mordell.piece399_q852`, `OAI.NumberTheory.Beal.Mordell.piece400_q852`, `OAI.NumberTheory.Beal.Mordell.piece401_q852`, `OAI.NumberTheory.Beal.Mordell.piece402_q852`, `OAI.NumberTheory.Beal.Mordell.piece403_q852`, `OAI.NumberTheory.Beal.Mordell.piece404_q852`, `OAI.NumberTheory.Beal.Mordell.piece405_q852`, `OAI.NumberTheory.Beal.Mordell.piece406_q852`, `OAI.NumberTheory.Beal.Mordell.piece407_q852`, `OAI.NumberTheory.Beal.Mordell.piece408_q852`, `OAI.NumberTheory.Beal.Mordell.piece409_q852`, `OAI.NumberTheory.Beal.Mordell.piece410_q852`, `OAI.NumberTheory.Beal.Mordell.piece411_q852`, `OAI.NumberTheory.Beal.Mordell.piece412_q852`, `OAI.NumberTheory.Beal.Mordell.piece413_q852`, `OAI.NumberTheory.Beal.Mordell.piece414_q852`, `OAI.NumberTheory.Beal.Mordell.piece415_q852`, `OAI.NumberTheory.Beal.Mordell.piece416_q852`, `OAI.NumberTheory.Beal.Mordell.piece417_q852`, `OAI.NumberTheory.Beal.Mordell.piece418_q852`, `OAI.NumberTheory.Beal.Mordell.piece419_q852`, `OAI.NumberTheory.Beal.Mordell.piece420_q852`, `OAI.NumberTheory.Beal.Mordell.piece421_q852`, `OAI.NumberTheory.Beal.Mordell.piece422_q852`, `OAI.NumberTheory.Beal.Mordell.piece423_q852`, `OAI.NumberTheory.Beal.Mordell.piece424_q852`, `OAI.NumberTheory.Beal.Mordell.piece425_q852`, `OAI.NumberTheory.Beal.Mordell.piece426_q852`, `OAI.NumberTheory.Beal.Mordell.piece427_q852`, `OAI.NumberTheory.Beal.Mordell.piece428_q852`, `OAI.NumberTheory.Beal.Mordell.piece429_q852`, `OAI.NumberTheory.Beal.Mordell.piece430_q852`, `OAI.NumberTheory.Beal.Mordell.piece431_q852`, `OAI.NumberTheory.Beal.Mordell.piece432_q852`, `OAI.NumberTheory.Beal.Mordell.piece433_q852`, `OAI.NumberTheory.Beal.Mordell.piece434_q852`, `OAI.NumberTheory.Beal.Mordell.piece435_q852`, `OAI.NumberTheory.Beal.Mordell.piece436_q852`, `OAI.NumberTheory.Beal.Mordell.piece437_q852`, `OAI.NumberTheory.Beal.Mordell.piece438_q852`, `OAI.NumberTheory.Beal.Mordell.piece439_q852`, `OAI.NumberTheory.Beal.Mordell.piece440_q852`, `OAI.NumberTheory.Beal.Mordell.piece441_q852`, `OAI.NumberTheory.Beal.Mordell.piece442_q852`, `OAI.NumberTheory.Beal.Mordell.piece443_q852`, `OAI.NumberTheory.Beal.Mordell.piece444_q852`, `OAI.NumberTheory.Beal.Mordell.piece445_q852`, `OAI.NumberTheory.Beal.Mordell.piece446_q852`, `OAI.NumberTheory.Beal.Mordell.piece447_q852`, `OAI.NumberTheory.Beal.Mordell.piece448_q852`, `OAI.NumberTheory.Beal.Mordell.piece449_q852`, `OAI.NumberTheory.Beal.Mordell.piece450_q852`, `OAI.NumberTheory.Beal.Mordell.piece451_q852`, `OAI.NumberTheory.Beal.Mordell.piece452_q852`, `OAI.NumberTheory.Beal.Mordell.piece453_q852`, `OAI.NumberTheory.Beal.Mordell.piece454_q852`, `OAI.NumberTheory.Beal.Mordell.piece455_q852`, `OAI.NumberTheory.Beal.Mordell.piece456_q852`, `OAI.NumberTheory.Beal.Mordell.piece457_q852`, `OAI.NumberTheory.Beal.Mordell.piece458_q852`, `OAI.NumberTheory.Beal.Mordell.piece459_q852`, `OAI.NumberTheory.Beal.Mordell.piece460_q852`, `OAI.NumberTheory.Beal.Mordell.piece461_q852`, `OAI.NumberTheory.Beal.Mordell.piece462_q852`, `OAI.NumberTheory.Beal.Mordell.piece463_q852`, `OAI.NumberTheory.Beal.Mordell.piece464_q852`, `OAI.NumberTheory.Beal.Mordell.piece465_q852`, `OAI.NumberTheory.Beal.Mordell.piece466_q852`, `OAI.NumberTheory.Beal.Mordell.piece467_q852`, `OAI.NumberTheory.Beal.Mordell.piece468_q852`, `OAI.NumberTheory.Beal.Mordell.piece469_q852`, `OAI.NumberTheory.Beal.Mordell.piece470_q852`, `OAI.NumberTheory.Beal.Mordell.piece471_q852`, `OAI.NumberTheory.Beal.Mordell.piece472_q852`, `OAI.NumberTheory.Beal.Mordell.piece473_q852`, `OAI.NumberTheory.Beal.Mordell.piece474_q852`, `OAI.NumberTheory.Beal.Mordell.piece475_q852`, `OAI.NumberTheory.Beal.Mordell.piece476_q852`, `OAI.NumberTheory.Beal.Mordell.piece477_q852`, `OAI.NumberTheory.Beal.Mordell.piece478_q852`, `OAI.NumberTheory.Beal.Mordell.piece479_q852`, `OAI.NumberTheory.Beal.Mordell.piece480_q852`, `OAI.NumberTheory.Beal.Mordell.piece481_q852`, `OAI.NumberTheory.Beal.Mordell.piece482_q852`, `OAI.NumberTheory.Beal.Mordell.piece483_q852`, `OAI.NumberTheory.Beal.Mordell.piece484_q852`, `OAI.NumberTheory.Beal.Mordell.piece485_q852`, `OAI.NumberTheory.Beal.Mordell.piece486_q852`, `OAI.NumberTheory.Beal.Mordell.piece487_q852`, `OAI.NumberTheory.Beal.Mordell.piece488_q852`, `OAI.NumberTheory.Beal.Mordell.piece489_q852`, `OAI.NumberTheory.Beal.Mordell.piece490_q852`, `OAI.NumberTheory.Beal.Mordell.piece491_q852`, `OAI.NumberTheory.Beal.Mordell.piece492_q852`, `OAI.NumberTheory.Beal.Mordell.piece493_q852`, `OAI.NumberTheory.Beal.Mordell.piece494_q852`, `OAI.NumberTheory.Beal.Mordell.piece495_q852`, `OAI.NumberTheory.Beal.Mordell.piece496_q852`, `OAI.NumberTheory.Beal.Mordell.piece497_q852`, `OAI.NumberTheory.Beal.Mordell.piece498_q852`, `OAI.NumberTheory.Beal.Mordell.piece499_q852`, `OAI.NumberTheory.Beal.Mordell.piece500_q852`, `OAI.NumberTheory.Beal.Mordell.piece501_q852`, `OAI.NumberTheory.Beal.Mordell.piece502_q852`, `OAI.NumberTheory.Beal.Mordell.piece503_q852`, `OAI.NumberTheory.Beal.Mordell.piece504_q852`, `OAI.NumberTheory.Beal.Mordell.piece505_q852`, `OAI.NumberTheory.Beal.Mordell.piece506_q852`, `OAI.NumberTheory.Beal.Mordell.piece507_q852`, `OAI.NumberTheory.Beal.Mordell.piece508_q852`, `OAI.NumberTheory.Beal.Mordell.piece509_q852`, `OAI.NumberTheory.Beal.Mordell.piece510_q852`, `OAI.NumberTheory.Beal.Mordell.piece511_q852`, `OAI.NumberTheory.Beal.Mordell.piece512_q852`, `OAI.NumberTheory.Beal.Mordell.piece513_q852`, `OAI.NumberTheory.Beal.Mordell.piece514_q852`, `OAI.NumberTheory.Beal.Mordell.piece516_q852`, `OAI.NumberTheory.Beal.Mordell.piece517_q852`, `OAI.NumberTheory.Beal.Mordell.piece518_q852`, `OAI.NumberTheory.Beal.Mordell.piece519_q852`, `OAI.NumberTheory.Beal.Mordell.piece520_q852`, `OAI.NumberTheory.Beal.Mordell.piece521_q852`, `OAI.NumberTheory.Beal.Mordell.piece522_q852`, `OAI.NumberTheory.Beal.Mordell.piece523_q852`, `OAI.NumberTheory.Beal.Mordell.piece524_q852`, `OAI.NumberTheory.Beal.Mordell.piece525_q852`, `OAI.NumberTheory.Beal.Mordell.piece526_q852`, `OAI.NumberTheory.Beal.Mordell.piece527_q852`, `OAI.NumberTheory.Beal.Mordell.piece528_q852`, `OAI.NumberTheory.Beal.Mordell.piece529_q852`, `OAI.NumberTheory.Beal.Mordell.piece530_q852`, `OAI.NumberTheory.Beal.Mordell.piece531_q852`, `OAI.NumberTheory.Beal.Mordell.piece532_q852`, `OAI.NumberTheory.Beal.Mordell.piece533_q852`, `OAI.NumberTheory.Beal.Mordell.piece534_q852`, `OAI.NumberTheory.Beal.Mordell.piece535_q852`, `OAI.NumberTheory.Beal.Mordell.piece536_q852`, `OAI.NumberTheory.Beal.Mordell.piece537_q852`, `OAI.NumberTheory.Beal.Mordell.piece538_q852`, `OAI.NumberTheory.Beal.Mordell.piece539_q852`, `OAI.NumberTheory.Beal.Mordell.piece540_q852`, `OAI.NumberTheory.Beal.Mordell.piece541_q852`, `OAI.NumberTheory.Beal.Mordell.piece542_q852`, `OAI.NumberTheory.Beal.Mordell.piece543_q852`, `OAI.NumberTheory.Beal.Mordell.piece544_q852`, `OAI.NumberTheory.Beal.Mordell.piece545_q852`, `OAI.NumberTheory.Beal.Mordell.piece546_q852`, `OAI.NumberTheory.Beal.Mordell.piece547_q852`, `OAI.NumberTheory.Beal.Mordell.piece548_q852`, `OAI.NumberTheory.Beal.Mordell.piece549_q852`, `OAI.NumberTheory.Beal.Mordell.piece54_q852`, `OAI.NumberTheory.Beal.Mordell.piece550_q852`, `OAI.NumberTheory.Beal.Mordell.piece551_q852`, `OAI.NumberTheory.Beal.Mordell.piece552_q852`, `OAI.NumberTheory.Beal.Mordell.piece553_q852`, `OAI.NumberTheory.Beal.Mordell.piece554_q852`, `OAI.NumberTheory.Beal.Mordell.piece555_q852`, `OAI.NumberTheory.Beal.Mordell.piece556_q852`, `OAI.NumberTheory.Beal.Mordell.piece557_q852`, `OAI.NumberTheory.Beal.Mordell.piece558_q852`, `OAI.NumberTheory.Beal.Mordell.piece559_q852`, `OAI.NumberTheory.Beal.Mordell.piece560_q852`, `OAI.NumberTheory.Beal.Mordell.piece561_q852`, `OAI.NumberTheory.Beal.Mordell.piece562_q852`, `OAI.NumberTheory.Beal.Mordell.piece563_q852`, `OAI.NumberTheory.Beal.Mordell.piece564_q852`, `OAI.NumberTheory.Beal.Mordell.piece565_q852`, `OAI.NumberTheory.Beal.Mordell.piece566_q852`, `OAI.NumberTheory.Beal.Mordell.piece567_q852`, `OAI.NumberTheory.Beal.Mordell.piece568_q852`, `OAI.NumberTheory.Beal.Mordell.piece569_q852`, `OAI.NumberTheory.Beal.Mordell.piece56_q852`, `OAI.NumberTheory.Beal.Mordell.piece570_q852`, `OAI.NumberTheory.Beal.Mordell.piece571_q852`, `OAI.NumberTheory.Beal.Mordell.piece572_q852`, `OAI.NumberTheory.Beal.Mordell.piece573_q852`, `OAI.NumberTheory.Beal.Mordell.piece574_q852`, `OAI.NumberTheory.Beal.Mordell.piece575_q852`, `OAI.NumberTheory.Beal.Mordell.piece576_q852`, `OAI.NumberTheory.Beal.Mordell.piece577_q852`, `OAI.NumberTheory.Beal.Mordell.piece578_q852`, `OAI.NumberTheory.Beal.Mordell.piece579_q852`, `OAI.NumberTheory.Beal.Mordell.piece580_q852`, `OAI.NumberTheory.Beal.Mordell.piece581_q852`, `OAI.NumberTheory.Beal.Mordell.piece582_q852`, `OAI.NumberTheory.Beal.Mordell.piece583_q852`, `OAI.NumberTheory.Beal.Mordell.piece584_q852`, `OAI.NumberTheory.Beal.Mordell.piece585_q852`, `OAI.NumberTheory.Beal.Mordell.piece586_q852`, `OAI.NumberTheory.Beal.Mordell.piece587_q852`, `OAI.NumberTheory.Beal.Mordell.piece588_q852`, `OAI.NumberTheory.Beal.Mordell.piece589_q852`, `OAI.NumberTheory.Beal.Mordell.piece590_q852`, `OAI.NumberTheory.Beal.Mordell.piece591_q852`, `OAI.NumberTheory.Beal.Mordell.piece592_q852`, `OAI.NumberTheory.Beal.Mordell.piece593_q852`, `OAI.NumberTheory.Beal.Mordell.piece594_q852`, `OAI.NumberTheory.Beal.Mordell.piece595_q852`, `OAI.NumberTheory.Beal.Mordell.piece596_q852`, `OAI.NumberTheory.Beal.Mordell.piece597_q852`, `OAI.NumberTheory.Beal.Mordell.piece598_q852`, `OAI.NumberTheory.Beal.Mordell.piece599_q852`, `OAI.NumberTheory.Beal.Mordell.piece600_q852`, `OAI.NumberTheory.Beal.Mordell.piece601_q852`, `OAI.NumberTheory.Beal.Mordell.piece602_q852`, `OAI.NumberTheory.Beal.Mordell.piece603_q852`, `OAI.NumberTheory.Beal.Mordell.piece604_q852`, `OAI.NumberTheory.Beal.Mordell.piece605_q852`, `OAI.NumberTheory.Beal.Mordell.piece606_q852`, `OAI.NumberTheory.Beal.Mordell.piece607_q852`, `OAI.NumberTheory.Beal.Mordell.piece608_q852`, `OAI.NumberTheory.Beal.Mordell.piece609_q852`, `OAI.NumberTheory.Beal.Mordell.piece610_q852`, `OAI.NumberTheory.Beal.Mordell.piece611_q852`, `OAI.NumberTheory.Beal.Mordell.piece612_q852`, `OAI.NumberTheory.Beal.Mordell.piece613_q852`, `OAI.NumberTheory.Beal.Mordell.piece614_q852`, `OAI.NumberTheory.Beal.Mordell.piece615_q852`, `OAI.NumberTheory.Beal.Mordell.piece616_q852`, `OAI.NumberTheory.Beal.Mordell.piece617_q852`, `OAI.NumberTheory.Beal.Mordell.piece618_q852`, `OAI.NumberTheory.Beal.Mordell.piece619_q852`, `OAI.NumberTheory.Beal.Mordell.piece620_q852`, `OAI.NumberTheory.Beal.Mordell.piece621_q852`, `OAI.NumberTheory.Beal.Mordell.piece622_q852`, `OAI.NumberTheory.Beal.Mordell.piece623_q852`, `OAI.NumberTheory.Beal.Mordell.piece624_q852`, `OAI.NumberTheory.Beal.Mordell.piece625_q852`, `OAI.NumberTheory.Beal.Mordell.piece626_q852`, `OAI.NumberTheory.Beal.Mordell.piece627_q852`, `OAI.NumberTheory.Beal.Mordell.piece628_q852`, `OAI.NumberTheory.Beal.Mordell.piece629_q852`, `OAI.NumberTheory.Beal.Mordell.piece630_q852`, `OAI.NumberTheory.Beal.Mordell.piece631_q852`, `OAI.NumberTheory.Beal.Mordell.piece633_q852`, `OAI.NumberTheory.Beal.Mordell.piece634_q852`, `OAI.NumberTheory.Beal.Mordell.piece635_q852`, `OAI.NumberTheory.Beal.Mordell.piece636_q852`, `OAI.NumberTheory.Beal.Mordell.piece637_q852`, `OAI.NumberTheory.Beal.Mordell.piece638_q852`, `OAI.NumberTheory.Beal.Mordell.piece639_q852`, `OAI.NumberTheory.Beal.Mordell.piece640_q852`, `OAI.NumberTheory.Beal.Mordell.piece641_q852`, `OAI.NumberTheory.Beal.Mordell.piece642_q852`, `OAI.NumberTheory.Beal.Mordell.piece643_q852`, `OAI.NumberTheory.Beal.Mordell.piece644_q852`, `OAI.NumberTheory.Beal.Mordell.piece645_q852`, `OAI.NumberTheory.Beal.Mordell.piece646_q852`, `OAI.NumberTheory.Beal.Mordell.piece647_q852`, `OAI.NumberTheory.Beal.Mordell.piece648_q852`, `OAI.NumberTheory.Beal.Mordell.piece649_q852`, `OAI.NumberTheory.Beal.Mordell.piece650_q852`, `OAI.NumberTheory.Beal.Mordell.piece651_q852`, `OAI.NumberTheory.Beal.Mordell.piece652_q852`, `OAI.NumberTheory.Beal.Mordell.piece653_q852`, `OAI.NumberTheory.Beal.Mordell.piece654_q852`, `OAI.NumberTheory.Beal.Mordell.piece655_q852`, `OAI.NumberTheory.Beal.Mordell.piece656_q852`, `OAI.NumberTheory.Beal.Mordell.piece657_q852`, `OAI.NumberTheory.Beal.Mordell.piece658_q852`, `OAI.NumberTheory.Beal.Mordell.piece659_q852`, `OAI.NumberTheory.Beal.Mordell.piece660_q852`, `OAI.NumberTheory.Beal.Mordell.piece661_q852`, `OAI.NumberTheory.Beal.Mordell.piece662_q852`, `OAI.NumberTheory.Beal.Mordell.piece663_q852`, `OAI.NumberTheory.Beal.Mordell.piece664_q852`, `OAI.NumberTheory.Beal.Mordell.piece665_q852`, `OAI.NumberTheory.Beal.Mordell.piece666_q852`, `OAI.NumberTheory.Beal.Mordell.piece667_q852`, `OAI.NumberTheory.Beal.Mordell.piece668_q852`, `OAI.NumberTheory.Beal.Mordell.piece669_q852`, `OAI.NumberTheory.Beal.Mordell.piece670_q852`, `OAI.NumberTheory.Beal.Mordell.piece671_q852`, `OAI.NumberTheory.Beal.Mordell.piece672_q852`, `OAI.NumberTheory.Beal.Mordell.piece673_q852`, `OAI.NumberTheory.Beal.Mordell.piece674_q852`, `OAI.NumberTheory.Beal.Mordell.piece675_q852`, `OAI.NumberTheory.Beal.Mordell.piece676_q852`, `OAI.NumberTheory.Beal.Mordell.piece677_q852`, `OAI.NumberTheory.Beal.Mordell.piece678_q852`, `OAI.NumberTheory.Beal.Mordell.piece679_q852`, `OAI.NumberTheory.Beal.Mordell.piece680_q852`, `OAI.NumberTheory.Beal.Mordell.piece681_q852`, `OAI.NumberTheory.Beal.Mordell.piece682_q852`, `OAI.NumberTheory.Beal.Mordell.piece683_q852`, `OAI.NumberTheory.Beal.Mordell.piece684_q852`, `OAI.NumberTheory.Beal.Mordell.piece685_q852`, `OAI.NumberTheory.Beal.Mordell.piece686_q852`, `OAI.NumberTheory.Beal.Mordell.piece687_q852`, `OAI.NumberTheory.Beal.Mordell.piece688_q852`, `OAI.NumberTheory.Beal.Mordell.piece689_q852`, `OAI.NumberTheory.Beal.Mordell.piece68_q852`, `OAI.NumberTheory.Beal.Mordell.piece690_q852`, `OAI.NumberTheory.Beal.Mordell.piece691_q852`, `OAI.NumberTheory.Beal.Mordell.piece692_q852`, `OAI.NumberTheory.Beal.Mordell.piece693_q852`, `OAI.NumberTheory.Beal.Mordell.piece694_q852`, `OAI.NumberTheory.Beal.Mordell.piece695_q852`, `OAI.NumberTheory.Beal.Mordell.piece696_q852`, `OAI.NumberTheory.Beal.Mordell.piece697_q852`, `OAI.NumberTheory.Beal.Mordell.piece698_q852`, `OAI.NumberTheory.Beal.Mordell.piece699_q852`, `OAI.NumberTheory.Beal.Mordell.piece69_q852`, `OAI.NumberTheory.Beal.Mordell.piece700_q852`, `OAI.NumberTheory.Beal.Mordell.piece701_q852`, `OAI.NumberTheory.Beal.Mordell.piece702_q852`, `OAI.NumberTheory.Beal.Mordell.piece703_q852`, `OAI.NumberTheory.Beal.Mordell.piece704_q852`, `OAI.NumberTheory.Beal.Mordell.piece705_q852`, `OAI.NumberTheory.Beal.Mordell.piece706_q852`, `OAI.NumberTheory.Beal.Mordell.piece707_q852`, `OAI.NumberTheory.Beal.Mordell.piece708_q852`, `OAI.NumberTheory.Beal.Mordell.piece709_q852`, `OAI.NumberTheory.Beal.Mordell.piece70_q852`, `OAI.NumberTheory.Beal.Mordell.piece710_q852`, `OAI.NumberTheory.Beal.Mordell.piece711_q852`, `OAI.NumberTheory.Beal.Mordell.piece712_q852`, `OAI.NumberTheory.Beal.Mordell.piece713_q852`, `OAI.NumberTheory.Beal.Mordell.piece714_q852`, `OAI.NumberTheory.Beal.Mordell.piece715_q852`, `OAI.NumberTheory.Beal.Mordell.piece716_q852`, `OAI.NumberTheory.Beal.Mordell.piece718_q852`, `OAI.NumberTheory.Beal.Mordell.piece719_q852`, `OAI.NumberTheory.Beal.Mordell.piece71_q852`, `OAI.NumberTheory.Beal.Mordell.piece720_q852`, `OAI.NumberTheory.Beal.Mordell.piece721_q852`, `OAI.NumberTheory.Beal.Mordell.piece722_q852`, `OAI.NumberTheory.Beal.Mordell.piece723_q852`, `OAI.NumberTheory.Beal.Mordell.piece724_q852`, `OAI.NumberTheory.Beal.Mordell.piece726_q852`, `OAI.NumberTheory.Beal.Mordell.piece727_q852`, `OAI.NumberTheory.Beal.Mordell.piece728_q852`, `OAI.NumberTheory.Beal.Mordell.piece729_q852`, `OAI.NumberTheory.Beal.Mordell.piece72_q852`, `OAI.NumberTheory.Beal.Mordell.piece730_q852`, `OAI.NumberTheory.Beal.Mordell.piece732_q852`, `OAI.NumberTheory.Beal.Mordell.piece733_q852`, `OAI.NumberTheory.Beal.Mordell.piece734_q852`, `OAI.NumberTheory.Beal.Mordell.piece735_q852`, `OAI.NumberTheory.Beal.Mordell.piece736_q852`, `OAI.NumberTheory.Beal.Mordell.piece737_q852`, `OAI.NumberTheory.Beal.Mordell.piece738_q852`, `OAI.NumberTheory.Beal.Mordell.piece739_q852`, `OAI.NumberTheory.Beal.Mordell.piece740_q852`, `OAI.NumberTheory.Beal.Mordell.piece741_q852`, `OAI.NumberTheory.Beal.Mordell.piece742_q852`, `OAI.NumberTheory.Beal.Mordell.piece743_q852`, `OAI.NumberTheory.Beal.Mordell.piece744_q852`, `OAI.NumberTheory.Beal.Mordell.piece745_q852`, `OAI.NumberTheory.Beal.Mordell.piece746_q852`, `OAI.NumberTheory.Beal.Mordell.piece747_q852`, `OAI.NumberTheory.Beal.Mordell.piece748_q852`, `OAI.NumberTheory.Beal.Mordell.piece749_q852`, `OAI.NumberTheory.Beal.Mordell.piece750_q852`, `OAI.NumberTheory.Beal.Mordell.piece751_q852`, `OAI.NumberTheory.Beal.Mordell.piece752_q852`, `OAI.NumberTheory.Beal.Mordell.piece753_q852`, `OAI.NumberTheory.Beal.Mordell.piece754_q852`, `OAI.NumberTheory.Beal.Mordell.piece755_q852`, `OAI.NumberTheory.Beal.Mordell.piece756_q852`, `OAI.NumberTheory.Beal.Mordell.piece757_q852`, `OAI.NumberTheory.Beal.Mordell.piece758_q852`, `OAI.NumberTheory.Beal.Mordell.piece759_q852`, `OAI.NumberTheory.Beal.Mordell.piece760_q852`, `OAI.NumberTheory.Beal.Mordell.piece761_q852`, `OAI.NumberTheory.Beal.Mordell.piece762_q852`, `OAI.NumberTheory.Beal.Mordell.piece763_q852`, `OAI.NumberTheory.Beal.Mordell.piece764_q852`, `OAI.NumberTheory.Beal.Mordell.piece765_q852`, `OAI.NumberTheory.Beal.Mordell.piece766_q852`, `OAI.NumberTheory.Beal.Mordell.piece767_q852`, `OAI.NumberTheory.Beal.Mordell.piece768_q852`, `OAI.NumberTheory.Beal.Mordell.piece769_q852`, `OAI.NumberTheory.Beal.Mordell.piece76_q852`, `OAI.NumberTheory.Beal.Mordell.piece770_q852`, `OAI.NumberTheory.Beal.Mordell.piece771_q852`, `OAI.NumberTheory.Beal.Mordell.piece772_q852`, `OAI.NumberTheory.Beal.Mordell.piece773_q852`, `OAI.NumberTheory.Beal.Mordell.piece774_q852`, `OAI.NumberTheory.Beal.Mordell.piece775_q852`, `OAI.NumberTheory.Beal.Mordell.piece776_q852`, `OAI.NumberTheory.Beal.Mordell.piece777_q852`, `OAI.NumberTheory.Beal.Mordell.piece778_q852`, `OAI.NumberTheory.Beal.Mordell.piece779_q852`, `OAI.NumberTheory.Beal.Mordell.piece77_q852`, `OAI.NumberTheory.Beal.Mordell.piece780_q852`, `OAI.NumberTheory.Beal.Mordell.piece781_q852`, `OAI.NumberTheory.Beal.Mordell.piece782_q852`, `OAI.NumberTheory.Beal.Mordell.piece783_q852`, `OAI.NumberTheory.Beal.Mordell.piece784_q852`, `OAI.NumberTheory.Beal.Mordell.piece785_q852`, `OAI.NumberTheory.Beal.Mordell.piece786_q852`, `OAI.NumberTheory.Beal.Mordell.piece787_q852`, `OAI.NumberTheory.Beal.Mordell.piece788_q852`, `OAI.NumberTheory.Beal.Mordell.piece789_q852`, `OAI.NumberTheory.Beal.Mordell.piece78_q852`, `OAI.NumberTheory.Beal.Mordell.piece790_q852`, `OAI.NumberTheory.Beal.Mordell.piece791_q852`, `OAI.NumberTheory.Beal.Mordell.piece792_q852`, `OAI.NumberTheory.Beal.Mordell.piece793_q852`, `OAI.NumberTheory.Beal.Mordell.piece794_q852`, `OAI.NumberTheory.Beal.Mordell.piece795_q852`, `OAI.NumberTheory.Beal.Mordell.piece796_q852`, `OAI.NumberTheory.Beal.Mordell.piece797_q852`, `OAI.NumberTheory.Beal.Mordell.piece798_q852`, `OAI.NumberTheory.Beal.Mordell.piece799_q852`, `OAI.NumberTheory.Beal.Mordell.piece79_q852`, `OAI.NumberTheory.Beal.Mordell.piece800_q852`, `OAI.NumberTheory.Beal.Mordell.piece801_q852`, `OAI.NumberTheory.Beal.Mordell.piece802_q852`, `OAI.NumberTheory.Beal.Mordell.piece803_q852`, `OAI.NumberTheory.Beal.Mordell.piece804_q852`, `OAI.NumberTheory.Beal.Mordell.piece805_q852`, `OAI.NumberTheory.Beal.Mordell.piece806_q852`, `OAI.NumberTheory.Beal.Mordell.piece808_q852`, `OAI.NumberTheory.Beal.Mordell.piece809_q852`, `OAI.NumberTheory.Beal.Mordell.piece810_q852`, `OAI.NumberTheory.Beal.Mordell.piece811_q852`, `OAI.NumberTheory.Beal.Mordell.piece812_q852`, `OAI.NumberTheory.Beal.Mordell.piece813_q852`, `OAI.NumberTheory.Beal.Mordell.piece814_q852`, `OAI.NumberTheory.Beal.Mordell.piece815_q852`, `OAI.NumberTheory.Beal.Mordell.piece816_q852`, `OAI.NumberTheory.Beal.Mordell.piece817_q852`, `OAI.NumberTheory.Beal.Mordell.piece818_q852`, `OAI.NumberTheory.Beal.Mordell.piece819_q852`, `OAI.NumberTheory.Beal.Mordell.piece820_q852`, `OAI.NumberTheory.Beal.Mordell.piece821_q852`, `OAI.NumberTheory.Beal.Mordell.piece822_q852`, `OAI.NumberTheory.Beal.Mordell.piece823_q852`, `OAI.NumberTheory.Beal.Mordell.piece824_q852`, `OAI.NumberTheory.Beal.Mordell.piece825_q852`, `OAI.NumberTheory.Beal.Mordell.piece826_q852`, `OAI.NumberTheory.Beal.Mordell.piece827_q852`, `OAI.NumberTheory.Beal.Mordell.piece828_q852`, `OAI.NumberTheory.Beal.Mordell.piece829_q852`, `OAI.NumberTheory.Beal.Mordell.piece830_q852`, `OAI.NumberTheory.Beal.Mordell.piece831_q852`, `OAI.NumberTheory.Beal.Mordell.piece832_q852`, `OAI.NumberTheory.Beal.Mordell.piece833_q852`, `OAI.NumberTheory.Beal.Mordell.piece834_q852`, `OAI.NumberTheory.Beal.Mordell.piece835_q852`, `OAI.NumberTheory.Beal.Mordell.piece836_q852`, `OAI.NumberTheory.Beal.Mordell.piece837_q852`, `OAI.NumberTheory.Beal.Mordell.piece838_q852`, `OAI.NumberTheory.Beal.Mordell.piece839_q852`, `OAI.NumberTheory.Beal.Mordell.piece83_q852`, `OAI.NumberTheory.Beal.Mordell.piece840_q852`, `OAI.NumberTheory.Beal.Mordell.piece842_q852`, `OAI.NumberTheory.Beal.Mordell.piece843_q852`, `OAI.NumberTheory.Beal.Mordell.piece844_q852`, `OAI.NumberTheory.Beal.Mordell.piece846_q852`, `OAI.NumberTheory.Beal.Mordell.piece847_q852`, `OAI.NumberTheory.Beal.Mordell.piece848_q852`, `OAI.NumberTheory.Beal.Mordell.piece849_q852`, `OAI.NumberTheory.Beal.Mordell.piece850_q852`, `OAI.NumberTheory.Beal.Mordell.piece851_q852`, `OAI.NumberTheory.Beal.Mordell.piece852_q852`, `OAI.NumberTheory.Beal.Mordell.piece853_q852`, `OAI.NumberTheory.Beal.Mordell.piece854_q852`, `OAI.NumberTheory.Beal.Mordell.piece855_q852`, `OAI.NumberTheory.Beal.Mordell.piece856_q852`, `OAI.NumberTheory.Beal.Mordell.piece857_q852`, `OAI.NumberTheory.Beal.Mordell.piece858_q852`, `OAI.NumberTheory.Beal.Mordell.piece859_q852`, `OAI.NumberTheory.Beal.Mordell.piece860_q852`, `OAI.NumberTheory.Beal.Mordell.piece861_q852`, `OAI.NumberTheory.Beal.Mordell.piece862_q852`, `OAI.NumberTheory.Beal.Mordell.piece863_q852`, `OAI.NumberTheory.Beal.Mordell.piece864_q852`, `OAI.NumberTheory.Beal.Mordell.piece870_q852`, `OAI.NumberTheory.Beal.Mordell.piece871_q852`, `OAI.NumberTheory.Beal.Mordell.piece872_q852`, `OAI.NumberTheory.Beal.Mordell.piece873_q852`, `OAI.NumberTheory.Beal.Mordell.piece874_q852`, `OAI.NumberTheory.Beal.Mordell.piece875_q852`, `OAI.NumberTheory.Beal.Mordell.piece877_q852`, `OAI.NumberTheory.Beal.Mordell.piece878_q852`, `OAI.NumberTheory.Beal.Mordell.piece879_q852`, `OAI.NumberTheory.Beal.Mordell.piece87_q852`, `OAI.NumberTheory.Beal.Mordell.piece880_q852`, `OAI.NumberTheory.Beal.Mordell.piece881_q852`, `OAI.NumberTheory.Beal.Mordell.piece882_q852`, `OAI.NumberTheory.Beal.Mordell.piece883_q852`, `OAI.NumberTheory.Beal.Mordell.piece884_q852`, `OAI.NumberTheory.Beal.Mordell.piece885_q852`, `OAI.NumberTheory.Beal.Mordell.piece886_q852`, `OAI.NumberTheory.Beal.Mordell.piece887_q852`, `OAI.NumberTheory.Beal.Mordell.piece888_q852`, `OAI.NumberTheory.Beal.Mordell.piece889_q852`, `OAI.NumberTheory.Beal.Mordell.piece890_q852`, `OAI.NumberTheory.Beal.Mordell.piece891_q852`, `OAI.NumberTheory.Beal.Mordell.piece892_q852`, `OAI.NumberTheory.Beal.Mordell.piece894_q852`, `OAI.NumberTheory.Beal.Mordell.piece896_q852`, `OAI.NumberTheory.Beal.Mordell.piece897_q852`, `OAI.NumberTheory.Beal.Mordell.piece898_q852`, `OAI.NumberTheory.Beal.Mordell.piece899_q852`, `OAI.NumberTheory.Beal.Mordell.piece900_q852`, `OAI.NumberTheory.Beal.Mordell.piece901_q852`, `OAI.NumberTheory.Beal.Mordell.piece902_q852`, `OAI.NumberTheory.Beal.Mordell.piece903_q852`, `OAI.NumberTheory.Beal.Mordell.piece905_q852`, `OAI.NumberTheory.Beal.Mordell.piece907_q852`, `OAI.NumberTheory.Beal.Mordell.piece908_q852`, `OAI.NumberTheory.Beal.Mordell.piece909_q852`, `OAI.NumberTheory.Beal.Mordell.piece90_q852`, `OAI.NumberTheory.Beal.Mordell.piece910_q852`, `OAI.NumberTheory.Beal.Mordell.piece912_q852`, `OAI.NumberTheory.Beal.Mordell.piece914_q852`, `OAI.NumberTheory.Beal.Mordell.piece91_q852`, `OAI.NumberTheory.Beal.Mordell.piece95_q852`, `OAI.NumberTheory.Beal.Mordell.piece96_q852`, `OAI.NumberTheory.Beal.Mordell.piece97_q852`, `OAI.NumberTheory.Beal.Mordell.piece98_q852`, `OAI.NumberTheory.Beal.Mordell.piece99_q852`, `OAI.NumberTheory.Beal.Mordell.piece9_q852`, `OAI.NumberTheory.Beal.NeutralSubstitution.tapped_conj_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.above_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.add_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.below_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.div_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.le_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.mul_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.natNN_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.sq_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.viaN_q852`, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.zero_q852`, `OAI.NumberTheory.Beal.WindowPrice.Test.Taps.fee_q852` and `OAI.NumberTheory.Beal.WindowPrice.Test.Taps.pure_q852`.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory at commit d8a83e9

import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DualNumber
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
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.BoxIntegral.UnitPartition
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
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.Weight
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
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite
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
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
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
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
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
import Definitions.hex_c5.hex_bb.Def_OAIQ852BL000
import Definitions.hex_b1.hex_67.Def_OAIQ852BL001
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Definitions.hex_6a.hex_1f.Def_OAIQ852BL003

section
-- module Solutions.OAIQ852BL.Beal_Bose_Angular
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone Filter MeasureTheory Topology

/-- Sector additivity. -/
@[expose] def Angular (f : Sector → ℝ) : Prop :=
  ∀ ⦃I J K : Sector⦄, I.Split J K → f I = f J + f K

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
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

lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]

end FinPlace

namespace Place

variable (v : Place K)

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

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_LocalModel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal
noncomputable section

open Cone Filter

namespace LocalModel
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) {i : ι B} {x y : B}
open scoped Classical

theorem red_add (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x + y) = L.red i x + L.red i y := by
  rw [L.red_of_mem ((L.S i).add_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_add (L.π i) ⟨x, hx⟩ ⟨y, hy⟩

end LocalModel

end
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationTyping
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instIsDirectedOrderElemChartIci _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.instNeBotChartCharts _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

theorem shiftSeq_local :
    (W.shiftSeq s).Local A x ↔ W.Local A x := Iff.rfl

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationAssignments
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

variable [Costs]

theorem AtSeq.cool (hx : W.AtSeq s x)
    (h : ∀ᶠ i in u, ∀ r, temp r (t i) ≤ temp r (s i)) :
    W.AtSeq t x :=
  ⟨hx.1, hx.2.mono fun _ hc => hc.cool h⟩

theorem At.cool (hx : W.At a x) (h : ∀ r, temp r b ≤ temp r a) :
    W.At b x :=
  AtSeq.cool hx (.of_forall fun _ => h)

theorem shift_at : (W.shift b).At a x ↔ W.At (a-b) x :=
  shiftSeq_atSeq

theorem assigns_shift :
    (W.shiftSeq s).Assigns A x ↔ W.Local A x ∧ W.AtSeq (-s) x := by
  rw [assigns_iff, shiftSeq_local]
  change (_ ∧ (W.shiftSeq s).AtSeq 0 x) ↔ _
  rw [shiftSeq_atSeq, zero_sub]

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

def prod (P : Probe L I X) (Q : Probe L I Y) :
    Probe L I (fun i => X i × Y i) :=
  mk I (P.rep.prod Q.rep)

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeValuation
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

def Close (P Q : Probe L I X) (d : Asymptotic u) : Prop :=
  P.defect Q ≤ d ∧ Q.defect P ≤ d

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

theorem shift_shift (P : Probe L I X) (a b : Plane) :
    (P.shift a).shift b = P.shift (a+b) :=
  shiftSeq_shiftSeq _ _ _

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadRealization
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

namespace Ctx

theorem request_more (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i)
    (b : ∀ i, Body (L.lab i) (D i)) :
    (Γ.more b).request p x = (Γ.request p x).more (fun i => (b i).comap Prod.fst) := by
  refine Ctx.ext (by funext; simp [request]) ?_
  funext i
  simp only [request, att_b, more_b, Body.comap_add]
  exact add_right_comm ..

variable {b : ∀ i, Body (L.lab i) (D i)}

theorem Free.charge (h : Γ.Free b) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    (Γ.more b).charge p x = Γ.charge p x := by
  change ((Γ.more b).request p x).price - _ - _ = (Γ.request p x).price - _ - _
  rw [request_more, (h.ext (Γ.request_ext p x)).price, h.price]

end Ctx

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadRaise
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

abbrev ProbeRequest.shift [Costs] (p : ProbeRequest L X) (s : ι → Plane) : ProbeRequest L X :=
  ⟨_, p.P.shift s, p.f⟩

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
variable [Costs]

/-- Raise the ticket and at the same time raise the letter. -/
def Read.raise (R : Read L A) (t : ℝ) : Read L A :=
  tap (up t) (fun _ => id) ⊔ mk A (R.rep.shift (fun _ => up t))

namespace World
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read

variable {x : W.Val X}

theorem sees_tap_sup_shift {t : ℝ} (ht : 0 ≤ t) (p : ProbeRequest L X) :
    W.Sees (tap (up t) (fun _ => id) ⊔ Read.mk A (p.shift (fun _ => up t))) x ↔
      (W.shift (-up t)).Sees (Read.mk A p) x := by
  let s : ι → Plane := fun _ => up t
  have e : (W.shift (-up t)).Assigns A x ↔ W.Assigns A x ∧ W.At (up t) x := by
    change (W.shiftSeq (-s)).Assigns A x ↔ _
    rw [assigns_shift, neg_neg, assigns_iff, and_assoc]
    exact and_congr_right (fun _ => ⟨fun h => ⟨At.cool h (fun _ => by simpa), h⟩, And.right⟩)
  rw [sees_sup, sees_tap, sees_mk, sees_mk, e, and_and_and_comm, and_self, ← and_assoc]
  refine and_congr Iff.rfl ?_
  change _ ↔ (W.shiftSeq (-s)).Supplies _ _
  rw [← supplies_shift (W := W.shiftSeq _) (s := s),
    shiftSeq_shiftSeq, neg_add_cancel, shiftSeq_zero]

theorem sees_raise {t : ℝ} (ht : 0 ≤ t) :
    W.Sees (R.raise t) x ↔ (W.shift (-up t)).Sees R x := by
  rw [raise, sees_tap_sup_shift ht, mk_rep]

end World

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadInterpolation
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

theorem Ctx.price_slide [Costs] {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {Γ₀ Γ₁ Γm : Ctx L D} (e₀ : Γ₀.A = Γm.A) (e₁ : Γ₁.A = Γm.A)
    (h : ∀ᶠ i in u, Body.Slide t (Γ₀.b i) (Γ₁.b i) (Γm.b i)) :
    Γm.price ≤ (1 - t) • Γ₀.price + t • Γ₁.price := by
  simp only [price, e₀, e₁, ← Asymptotic.mk_const_mul, ← Asymptotic.mk_add]
  exact Asymptotic.mk_mono (by
    filter_upwards [h, Γ₀.sep, Γ₁.sep, Γm.sep] with i hi h₀ h₁ hm
    exact Costs.cost_slide _ hi ht h₀ h₁ hm)

namespace Read

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadSplit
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

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ} {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}

variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable [∀ i j, Finite (Y i j)] [∀ i j, Nonempty (Y i j)]

abbrev Rig.pack (r : ∀ i, Rig (L i) (X i) (B i)) :
    Rig (Series.pack u L) (fun z => X z.1 z.2) (fun z => B z.1 z.2) where
  b z := (r z.1).b z.2
  fee := Asymptotic.pack u v (fun i => (r i).fee)
  enc := (eventually_tensor ..).mpr (.of_forall fun i => (r i).enc)

namespace Ctx

variable {u}
variable {D : ι × κ → Type} [∀ z, Finite (D z)] [∀ z, Nonempty (D z)]
variable {Γ : Ctx (Series.pack u L) D} {Δ : ∀ i, Ctx (L i) (fun j => D (i,j))}
variable {x : ∀ z, D z → X z.1 z.2}

def Slices (Γ : Ctx (Series.pack u L) D) (Δ : ∀ i, Ctx (L i) (fun j => D (i,j))) : Prop :=
  ∀ᶠ i in u, ∀ j, Γ.A (i,j) = (Δ i).A j ∧ Γ.b (i,j) = (Δ i).b j

end Ctx

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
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

variable (p : Nat.Primes) (n : ℕ)

section Labels
variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
variable {p n}

theorem root_isPrimitiveRoot (p : Nat.Primes) (n : ℕ) :
    IsPrimitiveRoot (root A p n) (q p n - 1) :=
  haveI : NeZero (q p n - 1) := ⟨(Nat.sub_pos_of_lt (one_lt_q p n)).ne'⟩
  (HasEnoughRootsOfUnity.exists_primitiveRoot A (q p n - 1)).choose_spec

theorem slot_pow (x : Fin (q p n)) : slot A x ^ (q p n - 1) = 1 := by
  rw [slot, pow_right_comm, (root_isPrimitiveRoot A p n).pow_eq_one, one_pow]

theorem slot_integral (x : Fin (q p n)) : IsIntegral ℤ (slot A x) :=
  IsIntegral.of_pow (Nat.sub_pos_of_lt (one_lt_q p n)) (by
    rw [slot_pow]
    exact isIntegral_one)

end Labels

end Seed

end OAI.NumberTheory.Beal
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

instance instSigmaFiniteRealLogHaar : SigmaFinite logHaar :=
  exp_measurableEmbedding.sigmaFinite_map

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Measure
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

open BoseDist Profile MeasureTheory
open scoped ENNReal

variable {F : ℝ → ℝ} {b s : ℝ}

namespace Radial

/-- Radial measure in the negative log frequency coordinate. For positive b. -/
def ν (F : ℝ → ℝ) (b : ℝ) : Measure ℝ :=
  (cdf F).measure.map (fun x => log (x / b))

end Radial
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Residue
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField

variable {K : Type*} [Field K] {n : ℕ}

namespace ModO

variable {ι : Type*} [Finite ι]

theorem card (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Nat.card (ModO K n) = n ^ Module.finrank ℚ K := by
  rw [Nat.card_congr (equiv (RingOfIntegers.basis K) n).toEquiv, Nat.card_fun,
    Nat.card_zmod, ← RingOfIntegers.rank, Module.finrank_eq_card_basis (RingOfIntegers.basis K),
    Nat.card_eq_fintype_card]

end ModO
end OAI.NumberTheory.Beal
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

variable {K : Type} [Field K] [NumberField K]

/-- Sensor comparison fee after Gaussian normalization. -/
def theta (band : Band) : ℝ :=
  let q := band.hi / band.lo
  (1 - eulerMascheroniConstant + q / (q - 1) * log q - log (q - 1)) / 2 -
    log (2 * π * exp 1) / 2

end OAI.NumberTheory.Beal.Spectral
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

open Filter MeasureTheory Spectral Profile

variable {p : Nat.Primes} {I D : Band} {m : ℕ} {r : ℝ}

def density (f : Flag) (u : ℝ) : ℝ :=
  min f.w (min (2 * f.c / u - f.w) (f.d / u))

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_FontaineDual
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.pair_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.pair_incl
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

variable {p : Nat.Primes} (F : Fontaine p)

lemma D_of {x} (hx : ‖x‖ ≤ 1) : snd (F.dual (F.bracket x)) = F.D x := by
  rw [D, jet, ite_eq_left hx]

@[simp] lemma D_zero : F.D 0 = 0 := by rw [← F.D_of (by simp)]; simp

lemma range_bound {x} (hx : x ∈ F.dual.range) (h0 : fst x = 0) : ‖snd x‖ ≤ 1 := by
  obtain ⟨a,rfl⟩ := hx
  rw [F.fst_dual] at h0
  obtain ⟨b,rfl⟩ : F.param ∣ a := F.ker _ h0
  rw [map_mul, DualNumber.snd_mul, F.snd_dual_param, F.fst_dual,
    F.fst_dual, F.θ_param, zero_mul, zero_add, neg_one_mul, norm_neg]
  exact F.norm_le _

lemma scale_mem (z : ℂ_[p]) {x} (hx : F.Fraction x) (h : ‖fst x‖ ≤ ‖z‖) :
    F.jet z⁻¹ * x ∈ F.dual.range := by
  refine F.frac_range (F.frac_mul (F.jet_spec _).2 hx) ?_
  rw [fst_mul, F.fst_jet, norm_mul, norm_inv, ← div_eq_inv_mul]
  exact div_le_one_of_le₀ h (norm_nonneg _)

lemma scale_bound {x} {z : ℂ_[p]} (hz : z ≠ 0) (h0 : fst x = 0)
    (hr : F.jet z⁻¹ * x ∈ F.dual.range) :
    ‖snd x‖ ≤ ‖z‖ := by
  have := F.range_bound hr (by rw [fst_mul, h0, mul_zero])
  rwa [DualNumber.snd_mul, F.fst_jet, h0, mul_zero, add_zero, norm_mul, norm_inv,
    ← div_eq_inv_mul, div_le_one (norm_pos_iff.mpr hz)] at this

lemma D_add x y : ‖F.D (x+y) - F.D x - F.D y‖ ≤ max ‖x‖ ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨z, hz⟩ : ∃ z : ℂ_[p], ‖z‖ = max ‖x‖ ‖y‖ :=
    (max_choice ..).elim (fun h => ⟨x, h.symm⟩) (fun h => ⟨y, h.symm⟩)
  have hn : 0 < ‖z‖ := hz.symm ▸ lt_of_lt_of_le (norm_pos_iff.mpr hx) (le_max_left ..)
  rw [← hz]
  refine F.scale_bound (x := F.jet (x+y) - F.jet x - F.jet y) (norm_pos_iff.mp hn)
    (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) ?_
  rw [mul_sub, mul_sub]
  refine sub_mem (sub_mem ?_ ?_) ?_
  all_goals
    apply F.scale_mem _ (F.jet_spec _).2
    rw [F.fst_jet, hz]
  · exact IsUltrametricDist.norm_add_le_max ..
  · exact le_max_left ..
  · exact le_max_right ..

lemma D_mul x y : ‖F.D (x*y) - x * F.D y - y * F.D x‖ ≤ ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have h : ‖snd (F.jet (x*y) - F.jet x * F.jet y)‖ ≤ ‖x*y‖ := by
    refine F.scale_bound (mul_ne_zero hx hy) (by simp) ?_
    rw [mul_sub]
    exact sub_mem (F.scale_mem _ (F.jet_spec _).2 (by simp))
      (F.scale_mem _ (F.frac_mul (F.jet_spec _).2 (F.jet_spec _).2) (by simp))
  rw [snd_sub, DualNumber.snd_mul, F.fst_jet, F.fst_jet, norm_mul] at h
  rw [sub_sub, mul_comm y]
  exact h

end Fontaine
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_FontaineWitt
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.pair_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.pair_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param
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

open Perfection

attribute [local instance] OAI.NumberTheory.Beal.Jets.WittBuild.instFactNotIsUnitSubtypePadicComplexValNatPrimeMemValuationSubringOCCast
attribute [local instance] OAI.NumberTheory.Beal.Jets.WittBuild.instIsDomainB
variable {p}

open WittVector

variable (p)

lemma untilt_flat (x) (hx : ‖x‖ ≤ 1) :
    ((flat p x).untilt : ℂ_[p]) = x := by
  rw [flat, dite_eq_left hx]
  exact congrArg Subtype.val (surj_untilt _).choose_spec

def model : Fontaine p where
  A := W p
  θ := θ p
  norm_le := norm_le
  unit := unit
  T := MonoidHom.mrange (t p)
  T_zero := ⟨0, by simp [t]⟩
  T_dvd := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ h
    unfold t at h
    rw [θ_t, θ_t] at h
    exact map_dvd (t p) (dvd_of_untilt h)
  bracket x := t p (flat p x)
  bracket_mem _ := ⟨_, rfl⟩
  bracket_spec hx := (θ_t _).trans (untilt_flat p _ hx)
  ker := ker (untilt_flat p _ (norm_p_lt_one _ _).le)
  frob := Φ p
  frob_mem := by
    rintro s _ ⟨x,rfl⟩
    refine ⟨(φ p s).symm x, (Φ p s).injective ?_⟩
    rw [Φ_t, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  frob_teich := by
    rintro s _ ⟨x,rfl⟩
    rw [Φ_t, ← map_pow]
    rfl
  lift m := lift p m
  hom_ext hp f g h := eq_of_apply_teichmuller_eq f g hp (fun x => h _ ⟨x,rfl⟩)

end WittBuild

end OAI.NumberTheory.Beal.Jets
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_PrismTensor
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAdicCompleteSubtypeMemValuationSubringIntegersSpanSingletonSetCast _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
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

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

/-! ## Arithmetic embeddings -/

lemma branch_norm (σ : Branch p K) (x : 𝓞 K) : ‖σ x‖ ≤ 1 :=
  (PPlace.abv_ofHom p σ x) ▸ (PPlace.ofHom p σ).val.abv_le_one x

open IsLocalRing in
lemma unram_ext (hd : ‖(discr K : ℂ_[p])‖ = 1)
    {σ τ : Branch p K} (h : ∀ x : 𝓞 K, ‖σ x - τ x‖ < 1) : σ = τ := by
  classical
  let s (σ : Branch p K) : Sol (Int.castRingHom (OC p)) (𝓞 K) :=
    ⟨(restriction σ).codRestrict _ (branch_norm σ),
      fun x => by rw [eq_intCast (algebraMap ℤ (𝓞 K)) x, map_intCast]; rfl⟩
  have hs : Sol.IsSplitting s := by
    rw [Sol.IsSplitting.iff_isUnit_det (arithBasis p K), Local.isUnit_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow]
    change ‖algebraMap (OC p) ℂ_[p] _‖ ^ 2 = 1
    rw [RingHom.map_det, ← norm_pow]
    exact (congrArg norm branch_det).trans hd
  apply (hs.map (residue (OC p))).injective
  refine Sol.ext (fun x => ?_)
  rw [Sol.map_apply, Sol.map_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    Local.mem_maximalIdeal_iff_norm]
  exact h x

/-! ## Tensor extension -/

open scoped TensorProduct

variable (F : Fontaine p)

lemma norm_ev_le (s) (σ : Branch p K) (x) : ‖F.ev s σ x‖ ≤ 1 := by
  induction x using OAI.tensorInductionOn with
  | tmul a b =>
    change ‖F.atShift s a * σ b‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (F.norm_atShift_le ..)).trans (branch_norm ..)
  | add x y hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma norm_ev_le_of_dvd (s) (σ : Branch p K) {x y} (h : x ∣ y) :
    ‖F.ev s σ y‖ ≤ ‖F.ev s σ x‖ := by
  obtain ⟨_, rfl⟩ := h
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_ev_le ..)

end Fontaine
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_PrismSeparation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding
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

def v (σ : Branch p K) : FinPlace K := (PPlace.ofHom p σ).val

@[simp] lemma v_abv (σ : Branch p K) x : (v σ).abv x = ‖σ x‖ :=
  PPlace.abv_ofHom ..

lemma Match.place {σ τ : Branch p K} (h : Match σ τ) : v σ = v τ := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  refine Ideal.IsMaximal.eq_of_le inferInstance (v τ).isPrime.ne_top (fun x hx => ?_)
  rw [← FinPlace.abv_lt_one_iff, v_abv] at hx ⊢
  have hlt : ‖σ x ^ p.val‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx p.prop.ne_zero
  rw [← sub_add_cancel (τ x) (σ x ^ p.val)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (h x) hlt)

section Inertia

variable [IsGalois ℚ K]

lemma card_inertia (P : FinPlace K) :
    Nat.card (P.asIdeal.inertia Gal(K/ℚ)) = P.e := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (P.asIdeal.under ℤ),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ P.asIdeal Gal(K/ℚ)]
  rfl

lemma card_match (σ : Branch p K) :
    Nat.card {τ // Match σ τ} ≤ (v σ).e := by
  rcases isEmpty_or_nonempty {τ // Match σ τ} with h|⟨⟨τ,ht⟩⟩
  · simp
  let := τ.toAlgebra
  let e : Branch p K ≃ Gal(K/ℚ) :=
    (RingHom.equivRatAlgHom K ℂ_[p]).trans (Normal.algHomEquivAut ℚ ℂ_[p] K)
  have he υ x : τ (e υ x) = υ x := RingHom.congr_fun (e.symm_apply_apply υ) x
  rw [ht.place, ← card_inertia]
  have hm υ (hu : Match σ υ) : e υ ∈ (v τ).asIdeal.inertia Gal(K/ℚ) := by
    intro x
    change _ ∈ (v τ).asIdeal
    rw [← FinPlace.abv_lt_one_iff, v_abv]
    change ‖τ (e υ x - x)‖ < 1
    rw [map_sub, he]
    exact hu.overlap ht x
  exact Nat.card_le_card_of_injective (fun υ => ⟨_, hm υ υ.property⟩)
    (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))

end Inertia

def radius (σ : Branch p K) := (v σ).step⁻¹

lemma rad_pos (σ : Branch p K) : 0 < radius σ :=
  inv_pos.mpr (v σ).step_pos

lemma rad_lt (σ : Branch p K) : radius σ < 1 :=
  inv_lt_one_of_one_lt₀ (v σ).one_lt_step

lemma rad_pow (σ : Branch p K) :
    radius σ ^ (v σ).e = ‖(p.val : ℂ_[p])‖ := by
  have e1 : (v σ).step ^ (v σ).e = ((v σ).resPrime.val : ℝ) := FinPlace.step_pow_e _
  have e2 : (v σ).resPrime.val = p.val := (PPlace.ofHom p σ).property
  have e3 : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ := Local.norm_p _ _
  rw [radius, inv_pow, e1, e3, e2]

lemma rad_attained (σ : Branch p K) : ∃ x : 𝓞 K, ‖σ x‖ = radius σ := by
  obtain ⟨x,hx⟩ := (v σ).valuation_exists_uniformizer' K
  refine ⟨x, ?_⟩
  rw [← v_abv, radius, ← zpow_neg_one, FinPlace.abv_eq_step_zpow_iff]
  exact hx

variable (F : Fontaine p)

/-- vanishing test element -/
def test (s : ℕ) (σ : Branch p K) (x : 𝓞 K) : F.R K :=
  F.const K x - F.incl K (F.br s (σ x))

lemma ev_test (s) (σ τ : Branch p K) (x) :
    F.ev s τ (F.test s σ x) = τ x - σ x := by
  rw [test, map_sub, ev_const, ev_incl, F.br_spec _ (branch_norm ..)]

lemma ev_test_self (s) (σ : Branch p K) (x) :
    F.ev s σ (F.test s σ x) = 0 := by rw [ev_test, sub_self]

lemma ev_succ_test (s) (σ τ : Branch p K) (x) :
    F.ev (s+1) τ (F.test s σ x) = τ x - σ x ^ p.val := by
  rw [test, map_sub, ev_const, ev_incl, F.br_succ _ (branch_norm ..)]

open Filter in
/-- A mismatch detector. -/
lemma mismatch (s) {σ τ : Branch p K} (h : ¬ Match σ τ) :
    ∃ x, F.ev s σ x = 0 ∧ F.ev (s+1) τ x = 1 ∧
       ∀ υ, Match σ υ → ‖F.ev (s+1) υ x‖ < radius σ := by
  have : ∃ y : 𝓞 K, 1 ≤ ‖τ y - σ y ^ p.val‖ := by
    unfold Match at h
    simpa using h
  obtain ⟨y,hy⟩ := this
  rw [← F.ev_succ_test s] at hy
  let c := (F.ev (s+1) τ (F.test s σ y))⁻¹
  have hc : ‖c‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy
  let z := F.test s σ y * F.incl K (F.br (s+1) c)
  have hp : ∀ᶠ n : ℕ in atTop, ∀ υ, Match σ υ → ‖F.ev (s+1) υ z‖ ^ n < radius σ := by
    refine eventually_all.mpr (fun υ => eventually_all.mpr (fun hu => ?_))
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ?_).eventually
      (gt_mem_nhds (rad_pos σ))
    calc
      _ ≤ ‖F.ev (s+1) υ (F.test s σ y)‖ := F.norm_ev_le_of_dvd _ _ (dvd_mul_right ..)
      _ < 1 := by rw [ev_succ_test]; exact hu _
  obtain ⟨n,hn,hp'⟩ := ((eventually_gt_atTop 0).and hp).exists
  refine ⟨z ^ n, ?_, ?_, fun υ hu => by rw [map_pow, norm_pow]; exact hp' υ hu⟩
  · rw [map_pow, show F.ev s σ z = 0 by rw [map_mul, ev_test_self, zero_mul], zero_pow hn.ne']
  · rw [map_pow, map_mul, ev_incl, F.br_spec _ hc,
      mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hy)), one_pow]

lemma separate (s) (σ : Branch p K) (T : Finset (Branch p K))
    (h : ∀ τ ∈ T, ¬ Match σ τ) :
    ∃ x, F.ev s σ x = 0 ∧ (∀ τ ∈ T, F.ev (s+1) τ x = 1) ∧
       ∀ υ, Match σ υ → ‖F.ev (s+1) υ x‖ = radius σ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy⟩ := rad_attained σ
    refine ⟨F.test s σ y, F.ev_test_self .., by simp, fun υ hu => ?_⟩
    have h' : ‖υ y‖ = radius σ := by rwa [← v_abv, ← hu.place, v_abv]
    rw [ev_succ_test, norm_sub_of_lt, h']
    rw [norm_pow, hy, h']
    simpa using pow_lt_pow_right_of_lt_one₀ (rad_pos σ) (rad_lt σ) p.prop.one_lt
  | @insert τ T _ ih =>
    obtain ⟨x,hx,hxT,hxm⟩ := ih (fun υ hu => h _ (Finset.mem_insert_of_mem hu))
    obtain ⟨y,hy,hyt,hym⟩ := F.mismatch s (h _ (Finset.mem_insert_self τ T))
    refine ⟨x - (x-1)*y, by simp [hx,hy], ?_, ?_⟩
    · intro υ hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · simp [hyt]
      · simp [hxT _ hu]
    · intro υ hu
      rw [map_sub, norm_sub_of_lt, hxm _ hu]
      rw [hxm _ hu]
      exact (F.norm_ev_le_of_dvd _ _ (dvd_mul_left ..)).trans_lt (hym _ hu)

variable [IsGalois ℚ K]

lemma candidate (s) (σ : Branch p K) :
    ∃ x, F.ev s σ x = 0 ∧ (∏ τ, ‖F.ev (s+1) τ x‖) = ‖(p.val : ℂ_[p])‖ := by
  classical
  obtain ⟨x,hx,hxt,hxm⟩ := F.separate s σ (Finset.univ.filter (fun τ => ¬ Match σ τ))
    (fun τ ht => (Finset.mem_filter.mp ht).2)
  refine ⟨x,hx,(F.kernel_prod_bound hx).antisymm ?_⟩
  rw [← rad_pow σ, ← Fintype.prod_subtype_mul_prod_subtype (Match σ)]
  have h1 (τ : {τ // Match σ τ}) := hxm τ τ.property
  have h2 (τ : {τ // ¬ Match σ τ}) := hxt τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,τ.property⟩)
  simp only [h1,h2,norm_one,Finset.prod_const,one_pow,mul_one,Finset.card_univ]
  apply pow_le_pow_of_le_one (rad_pos σ).le (rad_lt σ).le
  simpa [Nat.card_eq_fintype_card] using card_match σ

variable (K) in
/-- Factorization theorem. -/
lemma factor (s) :
    ∃ e : Branch p K → F.R K, F.xi K s = ∏ σ, e σ ∧ ∀ σ, F.ev s σ (e σ) = 0 := by
  classical
  choose e he hp using F.candidate (K := K) s
  -- Their product divisible by ξ; and the forward-shift test
  -- detects that the quotient has to be a unit.
  obtain ⟨u,hu⟩ := F.xi_dvd s (∏ σ, e σ) (fun σ => by
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ _) (he σ))
  have hu' : IsUnit u := by
    apply F.unit_of_prod (s+1)
    have h : (∏ τ, ‖F.ev (s+1) τ (∏ σ, e σ)‖) =
        ‖(p.val : ℂ_[p])‖ ^ Fintype.card (Branch p K) := by
      simp only [map_prod,norm_prod]
      rw [Finset.prod_comm]
      simp only [hp,Finset.prod_const,Finset.card_univ]
    rw [hu] at h
    simp only [map_mul,norm_mul,norm_ev_xi_succ,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ] at h
    exact (mul_eq_left₀ (pow_pos (normP_pos p) _).ne').mp h |>.ge
  -- Absorb the unit in any branch.
  obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp hu'
  let τ : Branch p K := Classical.ofNonempty
  refine ⟨fun σ => e σ * (if σ = τ then z else 1), ?_, fun σ => by rw [map_mul, he, zero_mul]⟩
  rw [Finset.prod_mul_distrib, hu, mul_assoc, Fintype.prod_ite_eq', ← hz, mul_one]

end Fontaine
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_PrismConstruction
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

open NumberField

namespace Fontaine

variable {p : Nat.Primes} (F : Fontaine p)
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

def eta (s : ℕ) : Branch p K → F.R K := (F.factor K s).choose

variable (K) in
lemma xi_eq (s) : F.xi K s = ∏ σ, F.eta s σ :=
  (F.factor K s).choose_spec.1

lemma eta_dvd (s) (σ : Branch p K) : F.eta s σ ∣ F.xi K s := by
  rw [F.xi_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ σ)

lemma ev_eta (s) (σ : Branch p K) : F.ev s σ (F.eta s σ) = 0 :=
  (F.factor K s).choose_spec.2 σ

lemma kernel (s) (σ : Branch p K) (x) : F.ev s σ x = 0 ↔ F.eta s σ ∣ x := by
  classical
  constructor
  · intro hx
    let c := ∏ τ ∈ Finset.univ.erase σ, F.eta s τ
    have hc : F.xi K s = F.eta s σ * c := by
      rw [F.xi_eq]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ σ)).symm
    have reg := F.xi_regular K s
    rw [hc, mul_mem_nonZeroDivisors] at reg
    have h (τ) : F.ev s τ (x*c) = 0 := by
      rw [map_mul, mul_eq_zero]
      by_cases h : τ = σ
      · exact Or.inl (by rwa [h])
      right
      unfold c
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) (F.ev_eta ..)
    obtain ⟨y,hy⟩ := F.xi_dvd s _ h
    exact ⟨y, (mul_cancel_right_mem_nonZeroDivisors reg.2).mp
      (by rw [hy, hc, mul_right_comm])⟩
  · rintro ⟨_,rfl⟩
    rw [map_mul, F.ev_eta, zero_mul]

lemma test_dvd (s) (σ : Branch p K) (x) : F.eta s σ ∣ F.test s σ x :=
  (F.kernel ..).mp (F.ev_test_self ..)

lemma ev_eta_ne {s t} {σ τ : Branch p K} (hne : (s,σ) ≠ (t,τ)) :
    F.ev s σ (F.eta t τ) ≠ 0 := by
  intro h
  have vanish {x} (hx : F.eta t τ ∣ x) : F.ev s σ x = 0 := by
    obtain ⟨_,rfl⟩ := hx
    rw [map_mul, h, zero_mul]
  by_cases hs : s = t
  · subst t
    refine hne (Prod.ext rfl (branch_ext (fun x => sub_eq_zero.mp ?_)))
    rw [← F.ev_test s]
    exact vanish (F.test_dvd ..)
  · have := vanish (F.eta_dvd ..)
    rw [xi, F.ev_incl] at this
    exact F.atShift_ξ_ne hs this

lemma contact_unram (hd : ‖(discr K : ℂ_[p])‖ = 1)
    (s) {σ τ : Branch p K} (hne : σ ≠ τ) : ‖F.ev s σ (F.eta s τ)‖ = 1 := by
  refine (F.norm_ev_le ..).eq_or_lt.resolve_right (fun h => ?_)
  refine hne (unram_ext hd (fun x => ?_))
  rw [← F.ev_test s]
  exact lt_of_le_of_lt (F.norm_ev_le_of_dvd _ _ (F.test_dvd ..)) h

lemma contact_frob (hd : ‖(discr K : ℂ_[p])‖ = 1)
    (s) (σ τ : Branch p K) (hm : Match σ τ) :
    ‖F.ev (s+1) τ (F.eta s σ)‖ = ‖(p.val : ℂ_[p])‖ := by
  refine le_antisymm ?_ ?_
  · have := F.kernel_prod_bound (F.ev_eta s σ)
    rwa [Finset.prod_eq_single_of_mem τ (Finset.mem_univ _) ?_] at this
    intro υ _ hne
    refine (F.norm_ev_le ..).eq_or_lt.resolve_right (fun h => ?_)
    have hu : Match σ υ := by
      intro x
      rw [← F.ev_succ_test s]
      exact lt_of_le_of_lt (F.norm_ev_le_of_dvd _ _ (F.test_dvd ..)) h
    exact hne (unram_ext hd (hu.overlap hm))
  · rw [← F.norm_ev_xi_succ s τ]
    exact F.norm_ev_le_of_dvd _ _ (F.eta_dvd ..)

variable (K) in
lemma contact_discr [LinearOrder (Branch p K)] (s) :
    Real.log ‖(discr K : ℂ_[p])‖ ≥
      2 * ∑ σ : Branch p K, ∑ τ ∈ Finset.univ.filter (· < σ),
        Real.log ‖F.ev s σ (F.eta s τ)‖ := by
  let T (σ : Branch p K) := Finset.univ.filter (· < σ)
  let x σ := ∏ τ ∈ T σ, F.eta s τ
  let M := Matrix.of fun σ τ => F.ev s σ (x τ)
  have ht : M.BlockTriangular OrderDual.toDual := by
    intro σ τ h
    change F.ev s σ (∏ υ ∈ T τ, F.eta s υ) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ σ,h⟩) (F.ev_eta ..)
  have hm σ : ‖M σ σ‖ = ∏ τ ∈ T σ, ‖F.ev s σ (F.eta s τ)‖ := by
    rw [← norm_prod, ← map_prod]
    rfl
  have hp σ τ (h : τ ∈ T σ) : 0 < ‖F.ev s σ (F.eta s τ)‖ := by
    have : τ < σ := (Finset.mem_filter.mp h).2
    exact norm_pos_iff.mpr (F.ev_eta_ne (fun e => this.ne' (congrArg Prod.snd e)))
  have hdiag σ : 0 < ‖M σ σ‖ := (hm σ).symm ▸ Finset.prod_pos (hp σ)
  have h : ‖M.det‖ ^ 2 ≤ _ := F.ev_det_bound s x
  rw [M.det_of_isLowerTriangular ht, norm_prod] at h
  refine le_trans (le_of_eq ?_) (Real.log_le_log
    (pow_pos (Finset.prod_pos (fun σ _ => hdiag σ)) _) h)
  rw [Real.log_pow, Real.log_prod (fun σ _ => (hdiag σ).ne'), Nat.cast_ofNat]
  refine congrArg _ (Finset.sum_congr rfl (fun σ _ => ?_))
  rw [hm, Real.log_prod (fun τ h => (hp σ τ h).ne')]

/-! ## First-order formula -/

open DualNumber TrivSqZeroExt

omit [NumberField K] [IsGalois ℚ K] in
def dualEv (s : ℕ) (σ : Branch p K) : F.R K →+* DualNumber ℂ_[p] :=
  F.pair (F.dual.comp (F.frob s).toRingHom)
    ((algebraMap ℂ_[p] _).comp (restriction σ))

section
omit [NumberField K] [IsGalois ℚ K]

lemma dualEv_incl (s) (σ : Branch p K) (x) :
    F.dualEv s σ (F.incl K x) = F.dual (F.frob s x) := F.pair_incl ..

lemma dualEv_const (s) (σ : Branch p K) (x) :
    F.dualEv s σ (F.const K x) = ⟨σ x, 0⟩ := F.pair_const ..

lemma fst_dualEv (s) (σ : Branch p K) (x) : fst (F.dualEv s σ x) = F.ev s σ x := by
  let r := (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom
  have : r.comp (F.dualEv s σ) = F.ev s σ := by
    apply F.pair_ext <;> intro y
    · rw [RingHom.comp_apply, dualEv_incl, ev_incl]
      exact F.fst_dual _
    · rw [RingHom.comp_apply, dualEv_const, ev_const]; rfl
  exact RingHom.congr_fun this x

lemma dualEv_xi (s) (σ : Branch p K) :
    F.dualEv s σ (F.xi K s) = ⟨0,-1⟩ := by
  rw [xi, dualEv_incl, F.frob_ξ]
  ext <;> simp

variable (K) in
def teich (s) (x) := F.incl K (F.br s x)

lemma dualEv_teich (s) (σ : Branch p K) {x} (hx : ‖x‖ ≤ 1) :
    F.dualEv s σ (F.teich K s x) = ⟨x, F.D x⟩ := by
  rw [teich, dualEv_incl, F.frob_br]
  exact TrivSqZeroExt.ext ((F.fst_dual _).trans (F.bracket_spec hx)) (F.D_of hx)

end

lemma dualSq (s) (σ : Branch p K) (x) (h : F.dualEv s σ x = 0) :
    F.eta s σ ^ 2 ∣ x := by
  obtain ⟨y,rfl⟩ := (F.kernel s σ x).mp (by rw [← fst_dualEv, h]; rfl)
  obtain ⟨z,hz⟩ := F.eta_dvd s σ
  have : snd (F.dualEv s σ (F.xi K s * y)) = 0 := by
    rw [hz, mul_right_comm, map_mul, h, zero_mul]
    rfl
  rw [map_mul, DualNumber.snd_mul, dualEv_xi, fst_dualEv] at this
  rw [sq]
  exact mul_dvd_mul_left _ ((F.kernel s σ y).mp (by simpa using this))

/-! ## Prism -/

variable (K)

def prism : Prism p K where
  R := F.R K
  of := F.const K
  ev i := F.ev i.1 i.2
  ev_of i := F.ev_const i.1 i.2
  norm_ev_le_one i := F.norm_ev_le i.1 i.2
  isTeich x := ∃ y ∈ F.T, F.incl K y = x
  teich_zero := ⟨_, F.T_zero, map_zero _⟩
  teich_one := ⟨_, F.T.one_mem, map_one _⟩
  teich_mul := by
    rintro _ _ ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩
    exact ⟨_, F.T.mul_mem hx hy, map_mul ..⟩
  teich_ne := by
    rintro _ ⟨y,hy,rfl⟩ hn i
    rw [ev_incl]
    exact F.atShift_T_ne _ hy (fun h => hn (by rw [h, map_zero]))
  teich_consistent := by
    rintro _ ⟨y,hy,rfl⟩ s n σ τ
    rw [ev_incl, ev_incl]
    exact F.atShift_add_T s n hy
  teich := F.teich K
  isTeich_teich s x := ⟨_, F.br_mem s x, rfl⟩
  ev_teich s σ x hx := (F.ev_incl ..).trans (F.br_spec s hx)
  xi := F.xi K
  xi_def s := by rw [xi, ξ, map_sub, map_natCast]; rfl
  eta i := F.eta i.1 i.2
  xi_eq_prod := F.xi_eq K
  xi_regular := F.xi_regular K
  ker i := F.kernel i.1 i.2
  ev_eta_ne h := F.ev_eta_ne h
  D := F.D
  D_zero := F.D_zero
  D_add := F.D_add
  D_mul := F.D_mul
  clear i a b x z hx hz h he := by
    apply F.dualSq
    rw [map_sub, map_mul, map_mul, map_add, map_mul, map_mul]
    apply TrivSqZeroExt.ext <;>
      simp only [fst_sub, snd_sub, fst_add, snd_add, fst_mul, DualNumber.snd_mul] <;>
      simp [dualEv_teich _ _ _ hz, dualEv_teich _ _ _ hx, dualEv_teich _ _ _ h,
        dualEv_const, dualEv_xi, he] <;> ring
  contact_discr := F.contact_discr K
  contact_unram := F.contact_unram
  contact_frob := F.contact_frob

end Fontaine

end OAI.NumberTheory.Beal.Jets
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_WittGerm
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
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
open OAI.NumberTheory.ABC.Witt Filter

variable {ι : Type}
variable (u : Filter ι) (X : ι → Type) [∀ i, CommRing (X i)]

namespace GermRing

variable {X}

variable {u}

variable {Y : ι → Type} [∀ i, CommRing (Y i)]

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def rawW : W p n (∀ i, X i) →+* GermRing u (fun i => W p n (X i)) :=
  (mk u).comp (RingHom.pi fun i => W.map (Pi.evalRingHom X i))

def descW : W p n (GermRing u X) →+* GermRing u (fun i => W p n (X i)) :=
  RingHom.liftOfSurjective (W.map (p := p) (s := n) (mk (X := X) u))
    (W.map_surj (p := p) (n := n) (mk (X := X) u) (surj u (X := X))) ⟨rawW, by
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    have h : ∀ᶠ i in u, ∀ j, x.slot j i = 0 := by
      refine eventually_all.mpr fun j => eq_zero.mp ?_
      rw [← W.slot_map, hx, W.slot_zero]
    exact eq_zero.mpr (h.mono fun i hi => W.ext fun j => (hi j).trans (W.slot_zero _).symm)⟩

def witt : WittVector p (GermRing u X) →+* GermRing u (fun i => W p n (X i)) :=
  descW.comp W.ofFull

end GermRing
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Certificate
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Mat.instMonoid _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup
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

/-- Frame coordinate chart for the candidate tuple. -/
structure Chart where
  A : Form Diff
  d : Diff

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
noncomputable def mainForm : InvData Diff → Diff → Diff → Form Diff :=
  (let cse_0 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 3) (nat_lit 2)));
let cse_1 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2)));
let cse_2 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 7) (nat_lit 2)));
let cse_3 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2)));
let cse_4 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 5) (nat_lit 2)));
let cse_5 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2)));
fun (d : OAI.NumberTheory.Beal.Klein.InvData OAI.NumberTheory.Beal.Diff) (r s : OAI.NumberTheory.Beal.Diff) ↦
let cse_0_1 := Nat.mul d.4.1;
let cse_1_1 := Nat.mul d.2.2;
let cse_2_1 := Nat.mul d.2.1;
let cse_3_1 := Nat.mul d.4.2;
let cse_4_1 := Nat.mul (nat_lit 0) r.2;
let cse_5_1 := Nat.mul (nat_lit 0) r.1;
let cse_6 := Nat.mul (nat_lit 0) d.1.2;
let cse_7 := Nat.mul (nat_lit 0) d.4.1;
let cse_8 := Nat.mul (nat_lit 0) d.1.1;
let cse_9 := Nat.sub r.2 r.1;
let cse_10 := Nat.mul (nat_lit 0) d.2.2;
let cse_11 := Nat.sub s.2 s.1;
let cse_12 := Nat.mul (nat_lit 0) d.4.2;
let cse_13 := Nat.mul (nat_lit 18) d.2.2;
let cse_14 := Nat.mul (nat_lit 0) d.2.1;
let cse_15 := Nat.mul (nat_lit 18) d.2.1;
let cse_16 := Nat.pow cse_9;
let cse_17 := Nat.add cse_14;
let cse_18 := Nat.pow cse_11;
let cse_19 := Nat.sub d.2.2 d.2.1;
let cse_20 := Nat.add cse_12;
let cse_21 := Nat.sub d.3.2 d.3.1;
let cse_22 := Nat.add cse_7;
let cse_23 := Nat.add cse_10;
let cse_24 := Nat.sub d.1.2 d.1.1;
let cse_25 := Nat.pow cse_24;
let cse_26 := Nat.pow cse_21;
let cse_27 := Nat.pow cse_19;
let cse_28 := cse_0 (cse_16 (nat_lit 3));
let cse_29 := cse_3 (cse_16 (nat_lit 2));
let cse_30 := cse_0 (cse_18 (nat_lit 3));
let cse_31 := cse_3 (cse_18 (nat_lit 2));
let cse_32 := cse_5 (cse_27 (nat_lit 4));
let cse_33 := cse_2 (cse_25 (nat_lit 7));
let cse_34 := cse_3 (cse_27 (nat_lit 2));
let cse_35 := Nat.mul cse_29;
let cse_36 := cse_1 (cse_25 (nat_lit 6));
let cse_37 := Nat.mul cse_31;
let cse_38 := Nat.mul (cse_5 (cse_18 (nat_lit 4)));
let cse_39 := Nat.mul cse_30;
let cse_40 := cse_3 (cse_25 (nat_lit 2));
let cse_41 := cse_5 (cse_25 (nat_lit 4));
let cse_42 := cse_0 (cse_27 (nat_lit 3));
let cse_43 := Nat.mul (cse_5 (cse_16 (nat_lit 4)));
let cse_44 := cse_4 (cse_25 (nat_lit 5));
let cse_45 := cse_0 (cse_26 (nat_lit 3));
let cse_46 := cse_4 (cse_27 (nat_lit 5));
let cse_47 := cse_1 (cse_27 (nat_lit 6));
let cse_48 := Nat.mul cse_28;
let cse_49 := cse_3 (cse_26 (nat_lit 2));
let cse_50 := cse_0 (cse_25 (nat_lit 3));
let cse_51 := cse_2 (cse_27 (nat_lit 7));
let cse_52 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) r.2) cse_5_1);
let cse_53 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) r.1) cse_4_1);
let cse_54 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) r.2) cse_5_1);
let cse_55 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) r.1) cse_4_1);
let cse_56 := Nat.mul (Nat.add (Nat.mul (nat_lit 108) d.2.1) cse_10);
let cse_57 := Nat.mul (nat_lit 0) cse_50;
let cse_58 := Nat.mul (Nat.add (Nat.mul (nat_lit 34020) d.2.1) cse_10);
let cse_59 := Nat.mul (Nat.add cse_13 cse_14);
let cse_60 := Nat.mul (Nat.add (Nat.mul (nat_lit 2322) d.2.1) cse_10);
let cse_61 := Nat.mul (Nat.add cse_15 cse_10);
let cse_62 := Nat.mul (Nat.add (Nat.mul (nat_lit 135) d.2.2) cse_14);
let cse_63 := Nat.mul (cse_20 (Nat.mul (nat_lit 4) d.4.1));
let cse_64 := Nat.mul (Nat.add (Nat.mul (nat_lit 432) d.2.2) cse_14);
let cse_65 := Nat.mul (Nat.add (Nat.mul (nat_lit 326592) d.2.1) cse_10);
let cse_66 := Nat.mul (nat_lit 0) cse_32;
let cse_67 := Nat.pow (Nat.add (Nat.sub s.1 s.2) cse_11);
let cse_68 := Nat.mul (Nat.add (Nat.mul (nat_lit 5) d.2.2) cse_14);
let cse_69 := Nat.mul (Nat.add (Nat.mul (nat_lit 2376) d.2.2) cse_14);
let cse_70 := Nat.mul (cse_20 (Nat.mul (nat_lit 18) d.4.1));
let cse_71 := Nat.mul (cse_17 cse_13);
let cse_72 := Nat.mul (cse_17 (Nat.mul (nat_lit 78) d.2.2));
let cse_73 := Nat.mul (Nat.add (Nat.mul (nat_lit 1944) d.2.1) cse_10);
let cse_74 := Nat.mul (Nat.add (Nat.mul (nat_lit 9) d.1.2) cse_8);
let cse_75 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) d.2.2) cse_14);
let cse_76 := Nat.mul (Nat.add (Nat.mul (nat_lit 24) d.2.1) cse_10);
let cse_77 := Nat.mul (Nat.add (Nat.mul (nat_lit 3888) d.2.1) cse_10);
let cse_78 := Nat.pow (Nat.add (Nat.sub r.1 r.2) cse_9);
let cse_79 := Nat.mul (cse_23 (Nat.mul (nat_lit 78) d.2.1));
let cse_80 := Nat.mul (Nat.add (Nat.mul (nat_lit 15) d.2.2) cse_14);
let cse_81 := Nat.mul (Nat.add (Nat.mul (nat_lit 12) d.2.1) cse_10);
let cse_82 := Nat.mul (Nat.add (Nat.mul (nat_lit 2781) d.2.1) cse_10);
let cse_83 := Nat.mul (cse_23 (Nat.mul (nat_lit 2) d.2.1));
let cse_84 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) d.1.2) cse_8);
let cse_85 := Nat.mul (Nat.add (Nat.mul (nat_lit 524880) d.2.2) cse_14);
let cse_86 := Nat.mul (Nat.add (Nat.mul (nat_lit 34020) d.2.2) cse_14);
let cse_87 := Nat.mul (Nat.add (Nat.mul (nat_lit 36) d.4.1) cse_12);
let cse_88 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) d.1.1) cse_6);
let cse_89 := Nat.mul (Nat.add (Nat.mul (nat_lit 4860) d.4.1) cse_12);
let cse_90 := Nat.mul (Nat.add (Nat.mul (nat_lit 486) d.2.1) cse_10);
let cse_91 := Nat.mul (cse_23 cse_15);
let cse_92 := Nat.mul (Nat.add (Nat.mul (nat_lit 5) d.2.1) cse_10);
let cse_93 := Nat.mul (nat_lit 0) cse_47;
let cse_94 := Nat.mul (Nat.add (Nat.mul (nat_lit 2781) d.2.2) cse_14);
let cse_95 := Nat.mul (Nat.add (Nat.mul (nat_lit 258) d.2.1) cse_10);
let cse_96 := Nat.mul (Nat.add (Nat.mul (nat_lit 12) d.2.2) cse_14);
let cse_97 := Nat.mul (Nat.add (Nat.mul (nat_lit 2322) d.2.2) cse_14);
let cse_98 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) d.1.2) cse_8);
let cse_99 := Nat.mul (Nat.add (Nat.mul (nat_lit 2376) d.2.1) cse_10);
let cse_100 := Nat.mul (Nat.add (Nat.mul (nat_lit 432) d.2.1) cse_10);
let cse_101 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) d.1.1) cse_6);
let cse_102 := Nat.mul (cse_17 (Nat.mul (nat_lit 2) d.2.2));
let cse_103 := Nat.mul (nat_lit 0) cse_46;
let cse_104 := Nat.mul (nat_lit 0) cse_33;
let cse_105 := Nat.mul (Nat.add (Nat.mul (nat_lit 93) d.2.2) cse_14);
let cse_106 := Nat.mul (Nat.add (Nat.mul (nat_lit 1944) d.2.2) cse_14);
let cse_107 := Nat.mul (Nat.add (Nat.mul (nat_lit 501552) d.2.2) cse_14);
let cse_108 := Nat.mul (cse_22 (Nat.mul (nat_lit 4) d.4.2));
let cse_109 := Nat.mul (Nat.add (Nat.mul (nat_lit 367416) d.2.1) cse_10);
let cse_110 := Nat.mul (nat_lit 0) cse_40;
let cse_111 := Nat.mul (Nat.add (Nat.mul (nat_lit 93) d.2.1) cse_10);
let cse_112 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) d.4.1) cse_12);
let cse_113 := Nat.mul (Nat.add (Nat.mul (nat_lit 27) d.4.2) cse_7);
let cse_114 := Nat.mul (cse_23 (Nat.mul (nat_lit 126) d.2.1));
let cse_115 := Nat.mul (Nat.add (Nat.mul (nat_lit 24) d.2.2) cse_14);
let cse_116 := Nat.mul (Nat.add (Nat.mul (nat_lit 9) d.1.1) cse_6);
let cse_117 := Nat.mul (Nat.add (Nat.mul (nat_lit 4860) d.4.2) cse_7);
let cse_118 := Nat.mul (cse_22 (Nat.mul (nat_lit 18) d.4.2));
let cse_119 := Nat.mul (Nat.add (Nat.mul (nat_lit 36) d.4.2) cse_7);
let cse_120 := Nat.mul (Nat.add (Nat.mul (nat_lit 135) d.2.1) cse_10);
let cse_121 := Nat.mul (nat_lit 0) cse_34;
let cse_122 := Nat.mul (Nat.add (Nat.mul (nat_lit 324) d.2.1) cse_10);
let cse_123 := Nat.mul (cse_17 (Nat.mul (nat_lit 126) d.2.2));
let cse_124 := Nat.mul (Nat.add (Nat.mul (nat_lit 324) d.2.2) cse_14);
let cse_125 := Nat.mul (Nat.add (Nat.mul (nat_lit 108) d.2.2) cse_14);
let cse_126 := Nat.mul (nat_lit 0) cse_41;
let cse_127 := Nat.mul (Nat.add (Nat.mul (nat_lit 258) d.2.2) cse_14);
let cse_128 := Nat.mul (Nat.add (Nat.mul (nat_lit 3888) d.2.2) cse_14);
let cse_129 := Nat.mul (Nat.add (Nat.mul (nat_lit 501552) d.2.1) cse_10);
let cse_130 := Nat.mul (nat_lit 0) cse_42;
let cse_131 := Nat.mul (Nat.add (Nat.mul (nat_lit 326592) d.2.2) cse_14);
let cse_132 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) d.4.2) cse_7);
let cse_133 := Nat.mul (Nat.add (Nat.mul (nat_lit 27) d.4.1) cse_12);
let cse_134 := Nat.mul (Nat.add (Nat.mul (nat_lit 367416) d.2.2) cse_14);
let cse_135 := Nat.mul (Nat.add (Nat.mul (nat_lit 524880) d.2.1) cse_10);
let cse_136 := Nat.mul (nat_lit 0) cse_44;
let cse_137 := Nat.mul (Nat.add (Nat.mul (nat_lit 486) d.2.2) cse_14);
let cse_138 := Nat.mul (nat_lit 0) cse_36;
let cse_139 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) d.2.1) cse_10);
let cse_140 := Nat.mul (Nat.add (Nat.mul (nat_lit 15) d.2.1) cse_10);
let cse_141 := cse_78 (nat_lit 2);
let cse_142 := cse_67 (nat_lit 2);
let cse_143 := cse_67 (nat_lit 3);
let cse_144 := cse_78 (nat_lit 3);
let cse_145 := Nat.add cse_66;
let cse_146 := Nat.add cse_103;
let cse_147 := Nat.add cse_93;
let cse_148 := Nat.mul cse_143;
let cse_149 := Nat.mul cse_144;
let cse_150 := Nat.pow (Nat.add (Nat.sub d.3.1 d.3.2) cse_21);
let cse_151 := Nat.mul (cse_67 (nat_lit 4));
let cse_152 := Nat.pow (Nat.add (Nat.sub d.1.1 d.1.2) cse_24);
let cse_153 := Nat.pow (Nat.add (Nat.sub d.2.1 d.2.2) cse_19);
let cse_154 := Nat.mul cse_142;
let cse_155 := Nat.mul (cse_78 (nat_lit 4));
let cse_156 := Nat.mul cse_141;
let cse_157 := cse_152 (nat_lit 6);
let cse_158 := cse_152 (nat_lit 7);
let cse_159 := cse_152 (nat_lit 8);
let cse_160 := cse_152 (nat_lit 9);
let cse_161 := cse_153 (nat_lit 5);
let cse_162 := cse_153 (nat_lit 6);
let cse_163 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 8) (nat_lit 2))) (cse_25 (nat_lit 8));
let cse_164 := cse_152 (nat_lit 5);
let cse_165 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 11) (nat_lit 2))) (cse_25 (nat_lit 11));
let cse_166 := cse_153 (nat_lit 2);
let cse_167 := cse_153 (nat_lit 7);
let cse_168 := cse_150 (nat_lit 2);
let cse_169 := cse_152 (nat_lit 4);
let cse_170 := cse_152 (nat_lit 2);
let cse_171 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 9) (nat_lit 2))) (cse_25 (nat_lit 9));
let cse_172 := cse_153 (nat_lit 3);
let cse_173 := cse_150 (nat_lit 3);
let cse_174 := cse_153 (nat_lit 4);
let cse_175 := cse_152 (nat_lit 3);
let cse_176 := cse_152 (nat_lit 11);
let cse_177 := Nat.mul (nat_lit 0) cse_175;
let cse_178 := Nat.mul (nat_lit 0) cse_166;
let cse_179 := Nat.mul (nat_lit 0) cse_157;
let cse_180 := Nat.mul (nat_lit 0) cse_158;
let cse_181 := Nat.mul (nat_lit 0) cse_162;
let cse_182 := Nat.mul (nat_lit 0) cse_169;
let cse_183 := Nat.mul (nat_lit 0) cse_164;
let cse_184 := Nat.mul (nat_lit 0) cse_170;
let cse_185 := Nat.mul (nat_lit 0) cse_174;
let cse_186 := Nat.mul (nat_lit 0) cse_172;
let cse_187 := Nat.mul (nat_lit 0) cse_161;
let cse_188 := Nat.add cse_187;
let cse_189 := Nat.add cse_185;
let cse_190 := Nat.add cse_181;
let cse_191 := Nat.mul (Nat.add (cse_53 s.1) (cse_52 s.2));
let cse_192 := Nat.mul (Nat.add (cse_53 s.2) (cse_52 s.1));
let cse_193 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) cse_29) (Nat.mul (nat_lit 0) cse_141));
let cse_194 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) cse_28) (Nat.mul (nat_lit 0) cse_144));
let cse_195 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) cse_144) (Nat.mul (nat_lit 0) cse_28));
let cse_196 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) cse_141) (Nat.mul (nat_lit 0) cse_29));
let cse_197 := Nat.add (cse_108 d.1.1) (cse_63 d.1.2);
let cse_198 := Nat.add (cse_102 d.4.2) (cse_83 d.4.1);
let cse_199 := Nat.add (cse_108 d.1.2) (cse_63 d.1.1);
let cse_200 := Nat.add (cse_102 d.4.1) (cse_83 d.4.2);
let cse_201 := Nat.mul (Nat.add (cse_111 d.1.2) (cse_105 d.1.1));
let cse_202 := Nat.mul (Nat.add (cse_60 d.4.1) (cse_97 d.4.2));
let cse_203 := Nat.mul (Nat.add (cse_133 d.1.2) (cse_113 d.1.1));
let cse_204 := Nat.mul (Nat.add (cse_120 d.1.2) (cse_62 d.1.1));
let cse_205 := Nat.mul (Nat.add (cse_71 d.4.2) (cse_91 d.4.1));
let cse_206 := Nat.mul (Nat.add (cse_60 d.4.2) (cse_97 d.4.1));
let cse_207 := Nat.mul (Nat.add (cse_120 d.1.1) (cse_62 d.1.2));
let cse_208 := Nat.mul (Nat.add (cse_133 d.1.1) (cse_113 d.1.2));
let cse_209 := Nat.mul (Nat.add (cse_95 d.4.1) (cse_127 d.4.2));
let cse_210 := Nat.mul (Nat.add (cse_95 d.4.2) (cse_127 d.4.1));
let cse_211 := Nat.mul (Nat.add (cse_111 d.1.1) (cse_105 d.1.2));
let cse_212 := Nat.mul (Nat.add (cse_72 d.4.1) (cse_79 d.4.2));
let cse_213 := Nat.mul (Nat.add (cse_72 d.4.2) (cse_79 d.4.1));
let cse_214 := Nat.mul (Nat.add (cse_71 d.4.1) (cse_91 d.4.2));
let cse_215 := Nat.mul (Nat.add (cse_140 d.4.2) (cse_80 d.4.1));
let cse_216 := Nat.mul (Nat.add (cse_140 d.4.1) (cse_80 d.4.2));
let cse_217 := Nat.mul (Nat.add (Nat.mul (nat_lit 7524) cse_34) cse_178);
let cse_218 := Nat.mul (Nat.add (Nat.mul (nat_lit 1411) cse_161) cse_103);
let cse_219 := Nat.mul (Nat.add (Nat.mul (nat_lit 189) cse_32) cse_185);
let cse_220 := Nat.mul (Nat.add (Nat.mul (nat_lit 9396) cse_34) cse_178);
let cse_221 := Nat.mul (Nat.add (Nat.mul (nat_lit 62415) cse_161) cse_103);
let cse_222 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) cse_172) cse_130);
let cse_223 := Nat.mul (Nat.add (Nat.mul (nat_lit 29808) cse_34) cse_178);
let cse_224 := Nat.mul (Nat.add (Nat.mul (nat_lit 5688) cse_166) cse_121);
let cse_225 := Nat.mul (Nat.add (Nat.mul (nat_lit 216) cse_166) cse_121);
let cse_226 := Nat.mul (Nat.add (Nat.mul (nat_lit 43) cse_174) cse_66);
let cse_227 := Nat.mul (Nat.add (Nat.mul (nat_lit 101412) cse_166) cse_121);
let cse_228 := Nat.mul (cse_188 (Nat.mul (nat_lit 115) cse_46));
let cse_229 := Nat.mul (Nat.add (Nat.mul (nat_lit 105948) cse_172) cse_130);
let cse_230 := Nat.mul (Nat.add (Nat.mul (nat_lit 1152) cse_172) cse_130);
let cse_231 := Nat.mul (Nat.add (Nat.mul (nat_lit 8) cse_32) cse_185);
let cse_232 := Nat.mul (Nat.add (Nat.mul (nat_lit 972) cse_34) cse_178);
let cse_233 := Nat.mul (Nat.add (Nat.mul (nat_lit 16848) cse_172) cse_130);
let cse_234 := Nat.mul (Nat.add (Nat.mul (nat_lit 7524) cse_166) cse_121);
let cse_235 := Nat.mul (Nat.add (Nat.mul (nat_lit 27) cse_166) cse_121);
let cse_236 := Nat.mul (Nat.add (Nat.mul (nat_lit 86) cse_42) cse_186);
let cse_237 := Nat.mul (Nat.add (Nat.mul (nat_lit 2673) cse_41) cse_182);
let cse_238 := Nat.mul (Nat.add (Nat.mul (nat_lit 3438) cse_42) cse_186);
let cse_239 := Nat.mul (Nat.add (Nat.mul (nat_lit 62415) cse_46) cse_187);
let cse_240 := Nat.mul (cse_146 (Nat.mul (nat_lit 3273) cse_161));
let cse_241 := Nat.mul (Nat.add (Nat.mul (nat_lit 37) cse_172) cse_130);
let cse_242 := Nat.mul (Nat.add (Nat.mul (nat_lit 27) cse_34) cse_178);
let cse_243 := Nat.mul (Nat.add (Nat.mul (nat_lit 27) cse_172) cse_130);
let cse_244 := Nat.mul (Nat.add (Nat.mul (nat_lit 828) cse_34) cse_178);
let cse_245 := Nat.mul (Nat.add (Nat.mul (nat_lit 134) cse_42) cse_186);
let cse_246 := Nat.mul (Nat.add (Nat.mul (nat_lit 36) cse_50) cse_177);
let cse_247 := Nat.mul (Nat.add (Nat.mul (nat_lit 43) cse_32) cse_185);
let cse_248 := Nat.mul (Nat.add (Nat.mul (nat_lit 972) cse_166) cse_121);
let cse_249 := Nat.mul (Nat.add (Nat.mul (nat_lit 3912) cse_47) cse_181);
let cse_250 := Nat.mul (Nat.add (Nat.mul (nat_lit 428976) cse_42) cse_186);
let cse_251 := Nat.mul (Nat.add (Nat.mul (nat_lit 101412) cse_34) cse_178);
let cse_252 := Nat.mul (Nat.add (Nat.mul (nat_lit 134) cse_172) cse_130);
let cse_253 := Nat.mul (Nat.add (Nat.mul (nat_lit 191349) cse_172) cse_130);
let cse_254 := Nat.mul (Nat.add (Nat.mul (nat_lit 42) cse_34) cse_178);
let cse_255 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) cse_166) cse_121);
let cse_256 := Nat.mul (Nat.add (Nat.mul (nat_lit 191349) cse_42) cse_186);
let cse_257 := Nat.mul (Nat.add cse_121 (Nat.mul (nat_lit 7) cse_166));
let cse_258 := Nat.mul (Nat.add (Nat.mul (nat_lit 36) cse_170) cse_110);
let cse_259 := Nat.mul (cse_145 (Nat.mul (nat_lit 1491) cse_174));
let cse_260 := Nat.mul (Nat.add (Nat.mul (nat_lit 3912) cse_162) cse_93);
let cse_261 := Nat.mul (Nat.add (Nat.mul (nat_lit 34992) cse_33) cse_180);
let cse_262 := Nat.mul (Nat.add (Nat.mul (nat_lit 45846) cse_32) cse_185);
let cse_263 := Nat.mul (Nat.add (Nat.mul (nat_lit 237) cse_32) cse_185);
let cse_264 := Nat.mul (Nat.add (Nat.mul (nat_lit 216) cse_34) cse_178);
let cse_265 := Nat.mul (cse_188 (Nat.mul (nat_lit 3273) cse_46));
let cse_266 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) cse_34) cse_178);
let cse_267 := Nat.mul (Nat.add (Nat.mul (nat_lit 27) cse_170) cse_110);
let cse_268 := Nat.mul (Nat.add (Nat.mul (nat_lit 86) cse_172) cse_130);
let cse_269 := Nat.mul (Nat.add (Nat.mul (nat_lit 11398887) cse_32) cse_185);
let cse_270 := Nat.mul (Nat.add (Nat.mul (nat_lit 648) cse_44) cse_183);
let cse_271 := Nat.mul (Nat.add (Nat.mul (nat_lit 16848) cse_42) cse_186);
let cse_272 := Nat.mul (Nat.add (Nat.mul (nat_lit 250776) cse_166) cse_121);
let cse_273 := Nat.mul (Nat.add (Nat.mul (nat_lit 3888) cse_36) cse_179);
let cse_274 := Nat.mul (Nat.add (Nat.mul (nat_lit 2673) cse_169) cse_126);
let cse_275 := Nat.mul (Nat.add (Nat.mul (nat_lit 6570) cse_166) cse_121);
let cse_276 := Nat.mul (Nat.add (Nat.mul (nat_lit 828) cse_166) cse_121);
let cse_277 := Nat.mul (Nat.add (Nat.mul (nat_lit 45846) cse_174) cse_66);
let cse_278 := Nat.mul (Nat.add (Nat.mul (nat_lit 3438) cse_172) cse_130);
let cse_279 := Nat.mul (Nat.add (Nat.mul (nat_lit 3933) cse_166) cse_121);
let cse_280 := Nat.mul (Nat.add (Nat.mul (nat_lit 8) cse_174) cse_66);
let cse_281 := Nat.mul (Nat.add cse_186 (Nat.mul (nat_lit 7) cse_42));
let cse_282 := Nat.mul (Nat.add (Nat.mul (nat_lit 6570) cse_34) cse_178);
let cse_283 := Nat.mul (Nat.add (Nat.mul (nat_lit 162) cse_175) cse_57);
let cse_284 := Nat.mul (Nat.add (Nat.mul (nat_lit 3888) cse_157) cse_138);
let cse_285 := Nat.mul (Nat.add (Nat.mul (nat_lit 324) cse_41) cse_182);
let cse_286 := Nat.mul (Nat.add cse_130 (Nat.mul (nat_lit 7) cse_172));
let cse_287 := Nat.mul (Nat.add (Nat.mul (nat_lit 1152) cse_42) cse_186);
let cse_288 := Nat.mul (Nat.add (Nat.mul (nat_lit 105948) cse_42) cse_186);
let cse_289 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) cse_42) cse_186);
let cse_290 := Nat.mul (Nat.add (Nat.mul (nat_lit 34992) cse_158) cse_104);
let cse_291 := Nat.mul (Nat.add (Nat.mul (nat_lit 72) cse_166) cse_121);
let cse_292 := Nat.mul (Nat.add (Nat.mul (nat_lit 27) cse_40) cse_184);
let cse_293 := Nat.mul (Nat.add (Nat.mul (nat_lit 73) cse_161) cse_103);
let cse_294 := Nat.mul (Nat.add (Nat.mul (nat_lit 162) cse_50) cse_177);
let cse_295 := Nat.mul (Nat.add (Nat.mul (nat_lit 20951460) cse_34) cse_178);
let cse_296 := Nat.mul (Nat.add (Nat.mul (nat_lit 11) cse_161) cse_103);
let cse_297 := Nat.mul (Nat.add (Nat.mul (nat_lit 29) cse_174) cse_66);
let cse_298 := Nat.mul (Nat.add (Nat.mul (nat_lit 1944) cse_44) cse_183);
let cse_299 := Nat.mul (cse_189 (Nat.mul (nat_lit 41) cse_32));
let cse_300 := Nat.mul (Nat.add (Nat.mul (nat_lit 99) cse_174) cse_66);
let cse_301 := Nat.mul (Nat.add (Nat.mul (nat_lit 11398887) cse_174) cse_66);
let cse_302 := Nat.mul (Nat.add (Nat.mul (nat_lit 73) cse_46) cse_187);
let cse_303 := Nat.mul (Nat.add (Nat.mul (nat_lit 9396) cse_166) cse_121);
let cse_304 := Nat.mul (Nat.add (Nat.mul (nat_lit 72) cse_34) cse_178);
let cse_305 := Nat.mul (Nat.add (Nat.mul (nat_lit 11) cse_46) cse_187);
let cse_306 := Nat.mul (Nat.add (Nat.mul (nat_lit 1944) cse_164) cse_136);
let cse_307 := Nat.mul (Nat.add (Nat.mul (nat_lit 36) cse_40) cse_184);
let cse_308 := Nat.mul (Nat.add (Nat.mul (nat_lit 96) cse_166) cse_121);
let cse_309 := Nat.mul (Nat.add (Nat.mul (nat_lit 99) cse_32) cse_185);
let cse_310 := Nat.mul (cse_189 (Nat.mul (nat_lit 1491) cse_32));
let cse_311 := Nat.mul (Nat.add (Nat.mul (nat_lit 27) cse_42) cse_186);
let cse_312 := Nat.mul (Nat.add (Nat.mul (nat_lit 1411) cse_46) cse_187);
let cse_313 := Nat.mul (Nat.add (Nat.mul (nat_lit 648) cse_164) cse_136);
let cse_314 := Nat.mul (Nat.add (Nat.mul (nat_lit 1908) cse_166) cse_121);
let cse_315 := Nat.mul (Nat.add (Nat.mul (nat_lit 147) cse_34) cse_178);
let cse_316 := Nat.mul (cse_145 (Nat.mul (nat_lit 41) cse_174));
let cse_317 := Nat.mul (Nat.add (Nat.mul (nat_lit 221) cse_162) cse_93);
let cse_318 := Nat.mul (Nat.add (Nat.mul (nat_lit 5688) cse_34) cse_178);
let cse_319 := Nat.mul (Nat.add (Nat.mul (nat_lit 221) cse_47) cse_181);
let cse_320 := Nat.mul (Nat.add (Nat.mul (nat_lit 147) cse_166) cse_121);
let cse_321 := Nat.mul (Nat.add (Nat.mul (nat_lit 42) cse_166) cse_121);
let cse_322 := Nat.mul (Nat.add (Nat.mul (nat_lit 360) cse_42) cse_186);
let cse_323 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) cse_172) cse_130);
let cse_324 := Nat.mul (Nat.add (Nat.mul (nat_lit 360) cse_172) cse_130);
let cse_325 := Nat.mul (Nat.add (Nat.mul (nat_lit 237) cse_174) cse_66);
let cse_326 := Nat.mul (cse_146 (Nat.mul (nat_lit 115) cse_161));
let cse_327 := Nat.mul (Nat.add (Nat.mul (nat_lit 5988) cse_32) cse_185);
let cse_328 := Nat.mul (Nat.add (Nat.mul (nat_lit 29) cse_32) cse_185);
let cse_329 := Nat.mul (Nat.add (Nat.mul (nat_lit 1620) cse_34) cse_178);
let cse_330 := Nat.mul (Nat.add (Nat.mul (nat_lit 3933) cse_34) cse_178);
let cse_331 := Nat.mul (Nat.add (Nat.mul (nat_lit 731916) cse_172) cse_130);
let cse_332 := Nat.mul (Nat.add (Nat.mul (nat_lit 37) cse_42) cse_186);
let cse_333 := Nat.mul (Nat.add (Nat.mul (nat_lit 189) cse_174) cse_66);
let cse_334 := Nat.mul (Nat.add (Nat.mul (nat_lit 5988) cse_174) cse_66);
let cse_335 := Nat.mul (Nat.add (Nat.mul (nat_lit 1908) cse_34) cse_178);
let cse_336 := Nat.mul (Nat.add cse_178 (Nat.mul (nat_lit 7) cse_34));
let cse_337 := Nat.mul (Nat.add (Nat.mul (nat_lit 36) cse_175) cse_57);
let cse_338 := Nat.mul (Nat.add (Nat.mul (nat_lit 324) cse_169) cse_126);
let cse_339 := Nat.mul (Nat.add (Nat.mul (nat_lit 731916) cse_42) cse_186);
let cse_340 := Nat.mul (Nat.add (Nat.mul (nat_lit 29808) cse_166) cse_121);
let cse_341 := Nat.mul (Nat.add (Nat.mul (nat_lit 250776) cse_34) cse_178);
let cse_342 := Nat.mul (Nat.add (Nat.mul (nat_lit 20951460) cse_166) cse_121);
let cse_343 := Nat.mul (Nat.add (Nat.mul (nat_lit 1620) cse_166) cse_121);
let cse_344 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) cse_42) cse_186);
let cse_345 := Nat.mul (Nat.add (Nat.mul (nat_lit 428976) cse_172) cse_130);
let cse_346 := Nat.mul (Nat.add (Nat.mul (nat_lit 96) cse_34) cse_178);
let cse_347 := Nat.add cse_42 (Nat.add (cse_101 d.3.2) (cse_84 d.3.1));
let cse_348 := Nat.mul (Nat.add (cse_55 cse_142) (cse_54 cse_31));
let cse_349 := Nat.mul (Nat.add (cse_55 cse_31) (cse_54 cse_142));
let cse_350 := Nat.mul (Nat.add (cse_53 cse_30) (cse_52 cse_143));
let cse_351 := Nat.mul (Nat.add (cse_53 cse_143) (cse_52 cse_30));
let cse_352 := Nat.add cse_172 (Nat.add (cse_101 d.3.1) (cse_84 d.3.2));
let cse_353 := Nat.add (cse_118 cse_170) (cse_70 cse_40);
let cse_354 := Nat.add (cse_118 cse_40) (cse_70 cse_170);
let cse_355 := Nat.mul (Nat.add (cse_122 cse_169) (cse_124 cse_41));
let cse_356 := Nat.mul (Nat.add (cse_99 cse_41) (cse_69 cse_169));
let cse_357 := Nat.mul (Nat.add (cse_76 cse_175) (cse_115 cse_50));
let cse_358 := Nat.mul (Nat.add (cse_81 cse_40) (cse_96 cse_170));
let cse_359 := Nat.mul (Nat.add (cse_90 cse_175) (cse_137 cse_50));
let cse_360 := Nat.mul (Nat.add (cse_76 cse_50) (cse_115 cse_175));
let cse_361 := Nat.mul (Nat.add (cse_99 cse_169) (cse_69 cse_41));
let cse_362 := Nat.mul (Nat.add (cse_82 cse_40) (cse_94 cse_170));
let cse_363 := Nat.mul (Nat.add (cse_122 cse_41) (cse_124 cse_169));
let cse_364 := Nat.mul (Nat.add (cse_109 cse_36) (cse_134 cse_157));
let cse_365 := Nat.mul (Nat.add (cse_58 cse_44) (cse_86 cse_164));
let cse_366 := Nat.mul (Nat.add (cse_61 cse_40) (cse_59 cse_170));
let cse_367 := Nat.mul (Nat.add (cse_58 cse_164) (cse_86 cse_44));
let cse_368 := Nat.mul (Nat.add (cse_82 cse_170) (cse_94 cse_40));
let cse_369 := Nat.mul (Nat.add (cse_81 cse_170) (cse_96 cse_40));
let cse_370 := Nat.mul (Nat.add (cse_109 cse_157) (cse_134 cse_36));
let cse_371 := Nat.mul (Nat.add (cse_61 cse_170) (cse_59 cse_40));
let cse_372 := Nat.mul (Nat.add (cse_90 cse_50) (cse_137 cse_175));
let cse_373 := Nat.add (Nat.add (cse_123 cse_40) (cse_114 cse_170)) d.3.1;
let cse_374 := Nat.add (Nat.add (cse_123 cse_170) (cse_114 cse_40)) d.3.2;
let cse_375 := Nat.mul (Nat.add (cse_196 s.1) (cse_193 s.2));
let cse_376 := Nat.mul (Nat.add (cse_195 s.1) (cse_194 s.2));
let cse_377 := Nat.mul (Nat.add (cse_196 s.2) (cse_193 s.1));
let cse_378 := Nat.mul (Nat.add (cse_195 s.2) (cse_194 s.1));
let cse_379 := Nat.add (cse_212 d.1.1) (cse_213 d.1.2);
let cse_380 := Nat.add (cse_212 d.1.2) (cse_213 d.1.1);
let cse_381 := Nat.mul (Nat.add (cse_252 d.1.1) (cse_245 d.1.2));
let cse_382 := Nat.mul (Nat.add (cse_291 d.1.2) (cse_304 d.1.1));
let cse_383 := Nat.mul (Nat.add (cse_243 d.1.1) (cse_311 d.1.2));
let cse_384 := Nat.mul (Nat.add (cse_320 d.4.1) (cse_315 d.4.2));
let cse_385 := Nat.mul (Nat.add (cse_333 d.1.1) (cse_219 d.1.2));
let cse_386 := Nat.mul (Nat.add (cse_333 d.1.2) (cse_219 d.1.1));
let cse_387 := Nat.mul (Nat.add (cse_321 d.1.1) (cse_254 d.1.2));
let cse_388 := Nat.mul (Nat.add (cse_279 d.4.1) (cse_330 d.4.2));
let cse_389 := Nat.mul (Nat.add (cse_320 d.4.2) (cse_315 d.4.1));
let cse_390 := Nat.mul (Nat.add (cse_252 d.1.2) (cse_245 d.1.1));
let cse_391 := Nat.mul (Nat.add (cse_243 d.1.2) (cse_311 d.1.1));
let cse_392 := Nat.mul (Nat.add (cse_321 d.1.2) (cse_254 d.1.1));
let cse_393 := Nat.mul (Nat.add (cse_279 d.4.2) (cse_330 d.4.1));
let cse_394 := Nat.mul (Nat.add (cse_291 d.1.1) (cse_304 d.1.2));
let cse_395 := Nat.mul (Nat.add (cse_196 cse_142) (cse_193 cse_31));
let cse_396 := Nat.mul (Nat.add (cse_196 cse_31) (cse_193 cse_142));
let cse_397 := Nat.add (cse_207 cse_49) (cse_204 cse_168);
let cse_398 := Nat.add (cse_207 cse_168) (cse_204 cse_49);
let cse_399 := Nat.mul (Nat.add (cse_224 cse_175) (cse_318 cse_50));
let cse_400 := Nat.mul (Nat.add (cse_275 cse_170) (cse_282 cse_40));
let cse_401 := Nat.mul (Nat.add (cse_275 cse_40) (cse_282 cse_170));
let cse_402 := Nat.mul (Nat.add (cse_308 cse_170) (cse_346 cse_40));
let cse_403 := Nat.mul (Nat.add (cse_227 cse_169) (cse_251 cse_41));
let cse_404 := Nat.mul (Nat.add (cse_253 cse_175) (cse_256 cse_50));
let cse_405 := Nat.mul (Nat.add (cse_278 cse_40) (cse_238 cse_170));
let cse_406 := Nat.mul (Nat.add (cse_224 cse_50) (cse_318 cse_175));
let cse_407 := Nat.mul (Nat.add (cse_253 cse_50) (cse_256 cse_175));
let cse_408 := Nat.mul (Nat.add (cse_308 cse_40) (cse_346 cse_170));
let cse_409 := Nat.mul (Nat.add (cse_278 cse_170) (cse_238 cse_40));
let cse_410 := Nat.mul (Nat.add (cse_343 cse_50) (cse_329 cse_175));
let cse_411 := Nat.mul (Nat.add (cse_343 cse_175) (cse_329 cse_50));
let cse_412 := Nat.mul (Nat.add (cse_227 cse_41) (cse_251 cse_169));
let cse_413 := Nat.add (Nat.add (cse_209 cse_40) (cse_210 cse_170)) (Nat.add (cse_0_1 d.3.1) (cse_3_1 d.3.2));
let cse_414 := Nat.add (Nat.add (cse_209 cse_170) (cse_210 cse_40)) (Nat.add (cse_0_1 d.3.2) (cse_3_1 d.3.1));
let cse_415 := Nat.add (Nat.add (cse_214 cse_170) (cse_205 cse_40)) (Nat.add (cse_112 d.3.1) (cse_132 d.3.2));
let cse_416 := Nat.add (Nat.add (cse_214 cse_40) (cse_205 cse_170)) (Nat.add (cse_112 d.3.2) (cse_132 d.3.1));
let cse_417 := Nat.add (Nat.add (cse_241 d.1.1) (cse_332 d.1.2)) (Nat.add (cse_56 cse_41) (cse_125 cse_169));
let cse_418 := Nat.add (Nat.add (cse_336 d.4.2) (cse_257 d.4.1)) (Nat.add (cse_87 cse_175) (cse_119 cse_50));
let cse_419 := Nat.add (Nat.add (cse_241 d.1.2) (cse_332 d.1.1)) (Nat.add (cse_56 cse_169) (cse_125 cse_41));
let cse_420 := Nat.add (Nat.add (cse_336 d.4.1) (cse_257 d.4.2)) (Nat.add (cse_87 cse_50) (cse_119 cse_175));
let cse_421 := Nat.add (cse_384 d.1.2) (cse_389 d.1.1);
let cse_422 := Nat.add (cse_384 d.1.1) (cse_389 d.1.2);
let cse_423 := Nat.add (Nat.add (Nat.add cse_32 (Nat.add (cse_234 cse_50) (cse_217 cse_175))) (Nat.add (cse_211 d.3.2) (cse_201 d.3.1))) (Nat.add (Nat.mul (nat_lit 1944) cse_157) cse_138);
let cse_424 := Nat.add (Nat.add (Nat.add cse_174 (Nat.add (cse_234 cse_175) (cse_217 cse_50))) (Nat.add (cse_211 d.3.1) (cse_201 d.3.2))) (Nat.add (Nat.mul (nat_lit 1944) cse_36) cse_179);
let cse_425 := Nat.add (Nat.add (Nat.add (cse_281 d.4.1) (cse_286 d.4.2)) (Nat.add (cse_202 cse_175) (cse_206 cse_50))) (Nat.add (cse_208 d.3.1) (cse_203 d.3.2));
let cse_426 := Nat.add (Nat.add (Nat.add (cse_281 d.4.2) (cse_286 d.4.1)) (Nat.add (cse_202 cse_50) (cse_206 cse_175))) (Nat.add (cse_208 d.3.2) (cse_203 d.3.1));
let cse_427 := Nat.add (Nat.add (Nat.add (Nat.add (cse_268 cse_40) (cse_236 cse_170)) (Nat.add (cse_255 d.3.2) (cse_266 d.3.1))) (Nat.add (cse_100 cse_44) (cse_64 cse_164))) (Nat.add (cse_337 d.3.1) (cse_246 d.3.2));
let cse_428 := Nat.add (Nat.add (Nat.add (Nat.add (cse_268 cse_170) (cse_236 cse_40)) (Nat.add (cse_255 d.3.1) (cse_266 d.3.2))) (Nat.add (cse_100 cse_164) (cse_64 cse_44))) (Nat.add (cse_337 d.3.2) (cse_246 d.3.1));
let cse_429 := Nat.add (Nat.add (Nat.add (cse_388 cse_170) (cse_393 cse_40)) (Nat.add (cse_216 d.3.2) (cse_215 d.3.1))) (Nat.add (cse_89 cse_164) (cse_117 cse_44));
let cse_430 := Nat.add (Nat.add (Nat.add (cse_388 cse_40) (cse_393 cse_170)) (Nat.add (cse_216 d.3.1) (cse_215 d.3.2))) (Nat.add (cse_89 cse_44) (cse_117 cse_164));
let cse_431 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_299 d.1.2) (cse_316 d.1.1)) (Nat.add (cse_276 cse_41) (cse_244 cse_169))) (Nat.add (cse_369 d.3.1) (cse_358 d.3.2))) (Nat.add (Nat.mul (nat_lit 3888) cse_33) cse_180)) cse_49;
let cse_432 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_299 d.1.1) (cse_316 d.1.2)) (Nat.add (cse_276 cse_169) (cse_244 cse_41))) (Nat.add (cse_369 d.3.2) (cse_358 d.3.1))) (Nat.add (Nat.mul (nat_lit 3888) cse_158) cse_104)) cse_168;
let cse_433 := Nat.add (Nat.add (Nat.add (Nat.add (cse_188 (Nat.mul (nat_lit 2) cse_46)) (Nat.add (cse_324 cse_175) (cse_322 cse_50))) (Nat.add (cse_387 d.3.1) (cse_392 d.3.2))) (Nat.add (cse_73 cse_157) (cse_106 cse_36))) (Nat.add (cse_338 d.3.2) (cse_285 d.3.1));
let cse_434 := Nat.add (Nat.add (Nat.add (Nat.add (cse_146 (Nat.mul (nat_lit 2) cse_161)) (Nat.add (cse_324 cse_50) (cse_322 cse_175))) (Nat.add (cse_387 d.3.2) (cse_392 d.3.1))) (Nat.add (cse_73 cse_36) (cse_106 cse_157))) (Nat.add (cse_338 d.3.1) (cse_285 d.3.2));
let cse_435 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_310 cse_170) (cse_259 cse_40)) (Nat.add (cse_323 d.3.2) (cse_289 d.3.1))) (Nat.add (cse_303 cse_164) (cse_220 cse_44))) (Nat.add (cse_359 d.3.1) (cse_372 d.3.2))) (Nat.add (cse_116 cse_168) (cse_74 cse_49));
let cse_436 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_310 cse_40) (cse_259 cse_170)) (Nat.add (cse_323 d.3.1) (cse_289 d.3.2))) (Nat.add (cse_303 cse_44) (cse_220 cse_164))) (Nat.add (cse_359 d.3.2) (cse_372 d.3.1))) (Nat.add (cse_116 cse_49) (cse_74 cse_168));
let cse_437 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_325 cse_170) (cse_263 cse_40)) (Nat.add (cse_222 d.3.1) (cse_344 d.3.2))) (Nat.add (cse_314 cse_164) (cse_335 cse_44))) (Nat.add (cse_357 d.3.1) (cse_360 d.3.2))) (Nat.add (Nat.mul (nat_lit 3888) cse_159) (Nat.mul (nat_lit 0) cse_163))) (Nat.add (cse_88 cse_49) (cse_98 cse_168));
let cse_438 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_325 cse_40) (cse_263 cse_170)) (Nat.add (cse_222 d.3.2) (cse_344 d.3.1))) (Nat.add (cse_314 cse_44) (cse_335 cse_164))) (Nat.add (cse_357 d.3.2) (cse_360 d.3.1))) (Nat.add (Nat.mul (nat_lit 3888) cse_163) (Nat.mul (nat_lit 0) cse_159))) (Nat.add (cse_88 cse_168) (cse_98 cse_49));
let cse_439 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_228 d.1.1) (cse_326 d.1.2)) (Nat.add (cse_345 cse_41) (cse_250 cse_169))) (Nat.add (cse_400 d.3.2) (cse_401 d.3.1))) (Nat.add (cse_65 cse_158) (cse_131 cse_33))) (Nat.add (cse_139 cse_49) (cse_75 cse_168))) (Nat.add (cse_306 d.3.1) (cse_298 d.3.2));
let cse_440 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_293 d.1.2) (cse_302 d.1.1)) (Nat.add (cse_230 cse_41) (cse_287 cse_169))) (Nat.add (cse_402 d.3.1) (cse_408 d.3.2))) (Nat.add (cse_77 cse_33) (cse_128 cse_158))) (Nat.add (cse_92 cse_168) (cse_68 cse_49))) (Nat.add (cse_313 d.3.1) (cse_270 d.3.2));
let cse_441 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_293 d.1.1) (cse_302 d.1.2)) (Nat.add (cse_230 cse_169) (cse_287 cse_41))) (Nat.add (cse_402 d.3.2) (cse_408 d.3.1))) (Nat.add (cse_77 cse_158) (cse_128 cse_33))) (Nat.add (cse_92 cse_49) (cse_68 cse_168))) (Nat.add (cse_313 d.3.2) (cse_270 d.3.1));
let cse_442 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_228 d.1.2) (cse_326 d.1.1)) (Nat.add (cse_345 cse_169) (cse_250 cse_41))) (Nat.add (cse_400 d.3.1) (cse_401 d.3.2))) (Nat.add (cse_65 cse_33) (cse_131 cse_158))) (Nat.add (cse_139 cse_168) (cse_75 cse_49))) (Nat.add (cse_306 d.3.2) (cse_298 d.3.1));
let cse_443 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_265 cse_170) (cse_240 cse_40)) (Nat.add (cse_297 d.3.2) (cse_328 d.3.1))) (Nat.add (cse_233 cse_44) (cse_271 cse_164))) (Nat.add (cse_411 d.3.1) (cse_410 d.3.2))) cse_398;
let cse_444 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_265 cse_40) (cse_240 cse_170)) (Nat.add (cse_297 d.3.1) (cse_328 d.3.2))) (Nat.add (cse_233 cse_164) (cse_271 cse_44))) (Nat.add (cse_411 d.3.2) (cse_410 d.3.1))) cse_397;
let cse_445 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_147 (Nat.mul (nat_lit 7) cse_162)) (Nat.add (cse_334 cse_175) (cse_327 cse_50))) (Nat.add (cse_381 d.3.1) (cse_390 d.3.2))) (Nat.add (cse_340 cse_157) (cse_223 cse_36))) (Nat.add (cse_361 d.3.2) (cse_356 d.3.1))) (Nat.add (cse_258 cse_49) (cse_307 cse_168));
let cse_446 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_190 (Nat.mul (nat_lit 7) cse_47)) (Nat.add (cse_334 cse_50) (cse_327 cse_175))) (Nat.add (cse_381 d.3.2) (cse_390 d.3.1))) (Nat.add (cse_340 cse_36) (cse_223 cse_157))) (Nat.add (cse_361 d.3.1) (cse_356 d.3.2))) (Nat.add (cse_258 cse_168) (cse_307 cse_49));
let cse_447 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_218 cse_40) (cse_312 cse_170)) (Nat.add (cse_280 d.3.1) (cse_231 d.3.2))) (Nat.add (cse_229 cse_164) (cse_288 cse_44))) (Nat.add (cse_399 d.3.1) (cse_406 d.3.2))) (Nat.add (cse_129 cse_159) (cse_107 cse_163))) cse_398) (Nat.add (cse_284 d.3.2) (cse_273 d.3.1));
let cse_448 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_218 cse_170) (cse_312 cse_40)) (Nat.add (cse_280 d.3.2) (cse_231 d.3.1))) (Nat.add (cse_229 cse_44) (cse_288 cse_164))) (Nat.add (cse_399 d.3.2) (cse_406 d.3.1))) (Nat.add (cse_129 cse_163) (cse_107 cse_159))) cse_397) (Nat.add (cse_284 d.3.1) (cse_273 d.3.2));
let cse_449 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_317 d.1.1) (cse_319 d.1.2)) (Nat.add (cse_277 cse_41) (cse_262 cse_169))) (Nat.add (cse_409 d.3.2) (cse_405 d.3.1))) (Nat.add (cse_272 cse_33) (cse_341 cse_158))) (Nat.add (cse_235 cse_49) (cse_242 cse_168))) (Nat.add (cse_367 d.3.1) (cse_365 d.3.2))) (Nat.add (cse_283 cse_168) (cse_294 cse_49));
let cse_450 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_317 d.1.2) (cse_319 d.1.1)) (Nat.add (cse_277 cse_169) (cse_262 cse_41))) (Nat.add (cse_409 d.3.1) (cse_405 d.3.2))) (Nat.add (cse_272 cse_158) (cse_341 cse_33))) (Nat.add (cse_235 cse_168) (cse_242 cse_49))) (Nat.add (cse_367 d.3.2) (cse_365 d.3.1))) (Nat.add (cse_283 cse_49) (cse_294 cse_168));
let cse_451 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 0) cse_51) (Nat.mul (nat_lit 7) cse_167)) (Nat.add (cse_221 cse_50) (cse_239 cse_175))) (Nat.add (cse_385 d.3.2) (cse_386 d.3.1))) (Nat.add (cse_331 cse_157) (cse_339 cse_36))) (Nat.add (cse_403 d.3.1) (cse_412 d.3.2))) (Nat.add (cse_135 cse_160) (cse_85 cse_171))) (Nat.add (cse_368 cse_168) (cse_362 cse_49))) (Nat.add (cse_290 d.3.1) (cse_261 d.3.2))) (Nat.add (Nat.mul (nat_lit 18) cse_173) (Nat.mul (nat_lit 0) cse_45));
let cse_452 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (nat_lit 0) cse_167) (Nat.mul (nat_lit 7) cse_51)) (Nat.add (cse_221 cse_175) (cse_239 cse_50))) (Nat.add (cse_385 d.3.1) (cse_386 d.3.2))) (Nat.add (cse_331 cse_36) (cse_339 cse_157))) (Nat.add (cse_403 d.3.2) (cse_412 d.3.1))) (Nat.add (cse_135 cse_171) (cse_85 cse_160))) (Nat.add (cse_368 cse_49) (cse_362 cse_168))) (Nat.add (cse_290 d.3.2) (cse_261 d.3.1))) (Nat.add (Nat.mul (nat_lit 18) cse_45) (Nat.mul (nat_lit 0) cse_173));
let cse_453 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_260 cse_40) (cse_249 cse_170)) (Nat.add (cse_296 d.3.1) (cse_305 d.3.2))) (Nat.add (cse_301 cse_44) (cse_269 cse_164))) (Nat.add (cse_404 d.3.2) (cse_407 d.3.1))) (Nat.add (cse_342 cse_159) (cse_295 cse_163))) (Nat.add (cse_394 cse_49) (cse_382 cse_168))) (Nat.add (cse_370 d.3.1) (cse_364 d.3.2))) (Nat.add (Nat.mul (nat_lit 6613488) cse_176) (Nat.mul (nat_lit 0) cse_165))) (Nat.add (cse_274 cse_168) (cse_237 cse_49));
let cse_454 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_260 cse_170) (cse_249 cse_40)) (Nat.add (cse_296 d.3.2) (cse_305 d.3.1))) (Nat.add (cse_301 cse_164) (cse_269 cse_44))) (Nat.add (cse_404 d.3.1) (cse_407 d.3.2))) (Nat.add (cse_342 cse_163) (cse_295 cse_159))) (Nat.add (cse_394 cse_168) (cse_382 cse_49))) (Nat.add (cse_370 d.3.2) (cse_364 d.3.1))) (Nat.add (Nat.mul (nat_lit 6613488) cse_165) (Nat.mul (nat_lit 0) cse_176))) (Nat.add (cse_274 cse_49) (cse_237 cse_168));
@OAI.NumberTheory.Beal.Klein.Form.mk OAI.NumberTheory.Beal.Diff d.1 (OAI.NumberTheory.Beal.Diff.mk cse_34 cse_166) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul s.1 cse_374) (Nat.mul s.2 cse_373)) (Nat.add (Nat.mul s.1 cse_373) (Nat.mul s.2 cse_374))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (cse_1_1 d.3.1) (cse_2_1 d.3.2)) (Nat.add (cse_1_1 d.3.2) (cse_2_1 d.3.1))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.mul s.1 cse_417) (Nat.mul s.2 cse_419)) (Nat.add (Nat.mul s.1 cse_419) (Nat.mul s.2 cse_417))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_156 cse_352) (cse_35 cse_347)) (Nat.add (cse_191 d.4.1) (cse_192 d.4.2))) (Nat.add (cse_154 cse_424) (cse_37 cse_423))) (Nat.add (Nat.add (Nat.add (cse_156 cse_347) (cse_35 cse_352)) (Nat.add (cse_191 d.4.2) (cse_192 d.4.1))) (Nat.add (cse_154 cse_423) (cse_37 cse_424)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (Nat.add (cse_226 d.1.1) (cse_247 d.1.2)) (Nat.add (cse_225 cse_169) (cse_264 cse_41))) (Nat.add (cse_371 d.3.2) (cse_366 d.3.1))) (Nat.add (Nat.mul (nat_lit 3) cse_49) (Nat.mul (nat_lit 0) cse_168))) (Nat.add (Nat.add (Nat.add (Nat.add (cse_226 d.1.2) (cse_247 d.1.1)) (Nat.add (cse_225 cse_41) (cse_264 cse_169))) (Nat.add (cse_371 d.3.1) (cse_366 d.3.2))) (Nat.add (Nat.mul (nat_lit 3) cse_168) (Nat.mul (nat_lit 0) cse_49)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.mul r.1 cse_200) (Nat.mul r.2 cse_198)) (Nat.add (Nat.mul s.1 cse_433) (Nat.mul s.2 cse_434))) (Nat.add (Nat.add (Nat.mul r.1 cse_198) (Nat.mul r.2 cse_200)) (Nat.add (Nat.mul s.1 cse_434) (Nat.mul s.2 cse_433)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_156 cse_428) (cse_35 cse_427)) (Nat.add (cse_191 cse_353) (cse_192 cse_354))) (Nat.add (cse_154 cse_435) (cse_37 cse_436))) (Nat.add (Nat.add (Nat.add (cse_156 cse_427) (cse_35 cse_428)) (Nat.add (cse_191 cse_354) (cse_192 cse_353))) (Nat.add (cse_154 cse_436) (cse_37 cse_435)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (Nat.add (cse_149 cse_197) (cse_48 cse_199)) (Nat.add (cse_375 cse_432) (cse_377 cse_431))) (Nat.add (cse_348 cse_379) (cse_349 cse_380))) (Nat.add (cse_148 cse_439) (cse_39 cse_442))) (Nat.add (Nat.add (Nat.add (Nat.add (cse_149 cse_199) (cse_48 cse_197)) (Nat.add (cse_375 cse_431) (cse_377 cse_432))) (Nat.add (cse_348 cse_380) (cse_349 cse_379))) (Nat.add (cse_148 cse_442) (cse_39 cse_439)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_190 (Nat.mul (nat_lit 16) cse_47)) (Nat.add (cse_300 cse_175) (cse_309 cse_50))) (Nat.add (cse_383 d.3.2) (cse_391 d.3.1))) (Nat.add (cse_248 cse_157) (cse_232 cse_36))) (Nat.add (cse_355 d.3.2) (cse_363 d.3.1))) (Nat.add (cse_267 cse_168) (cse_292 cse_49))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_147 (Nat.mul (nat_lit 16) cse_162)) (Nat.add (cse_300 cse_50) (cse_309 cse_175))) (Nat.add (cse_383 d.3.1) (cse_391 d.3.2))) (Nat.add (cse_248 cse_36) (cse_232 cse_157))) (Nat.add (cse_355 d.3.1) (cse_363 d.3.2))) (Nat.add (cse_267 cse_49) (cse_292 cse_168)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.mul r.1 cse_415) (Nat.mul r.2 cse_416)) (Nat.add (Nat.mul s.1 cse_443) (Nat.mul s.2 cse_444))) (Nat.add (Nat.add (Nat.mul r.1 cse_416) (Nat.mul r.2 cse_415)) (Nat.add (Nat.mul s.1 cse_444) (Nat.mul s.2 cse_443)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_156 cse_441) (cse_35 cse_440)) (Nat.add (cse_191 cse_422) (cse_192 cse_421))) (Nat.add (cse_154 cse_449) (cse_37 cse_450))) (Nat.add (Nat.add (Nat.add (cse_156 cse_440) (cse_35 cse_441)) (Nat.add (cse_191 cse_421) (cse_192 cse_422))) (Nat.add (cse_154 cse_450) (cse_37 cse_449)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (Nat.add (cse_149 cse_420) (cse_48 cse_418)) (Nat.add (cse_375 cse_446) (cse_377 cse_445))) (Nat.add (cse_348 cse_425) (cse_349 cse_426))) (Nat.add (cse_148 cse_452) (cse_39 cse_451))) (Nat.add (Nat.add (Nat.add (Nat.add (cse_149 cse_418) (cse_48 cse_420)) (Nat.add (cse_375 cse_445) (cse_377 cse_446))) (Nat.add (cse_348 cse_426) (cse_349 cse_425))) (Nat.add (cse_148 cse_451) (cse_39 cse_452)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_155 cse_437) (cse_43 cse_438)) (Nat.add (cse_376 cse_414) (cse_378 cse_413))) (Nat.add (cse_395 cse_448) (cse_396 cse_447))) (Nat.add (cse_351 cse_429) (cse_350 cse_430))) (Nat.add (cse_151 cse_454) (cse_38 cse_453))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_155 cse_438) (cse_43 cse_437)) (Nat.add (cse_376 cse_413) (cse_378 cse_414))) (Nat.add (cse_395 cse_447) (cse_396 cse_448))) (Nat.add (cse_351 cse_430) (cse_350 cse_429))) (Nat.add (cse_151 cse_453) (cse_38 cse_454)))))

def nonzero (x : Diff) : Bool := !(x.equal 0)

noncomputable def select (a : InvData Diff) : Chart :=
  bif nonzero a.m then ⟨mainForm a 1 0, a.m⟩
  else bif nonzero a.j then ⟨mainForm a 0 1, a.j⟩
  else ⟨a.sideForm, a.n⟩

def divides (a b : Diff) : Bool := b.mag % a.mag == 0

/-- Test: on `z/r` in chart coordinates, are `K/s`, `h/s`, `T/s` all integral? -/
def testSpec (c : Chart) (z : Vec Diff) (r s : Diff) : Bool :=
  divides (r^4 * s) (-3 * c.A.q z) &&
  divides (c.d^2 * r^6 * s) (c.A.h z) &&
  divides (9 * c.d^6 * r^14 * s) (12 * c.A.t9 z)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
noncomputable def test : Chart → Vec Diff → Diff → Diff → Bool :=
  (let cse_0 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 14) (nat_lit 2)));
let cse_1 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 6) (nat_lit 2)));
let cse_2 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 2) (nat_lit 2)));
let cse_3 := Nat.mul (Nat.mul (nat_lit 2) (Nat.mod (nat_lit 4) (nat_lit 2)));
fun (c : OAI.NumberTheory.Beal.Klein.Elimination.Chart) (z : OAI.NumberTheory.Beal.Klein.Vec OAI.NumberTheory.Beal.Diff) (r s : OAI.NumberTheory.Beal.Diff) ↦
let cse_0_1 := Nat.mul z.1.2;
let cse_1_1 := Nat.mul z.1.1;
let cse_2_1 := Nat.mul z.3.1;
let cse_3_1 := Nat.mul z.2.2;
let cse_4 := Nat.mul z.3.2;
let cse_5 := Nat.mul z.2.1;
let cse_6 := Nat.mul c.1.6.2;
let cse_7 := Nat.mul c.1.2.1;
let cse_8 := Nat.mul c.1.10.2;
let cse_9 := Nat.mul c.1.3.1;
let cse_10 := Nat.mul c.1.3.2;
let cse_11 := Nat.mul c.1.2.2;
let cse_12 := Nat.mul c.1.1.2;
let cse_13 := Nat.mul c.1.1.1;
let cse_14 := Nat.mul c.1.6.1;
let cse_15 := Nat.mul c.1.15.2;
let cse_16 := Nat.mul c.1.11.1;
let cse_17 := Nat.mul c.1.10.1;
let cse_18 := Nat.mul c.1.4.1;
let cse_19 := Nat.mul c.1.11.2;
let cse_20 := Nat.mul c.1.4.2;
let cse_21 := Nat.mul c.1.7.1;
let cse_22 := Nat.mul c.1.15.1;
let cse_23 := Nat.mul c.1.7.2;
let cse_24 := Nat.sub r.2 r.1;
let cse_25 := Nat.sub c.2.2 c.2.1;
let cse_26 := Nat.pow cse_24;
let cse_27 := Nat.pow cse_25;
let cse_28 := cse_1 (cse_26 (nat_lit 6));
let cse_29 := cse_0 (cse_26 (nat_lit 14));
let cse_30 := Nat.mul (cse_3 (cse_26 (nat_lit 4)));
let cse_31 := cse_1 (cse_27 (nat_lit 6));
let cse_32 := Nat.mul (cse_2 (cse_27 (nat_lit 2)));
let cse_33 := Nat.pow (Nat.add (Nat.sub r.1 r.2) cse_24);
let cse_34 := Nat.add (Nat.mul (nat_lit 2) c.1.15.1) (Nat.mul (nat_lit 0) c.1.15.2);
let cse_35 := Nat.add (Nat.mul (nat_lit 2) c.1.1.2) (Nat.mul (nat_lit 0) c.1.1.1);
let cse_36 := Nat.add (Nat.mul (nat_lit 2) c.1.11.2) (Nat.mul (nat_lit 0) c.1.11.1);
let cse_37 := Nat.add (Nat.mul (nat_lit 2) c.1.11.1) (Nat.mul (nat_lit 0) c.1.11.2);
let cse_38 := Nat.add (Nat.mul (nat_lit 2) c.1.15.2) (Nat.mul (nat_lit 0) c.1.15.1);
let cse_39 := Nat.add (Nat.mul (nat_lit 2) c.1.1.1) (Nat.mul (nat_lit 0) c.1.1.2);
let cse_40 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) c.1.14.2) (Nat.mul (nat_lit 0) c.1.14.1));
let cse_41 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) c.1.12.2) (Nat.mul (nat_lit 0) c.1.12.1));
let cse_42 := cse_33 (nat_lit 14);
let cse_43 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) c.1.14.1) (Nat.mul (nat_lit 0) c.1.14.2));
let cse_44 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) c.1.12.1) (Nat.mul (nat_lit 0) c.1.12.2));
let cse_45 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) c.1.9.1) (Nat.mul (nat_lit 0) c.1.9.2));
let cse_46 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) c.1.8.2) (Nat.mul (nat_lit 0) c.1.8.1));
let cse_47 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) c.1.5.1) (Nat.mul (nat_lit 0) c.1.5.2));
let cse_48 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) c.1.13.2) (Nat.mul (nat_lit 0) c.1.13.1));
let cse_49 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) c.1.13.1) (Nat.mul (nat_lit 0) c.1.13.2));
let cse_50 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) c.1.8.1) (Nat.mul (nat_lit 0) c.1.8.2));
let cse_51 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) c.1.5.2) (Nat.mul (nat_lit 0) c.1.5.1));
let cse_52 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) c.1.9.2) (Nat.mul (nat_lit 0) c.1.9.1));
let cse_53 := cse_33 (nat_lit 6);
let cse_54 := Nat.mul (cse_33 (nat_lit 4));
let cse_55 := Nat.pow (Nat.add (Nat.sub c.2.1 c.2.2) cse_25);
let cse_56 := Nat.mul (Nat.add (cse_22 z.3.1) (cse_15 z.3.2));
let cse_57 := Nat.mul (Nat.add (cse_17 z.3.2) (cse_8 z.3.1));
let cse_58 := Nat.mul (Nat.add (cse_14 z.3.1) (cse_6 z.3.2));
let cse_59 := Nat.mul (Nat.add (cse_22 z.3.2) (cse_15 z.3.1));
let cse_60 := cse_55 (nat_lit 6);
let cse_61 := Nat.mul (Nat.add (cse_17 z.3.1) (cse_8 z.3.2));
let cse_62 := Nat.mul (Nat.add (cse_14 z.3.2) (cse_6 z.3.1));
let cse_63 := Nat.mul (cse_55 (nat_lit 2));
let cse_64 := Nat.add (cse_54 s.2) (cse_30 s.1);
let cse_65 := Nat.add (cse_54 s.1) (cse_30 s.2);
let cse_66 := Nat.add (Nat.add (cse_7 z.2.2) (cse_11 z.2.1)) (Nat.add (cse_9 z.3.2) (cse_10 z.3.1));
let cse_67 := Nat.add (Nat.add (cse_7 z.2.1) (cse_11 z.2.2)) (Nat.add (cse_9 z.3.1) (cse_10 z.3.2));
let cse_68 := Nat.mul (Nat.add (Nat.mul (nat_lit 9) cse_31) (Nat.mul (nat_lit 0) cse_60));
let cse_69 := Nat.mul (Nat.add (Nat.mul (nat_lit 9) cse_60) (Nat.mul (nat_lit 0) cse_31));
let cse_70 := Nat.mul (Nat.add (cse_45 z.3.2) (cse_52 z.3.1));
let cse_71 := Nat.mul (Nat.add (cse_49 z.3.2) (cse_48 z.3.1));
let cse_72 := Nat.mul (Nat.add (cse_45 z.3.1) (cse_52 z.3.2));
let cse_73 := Nat.mul (Nat.add (cse_49 z.3.1) (cse_48 z.3.2));
let cse_74 := Nat.mul (Nat.add (cse_43 z.3.2) (cse_40 z.3.1));
let cse_75 := Nat.mul (Nat.add (cse_43 z.3.1) (cse_40 z.3.2));
let cse_76 := Nat.mul (Nat.add (cse_56 z.3.1) (cse_59 z.3.2));
let cse_77 := Nat.mul (Nat.add (cse_56 z.3.2) (cse_59 z.3.1));
let cse_78 := Nat.mul (Nat.add (cse_61 z.3.2) (cse_57 z.3.1));
let cse_79 := Nat.mul (Nat.add (cse_61 z.3.1) (cse_57 z.3.2));
let cse_80 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.4.2) (cse_0_1 c.1.4.1)) (Nat.add (cse_5 c.1.7.2) (cse_3_1 c.1.7.1))) (Nat.add (cse_2_1 c.1.8.2) (cse_4 c.1.8.1));
let cse_81 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.2.1) (cse_0_1 c.1.2.2)) (Nat.add (cse_5 c.1.4.1) (cse_3_1 c.1.4.2))) (Nat.add (cse_2_1 c.1.5.1) (cse_4 c.1.5.2));
let cse_82 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.8.1) (cse_0_1 c.1.8.2)) (Nat.add (cse_5 c.1.12.1) (cse_3_1 c.1.12.2))) (Nat.add (cse_2_1 c.1.13.1) (cse_4 c.1.13.2));
let cse_83 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.3.1) (cse_0_1 c.1.3.2)) (Nat.add (cse_5 c.1.5.1) (cse_3_1 c.1.5.2))) (Nat.add (cse_2_1 c.1.6.1) (cse_4 c.1.6.2));
let cse_84 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.9.2) (cse_0_1 c.1.9.1)) (Nat.add (cse_5 c.1.13.2) (cse_3_1 c.1.13.1))) (Nat.add (cse_2_1 c.1.14.2) (cse_4 c.1.14.1));
let cse_85 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.5.1) (cse_0_1 c.1.5.2)) (Nat.add (cse_5 c.1.8.1) (cse_3_1 c.1.8.2))) (Nat.add (cse_2_1 c.1.9.1) (cse_4 c.1.9.2));
let cse_86 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.9.1) (cse_0_1 c.1.9.2)) (Nat.add (cse_5 c.1.13.1) (cse_3_1 c.1.13.2))) (Nat.add (cse_2_1 c.1.14.1) (cse_4 c.1.14.2));
let cse_87 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.8.2) (cse_0_1 c.1.8.1)) (Nat.add (cse_5 c.1.12.2) (cse_3_1 c.1.12.1))) (Nat.add (cse_2_1 c.1.13.2) (cse_4 c.1.13.1));
let cse_88 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.5.2) (cse_0_1 c.1.5.1)) (Nat.add (cse_5 c.1.8.2) (cse_3_1 c.1.8.1))) (Nat.add (cse_2_1 c.1.9.2) (cse_4 c.1.9.1));
let cse_89 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.3.2) (cse_0_1 c.1.3.1)) (Nat.add (cse_5 c.1.5.2) (cse_3_1 c.1.5.1))) (Nat.add (cse_2_1 c.1.6.2) (cse_4 c.1.6.1));
let cse_90 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.6.1) (cse_0_1 c.1.6.2)) (Nat.add (cse_5 c.1.9.1) (cse_3_1 c.1.9.2))) (Nat.add (cse_2_1 c.1.10.1) (cse_4 c.1.10.2));
let cse_91 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.6.2) (cse_0_1 c.1.6.1)) (Nat.add (cse_5 c.1.9.2) (cse_3_1 c.1.9.1))) (Nat.add (cse_2_1 c.1.10.2) (cse_4 c.1.10.1));
let cse_92 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.4.1) (cse_0_1 c.1.4.2)) (Nat.add (cse_5 c.1.7.1) (cse_3_1 c.1.7.2))) (Nat.add (cse_2_1 c.1.8.1) (cse_4 c.1.8.2));
let cse_93 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.2.2) (cse_0_1 c.1.2.1)) (Nat.add (cse_5 c.1.4.2) (cse_3_1 c.1.4.1))) (Nat.add (cse_2_1 c.1.5.2) (cse_4 c.1.5.1));
let cse_94 := Nat.mul (Nat.add (Nat.add (cse_16 z.2.2) (cse_19 z.2.1)) (Nat.add (cse_44 z.3.2) (cse_41 z.3.1)));
let cse_95 := Nat.mul (Nat.add (Nat.add (cse_18 z.2.2) (cse_20 z.2.1)) (Nat.add (cse_47 z.3.2) (cse_51 z.3.1)));
let cse_96 := Nat.mul (Nat.add (Nat.add (cse_18 z.2.1) (cse_20 z.2.2)) (Nat.add (cse_47 z.3.1) (cse_51 z.3.2)));
let cse_97 := Nat.mul (Nat.add (Nat.add (cse_21 z.2.1) (cse_23 z.2.2)) (Nat.add (cse_50 z.3.1) (cse_46 z.3.2)));
let cse_98 := Nat.mul (Nat.add (Nat.add (cse_16 z.2.1) (cse_19 z.2.2)) (Nat.add (cse_44 z.3.1) (cse_41 z.3.2)));
let cse_99 := Nat.mul (Nat.add (Nat.add (cse_21 z.2.2) (cse_23 z.2.1)) (Nat.add (cse_50 z.3.2) (cse_46 z.3.1)));
let cse_100 := Nat.mul (Nat.add (cse_63 cse_28) (cse_32 cse_53));
let cse_101 := Nat.mul (Nat.add (cse_63 cse_53) (cse_32 cse_28));
let cse_102 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.7.2) (cse_0_1 c.1.7.1)) (Nat.add (cse_5 cse_36) (cse_3_1 cse_37))) (Nat.add (cse_2_1 c.1.12.2) (cse_4 c.1.12.1));
let cse_103 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.10.2) (cse_0_1 c.1.10.1)) (Nat.add (cse_5 c.1.14.2) (cse_3_1 c.1.14.1))) (Nat.add (cse_2_1 cse_38) (cse_4 cse_34));
let cse_104 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_39) (cse_0_1 cse_35)) (Nat.add (cse_5 c.1.2.1) (cse_3_1 c.1.2.2))) (Nat.add (cse_2_1 c.1.3.1) (cse_4 c.1.3.2));
let cse_105 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.10.1) (cse_0_1 c.1.10.2)) (Nat.add (cse_5 c.1.14.1) (cse_3_1 c.1.14.2))) (Nat.add (cse_2_1 cse_34) (cse_4 cse_38));
let cse_106 := Nat.add (Nat.add (Nat.add (cse_1_1 c.1.7.1) (cse_0_1 c.1.7.2)) (Nat.add (cse_5 cse_37) (cse_3_1 cse_36))) (Nat.add (cse_2_1 c.1.12.1) (cse_4 c.1.12.2));
let cse_107 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_35) (cse_0_1 cse_39)) (Nat.add (cse_5 c.1.2.2) (cse_3_1 c.1.2.1))) (Nat.add (cse_2_1 c.1.3.2) (cse_4 c.1.3.1));
let cse_108 := Nat.mul (Nat.add (cse_75 z.3.2) (cse_74 z.3.1));
let cse_109 := Nat.mul (Nat.add (cse_75 z.3.1) (cse_74 z.3.2));
let cse_110 := Nat.mul (Nat.add (Nat.add (cse_13 z.1.1) (cse_12 z.1.2)) (Nat.add (Nat.mul (nat_lit 2) cse_67) (Nat.mul (nat_lit 0) cse_66)));
let cse_111 := Nat.mul (Nat.add (Nat.add (cse_13 z.1.2) (cse_12 z.1.1)) (Nat.add (Nat.mul (nat_lit 2) cse_66) (Nat.mul (nat_lit 0) cse_67)));
let cse_112 := Nat.mul (Nat.add (cse_76 z.3.1) (cse_77 z.3.2));
let cse_113 := Nat.mul (Nat.add (cse_76 z.3.2) (cse_77 z.3.1));
let cse_114 := Nat.mul (Nat.add (cse_69 cse_42) (cse_68 cse_29));
let cse_115 := Nat.mul (Nat.add (cse_69 cse_29) (cse_68 cse_42));
let cse_116 := Nat.add (cse_101 s.1) (cse_100 s.2);
let cse_117 := Nat.add (cse_101 s.2) (cse_100 s.1);
let cse_118 := Nat.add (Nat.add (cse_96 z.2.2) (cse_95 z.2.1)) (Nat.add (cse_58 z.3.2) (cse_62 z.3.1));
let cse_119 := Nat.add (Nat.add (cse_96 z.2.1) (cse_95 z.2.2)) (Nat.add (cse_58 z.3.1) (cse_62 z.3.2));
let cse_120 := Nat.mul (Nat.add (Nat.add (cse_98 z.2.1) (cse_94 z.2.2)) (Nat.add (cse_73 z.3.1) (cse_71 z.3.2)));
let cse_121 := Nat.mul (Nat.add (Nat.add (cse_98 z.2.2) (cse_94 z.2.1)) (Nat.add (cse_73 z.3.2) (cse_71 z.3.1)));
let cse_122 := Nat.mul (Nat.add (Nat.add (cse_97 z.2.1) (cse_99 z.2.2)) (Nat.add (cse_72 z.3.1) (cse_70 z.3.2)));
let cse_123 := Nat.mul (Nat.add (Nat.add (cse_97 z.2.2) (cse_99 z.2.1)) (Nat.add (cse_72 z.3.2) (cse_70 z.3.1)));
let cse_124 := Nat.add (cse_114 s.2) (cse_115 s.1);
let cse_125 := Nat.add (cse_114 s.1) (cse_115 s.2);
let cse_126 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_81) (cse_0_1 cse_93)) (Nat.add (cse_5 cse_92) (cse_3_1 cse_80))) (Nat.add (cse_2_1 cse_85) (cse_4 cse_88));
let cse_127 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_93) (cse_0_1 cse_81)) (Nat.add (cse_5 cse_80) (cse_3_1 cse_92))) (Nat.add (cse_2_1 cse_88) (cse_4 cse_85));
let cse_128 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_88) (cse_0_1 cse_85)) (Nat.add (cse_5 cse_87) (cse_3_1 cse_82))) (Nat.add (cse_2_1 cse_84) (cse_4 cse_86));
let cse_129 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_85) (cse_0_1 cse_88)) (Nat.add (cse_5 cse_82) (cse_3_1 cse_87))) (Nat.add (cse_2_1 cse_86) (cse_4 cse_84));
let cse_130 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_83) (cse_0_1 cse_89)) (Nat.add (cse_5 cse_85) (cse_3_1 cse_88))) (Nat.add (cse_2_1 cse_90) (cse_4 cse_91));
let cse_131 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_89) (cse_0_1 cse_83)) (Nat.add (cse_5 cse_88) (cse_3_1 cse_85))) (Nat.add (cse_2_1 cse_91) (cse_4 cse_90));
let cse_132 := Nat.mul cse_126;
let cse_133 := Nat.mul cse_131;
let cse_134 := Nat.mul cse_129;
let cse_135 := Nat.mul cse_128;
let cse_136 := Nat.mul cse_127;
let cse_137 := Nat.mul cse_130;
let cse_138 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_90) (cse_0_1 cse_91)) (Nat.add (cse_5 cse_86) (cse_3_1 cse_84))) (Nat.add (cse_2_1 cse_105) (cse_4 cse_103));
let cse_139 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_91) (cse_0_1 cse_90)) (Nat.add (cse_5 cse_84) (cse_3_1 cse_86))) (Nat.add (cse_2_1 cse_103) (cse_4 cse_105));
let cse_140 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_80) (cse_0_1 cse_92)) (Nat.add (cse_5 cse_102) (cse_3_1 cse_106))) (Nat.add (cse_2_1 cse_87) (cse_4 cse_82));
let cse_141 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_107) (cse_0_1 cse_104)) (Nat.add (cse_5 cse_93) (cse_3_1 cse_81))) (Nat.add (cse_2_1 cse_89) (cse_4 cse_83));
let cse_142 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_104) (cse_0_1 cse_107)) (Nat.add (cse_5 cse_81) (cse_3_1 cse_93))) (Nat.add (cse_2_1 cse_83) (cse_4 cse_89));
let cse_143 := Nat.add (Nat.add (Nat.add (cse_1_1 cse_92) (cse_0_1 cse_80)) (Nat.add (cse_5 cse_106) (cse_3_1 cse_102))) (Nat.add (cse_2_1 cse_82) (cse_4 cse_87));
let cse_144 := Nat.mul cse_140;
let cse_145 := Nat.mul cse_138;
let cse_146 := Nat.mul cse_139;
let cse_147 := Nat.mul cse_142;
let cse_148 := Nat.mul cse_143;
let cse_149 := Nat.mul cse_141;
let cse_150 := Nat.add (Nat.add (cse_122 z.2.1) (cse_123 z.2.2)) (Nat.add (cse_79 z.3.1) (cse_78 z.3.2));
let cse_151 := Nat.add (Nat.add (cse_122 z.2.2) (cse_123 z.2.1)) (Nat.add (cse_79 z.3.2) (cse_78 z.3.1));
let cse_152 := Nat.mul (Nat.add (Nat.add (cse_110 z.1.2) (cse_111 z.1.1)) (Nat.add (Nat.mul (nat_lit 3) cse_118) (Nat.mul (nat_lit 0) cse_119)));
let cse_153 := Nat.mul (Nat.add (Nat.add (cse_110 z.1.1) (cse_111 z.1.2)) (Nat.add (Nat.mul (nat_lit 3) cse_119) (Nat.mul (nat_lit 0) cse_118)));
let cse_154 := Nat.mul (Nat.add (Nat.add (cse_120 z.2.2) (cse_121 z.2.1)) (Nat.add (cse_109 z.3.2) (cse_108 z.3.1)));
let cse_155 := Nat.mul (Nat.add (Nat.add (cse_120 z.2.1) (cse_121 z.2.2)) (Nat.add (cse_109 z.3.1) (cse_108 z.3.2)));
let cse_156 := Nat.add (Nat.add (cse_137 cse_127) (cse_133 cse_126));
let cse_157 := Nat.add (Nat.add (cse_134 cse_131) (cse_135 cse_130));
let cse_158 := Nat.add (Nat.add (cse_137 cse_126) (cse_133 cse_127));
let cse_159 := Nat.add (Nat.add (cse_132 cse_129) (cse_136 cse_128));
let cse_160 := Nat.add (Nat.add (cse_134 cse_130) (cse_135 cse_131));
let cse_161 := Nat.add (Nat.add (cse_132 cse_128) (cse_136 cse_129));
let cse_162 := Nat.mul (Nat.add (Nat.add (cse_153 z.1.1) (cse_152 z.1.2)) (Nat.add (Nat.mul (nat_lit 2) cse_150) (Nat.mul (nat_lit 0) cse_151)));
let cse_163 := Nat.mul (Nat.add (Nat.add (cse_153 z.1.2) (cse_152 z.1.1)) (Nat.add (Nat.mul (nat_lit 2) cse_151) (Nat.mul (nat_lit 0) cse_150)));
let cse_164 := cse_157 (Nat.add (cse_145 cse_126) (cse_146 cse_127));
let cse_165 := cse_160 (Nat.add (cse_145 cse_127) (cse_146 cse_126));
let cse_166 := cse_161 (Nat.add (cse_148 cse_130) (cse_144 cse_131));
let cse_167 := cse_159 (Nat.add (cse_137 cse_140) (cse_133 cse_143));
let cse_168 := cse_156 (Nat.add (cse_147 cse_129) (cse_149 cse_128));
let cse_169 := cse_156 (Nat.add (cse_134 cse_142) (cse_135 cse_141));
let cse_170 := cse_159 (Nat.add (cse_148 cse_131) (cse_144 cse_130));
let cse_171 := cse_158 (Nat.add (cse_147 cse_128) (cse_149 cse_129));
let cse_172 := cse_157 (Nat.add (cse_132 cse_138) (cse_136 cse_139));
let cse_173 := cse_161 (Nat.add (cse_137 cse_143) (cse_133 cse_140));
let cse_174 := cse_158 (Nat.add (cse_134 cse_141) (cse_135 cse_142));
let cse_175 := cse_160 (Nat.add (cse_132 cse_139) (cse_136 cse_138));
let cse_176 := Nat.mul cse_168;
let cse_177 := Nat.mul cse_175;
let cse_178 := Nat.mul cse_170;
let cse_179 := Nat.mul cse_169;
let cse_180 := Nat.mul cse_167;
let cse_181 := Nat.mul cse_173;
let cse_182 := Nat.mul cse_165;
let cse_183 := Nat.mul cse_164;
let cse_184 := Nat.mul cse_172;
let cse_185 := Nat.mul cse_171;
let cse_186 := Nat.mul cse_174;
let cse_187 := Nat.mul cse_166;
let cse_188 := Nat.add (Nat.add (cse_145 cse_141) (cse_146 cse_142)) (Nat.add (cse_137 cse_130) (cse_133 cse_131));
let cse_189 := Nat.add (Nat.add (cse_147 cse_143) (cse_149 cse_140)) (Nat.add (cse_132 cse_127) (cse_136 cse_126));
let cse_190 := Nat.add (Nat.add (cse_147 cse_140) (cse_149 cse_143)) (Nat.add (cse_132 cse_126) (cse_136 cse_127));
let cse_191 := Nat.add (Nat.add (cse_145 cse_142) (cse_146 cse_141)) (Nat.add (cse_137 cse_131) (cse_133 cse_130));
let cse_192 := Nat.add (Nat.add (cse_148 cse_138) (cse_144 cse_139)) (Nat.add (cse_134 cse_128) (cse_135 cse_129));
let cse_193 := Nat.add (Nat.add (cse_148 cse_139) (cse_144 cse_138)) (Nat.add (cse_134 cse_129) (cse_135 cse_128));
let cse_194 := Nat.mul cse_190;
let cse_195 := Nat.mul cse_192;
let cse_196 := Nat.mul cse_188;
let cse_197 := Nat.mul cse_193;
let cse_198 := Nat.mul cse_191;
let cse_199 := Nat.mul cse_189;
let cse_200 := Nat.add (Nat.add (cse_162 z.1.2) (cse_163 z.1.1)) (Nat.add (Nat.add (cse_155 z.2.2) (cse_154 z.2.1)) (Nat.add (cse_112 z.3.2) (cse_113 z.3.1)));
let cse_201 := Nat.add (Nat.add (cse_162 z.1.1) (cse_163 z.1.2)) (Nat.add (Nat.add (cse_155 z.2.1) (cse_154 z.2.2)) (Nat.add (cse_112 z.3.1) (cse_113 z.3.2)));
let cse_202 := Nat.add (Nat.mul (nat_lit 0) cse_200) (Nat.mul (nat_lit 3) cse_201);
let cse_203 := Nat.add (Nat.mul (nat_lit 0) cse_201) (Nat.mul (nat_lit 3) cse_200);
let cse_204 := Nat.add (Nat.add (Nat.add (cse_147 cse_193) (cse_149 cse_192)) (Nat.add (cse_132 cse_172) (cse_136 cse_175))) (Nat.add (cse_137 cse_166) (cse_133 cse_170));
let cse_205 := Nat.add (Nat.add (Nat.add (cse_147 cse_192) (cse_149 cse_193)) (Nat.add (cse_132 cse_175) (cse_136 cse_172))) (Nat.add (cse_137 cse_170) (cse_133 cse_166));
let cse_206 := Nat.mod (Nat.add (Nat.sub cse_203 cse_202) (Nat.sub cse_202 cse_203)) (Nat.add (Nat.sub cse_65 cse_64) (Nat.sub cse_64 cse_65));
let cse_207 := Nat.beq cse_206 (nat_lit 0);
let cse_208 := @Eq Bool cse_207;
let cse_209 := Nat.mul (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_195 cse_81) (cse_197 cse_93)) (Nat.add (cse_177 cse_92) (cse_184 cse_80))) (Nat.add (cse_178 cse_85) (cse_187 cse_88))) (Nat.add (Nat.add (Nat.add (cse_182 cse_92) (cse_183 cse_80)) (Nat.add (cse_198 cse_106) (cse_196 cse_102))) (Nat.add (cse_186 cse_82) (cse_179 cse_87)))) (Nat.add (Nat.add (Nat.add (cse_180 cse_85) (cse_181 cse_88)) (Nat.add (cse_185 cse_82) (cse_176 cse_87))) (Nat.add (cse_199 cse_86) (cse_194 cse_84))));
let cse_210 := Nat.mul (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_195 cse_93) (cse_197 cse_81)) (Nat.add (cse_177 cse_80) (cse_184 cse_92))) (Nat.add (cse_178 cse_88) (cse_187 cse_85))) (Nat.add (Nat.add (Nat.add (cse_182 cse_80) (cse_183 cse_92)) (Nat.add (cse_198 cse_102) (cse_196 cse_106))) (Nat.add (cse_186 cse_87) (cse_179 cse_82)))) (Nat.add (Nat.add (Nat.add (cse_180 cse_88) (cse_181 cse_85)) (Nat.add (cse_185 cse_87) (cse_176 cse_82))) (Nat.add (cse_199 cse_84) (cse_194 cse_86))));
let cse_211 := Nat.mul (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_195 cse_104) (cse_197 cse_107)) (Nat.add (cse_177 cse_81) (cse_184 cse_93))) (Nat.add (cse_178 cse_83) (cse_187 cse_89))) (Nat.add (Nat.add (Nat.add (cse_182 cse_81) (cse_183 cse_93)) (Nat.add (cse_198 cse_92) (cse_196 cse_80))) (Nat.add (cse_186 cse_85) (cse_179 cse_88)))) (Nat.add (Nat.add (Nat.add (cse_180 cse_83) (cse_181 cse_89)) (Nat.add (cse_185 cse_85) (cse_176 cse_88))) (Nat.add (cse_199 cse_90) (cse_194 cse_91))));
let cse_212 := Nat.mul (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_195 cse_89) (cse_197 cse_83)) (Nat.add (cse_177 cse_88) (cse_184 cse_85))) (Nat.add (cse_178 cse_91) (cse_187 cse_90))) (Nat.add (Nat.add (Nat.add (cse_182 cse_88) (cse_183 cse_85)) (Nat.add (cse_198 cse_87) (cse_196 cse_82))) (Nat.add (cse_186 cse_84) (cse_179 cse_86)))) (Nat.add (Nat.add (Nat.add (cse_180 cse_91) (cse_181 cse_90)) (Nat.add (cse_185 cse_84) (cse_176 cse_86))) (Nat.add (cse_199 cse_103) (cse_194 cse_105))));
let cse_213 := Nat.mul (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_195 cse_107) (cse_197 cse_104)) (Nat.add (cse_177 cse_93) (cse_184 cse_81))) (Nat.add (cse_178 cse_89) (cse_187 cse_83))) (Nat.add (Nat.add (Nat.add (cse_182 cse_93) (cse_183 cse_81)) (Nat.add (cse_198 cse_80) (cse_196 cse_92))) (Nat.add (cse_186 cse_88) (cse_179 cse_85)))) (Nat.add (Nat.add (Nat.add (cse_180 cse_89) (cse_181 cse_83)) (Nat.add (cse_185 cse_88) (cse_176 cse_85))) (Nat.add (cse_199 cse_91) (cse_194 cse_90))));
let cse_214 := Nat.mul (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (cse_195 cse_83) (cse_197 cse_89)) (Nat.add (cse_177 cse_85) (cse_184 cse_88))) (Nat.add (cse_178 cse_90) (cse_187 cse_91))) (Nat.add (Nat.add (Nat.add (cse_182 cse_85) (cse_183 cse_88)) (Nat.add (cse_198 cse_82) (cse_196 cse_87))) (Nat.add (cse_186 cse_86) (cse_179 cse_84)))) (Nat.add (Nat.add (Nat.add (cse_180 cse_90) (cse_181 cse_91)) (Nat.add (cse_185 cse_86) (cse_176 cse_84))) (Nat.add (cse_199 cse_105) (cse_194 cse_103))));
let cse_215 := Nat.mod (Nat.add (Nat.sub cse_204 cse_205) (Nat.sub cse_205 cse_204)) (Nat.add (Nat.sub cse_116 cse_117) (Nat.sub cse_117 cse_116));
let cse_216 := Nat.beq cse_215 (nat_lit 0);
let cse_217 := @Eq Bool cse_216;
let cse_218 := Nat.add (Nat.add (Nat.add (cse_213 cse_193) (cse_211 cse_192)) (Nat.add (cse_210 cse_172) (cse_209 cse_175))) (Nat.add (cse_212 cse_166) (cse_214 cse_170));
let cse_219 := Nat.add (Nat.add (Nat.add (cse_213 cse_165) (cse_211 cse_164)) (Nat.add (cse_210 cse_191) (cse_209 cse_188))) (Nat.add (cse_212 cse_174) (cse_214 cse_169));
let cse_220 := Nat.add (Nat.add (Nat.add (cse_213 cse_167) (cse_211 cse_173)) (Nat.add (cse_210 cse_171) (cse_209 cse_168))) (Nat.add (cse_212 cse_189) (cse_214 cse_190));
let cse_221 := Nat.add (Nat.add (Nat.add (cse_213 cse_173) (cse_211 cse_167)) (Nat.add (cse_210 cse_168) (cse_209 cse_171))) (Nat.add (cse_212 cse_190) (cse_214 cse_189));
let cse_222 := Nat.add (Nat.add (Nat.add (cse_213 cse_164) (cse_211 cse_165)) (Nat.add (cse_210 cse_188) (cse_209 cse_191))) (Nat.add (cse_212 cse_169) (cse_214 cse_174));
let cse_223 := Nat.add (Nat.add (Nat.add (cse_213 cse_192) (cse_211 cse_193)) (Nat.add (cse_210 cse_175) (cse_209 cse_172))) (Nat.add (cse_212 cse_170) (cse_214 cse_166));
let cse_224 := Nat.add (Nat.add (Nat.add (cse_213 cse_218) (cse_211 cse_223)) (Nat.add (cse_210 cse_222) (cse_209 cse_219))) (Nat.add (cse_212 cse_221) (cse_214 cse_220));
let cse_225 := Nat.add (Nat.add (Nat.add (cse_213 cse_223) (cse_211 cse_218)) (Nat.add (cse_210 cse_219) (cse_209 cse_222))) (Nat.add (cse_212 cse_220) (cse_214 cse_221));
let cse_226 := Nat.add (Nat.mul (nat_lit 12) cse_225) (Nat.mul (nat_lit 0) cse_224);
let cse_227 := Nat.add (Nat.mul (nat_lit 12) cse_224) (Nat.mul (nat_lit 0) cse_225);
let cse_228 := Nat.mod (Nat.add (Nat.sub cse_226 cse_227) (Nat.sub cse_227 cse_226)) (Nat.add (Nat.sub cse_125 cse_124) (Nat.sub cse_124 cse_125));
let cse_229 := Nat.beq cse_228 (nat_lit 0);
let cse_230 := @Eq Bool cse_229;
Bool.and (Bool.and (@Decidable.rec (@Eq Nat cse_206 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_206 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_206 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_206 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_208 x → Decidable (@Eq Nat cse_206 (nat_lit 0))) (fun (h : cse_208 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_206 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_206 (nat_lit 0) h)) (fun (h : cse_208 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_206 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_206 (nat_lit 0) h)) cse_207 (@Eq.refl Bool cse_207))) (@Decidable.rec (@Eq Nat cse_215 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_215 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_215 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_215 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_217 x → Decidable (@Eq Nat cse_215 (nat_lit 0))) (fun (h : cse_217 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_215 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_215 (nat_lit 0) h)) (fun (h : cse_217 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_215 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_215 (nat_lit 0) h)) cse_216 (@Eq.refl Bool cse_216)))) (@Decidable.rec (@Eq Nat cse_228 (nat_lit 0)) (fun (x : Decidable (@Eq Nat cse_228 (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat cse_228 (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat cse_228 (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ cse_230 x → Decidable (@Eq Nat cse_228 (nat_lit 0))) (fun (h : cse_230 Bool.false) ↦ @Decidable.isFalse (@Eq Nat cse_228 (nat_lit 0)) (@Nat.ne_of_beq_eq_false cse_228 (nat_lit 0) h)) (fun (h : cse_230 Bool.true) ↦ @Decidable.isTrue (@Eq Nat cse_228 (nat_lit 0)) (@Nat.eq_of_beq_eq_true cse_228 (nat_lit 0) h)) cse_229 (@Eq.refl Bool cse_229))))

/-- Obstruction using a good prime, away from 2, 3 and 7. -/
noncomputable def good (c : Chart) (p : ℕ) (z : Vec Diff) : Bool :=
  prime p && decide (5 ≤ p ∧ p ≠ 7) &&
  test c z 1 p && !(test c z p 1)

/-- A triple of vectors, given by columns of `P/r` in chart coordinates. -/
structure Triple where
  P : Mat Diff
  r : Diff

/-- Test that the columns would belong to Gamma and have a given volume n/d. -/
noncomputable def basis (c : Chart) (T : Triple) (n d : Diff) : Bool :=
  nonzero T.r &&
  (c.d * T.P.det * d).equal (T.r^3 * n) &&
  test c T.P.a T.r 1 &&
  test c T.P.b T.r 1 &&
  test c T.P.c T.r 1

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
noncomputable def mulVec : Mat Diff → Vec Diff → Vec Diff :=
  (fun (m : OAI.NumberTheory.Beal.Klein.Mat OAI.NumberTheory.Beal.Diff) (x : OAI.NumberTheory.Beal.Klein.Vec OAI.NumberTheory.Beal.Diff) ↦ @OAI.NumberTheory.Beal.Klein.Vec.mk OAI.NumberTheory.Beal.Diff (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (Nat.mul x.1.1 m.1.1.1) (Nat.mul x.1.2 m.1.1.2)) (Nat.add (Nat.mul x.2.1 m.2.1.1) (Nat.mul x.2.2 m.2.1.2))) (Nat.add (Nat.mul x.3.1 m.3.1.1) (Nat.mul x.3.2 m.3.1.2))) (Nat.add (Nat.add (Nat.add (Nat.mul x.1.1 m.1.1.2) (Nat.mul x.1.2 m.1.1.1)) (Nat.add (Nat.mul x.2.1 m.2.1.2) (Nat.mul x.2.2 m.2.1.1))) (Nat.add (Nat.mul x.3.1 m.3.1.2) (Nat.mul x.3.2 m.3.1.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (Nat.mul x.1.1 m.1.2.1) (Nat.mul x.1.2 m.1.2.2)) (Nat.add (Nat.mul x.2.1 m.2.2.1) (Nat.mul x.2.2 m.2.2.2))) (Nat.add (Nat.mul x.3.1 m.3.2.1) (Nat.mul x.3.2 m.3.2.2))) (Nat.add (Nat.add (Nat.add (Nat.mul x.1.1 m.1.2.2) (Nat.mul x.1.2 m.1.2.1)) (Nat.add (Nat.mul x.2.1 m.2.2.2) (Nat.mul x.2.2 m.2.2.1))) (Nat.add (Nat.mul x.3.1 m.3.2.2) (Nat.mul x.3.2 m.3.2.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (Nat.mul x.1.1 m.1.3.1) (Nat.mul x.1.2 m.1.3.2)) (Nat.add (Nat.mul x.2.1 m.2.3.1) (Nat.mul x.2.2 m.2.3.2))) (Nat.add (Nat.mul x.3.1 m.3.3.1) (Nat.mul x.3.2 m.3.3.2))) (Nat.add (Nat.add (Nat.add (Nat.mul x.1.1 m.1.3.2) (Nat.mul x.1.2 m.1.3.1)) (Nat.add (Nat.mul x.2.1 m.2.3.2) (Nat.mul x.2.2 m.2.3.1))) (Nat.add (Nat.mul x.3.1 m.3.3.2) (Nat.mul x.3.2 m.3.3.1)))))

/-- For a prime p, try all nonzero column combinations mod p. -/
noncomputable def blocked (c : Chart) (T : Triple) (p : ℕ) : Bool :=
  let r := List.range p
  r.all fun x => r.all fun y => r.all fun z =>
    (x == 0 && y == 0 && z == 0) ||
    !(test c (mulVec T.P ⟨x,y,z⟩) (T.r * p) 1)

/-- Obstruction to the existence of a volume-one triple: certify a triple with
volume divisible by p but p-blocked. -/
noncomputable def obstruction (c : Chart) (T : Triple) (p : ℕ) (n d : ℤ) : Bool :=
  prime p && decide (n ≠ 0 ∧ (p:ℤ) ∣ n ∧ ¬ (p:ℤ) ∣ d) &&
  basis c T n d && blocked c T p

def formEq (a b : Form Diff) : Bool :=
  a.xxxx.equal b.xxxx && a.xxxy.equal b.xxxy && a.xxxz.equal b.xxxz &&
  a.xxyy.equal b.xxyy && a.xxyz.equal b.xxyz && a.xxzz.equal b.xxzz &&
  a.xyyy.equal b.xyyy && a.xyyz.equal b.xyyz && a.xyzz.equal b.xyzz &&
  a.xzzz.equal b.xzzz && a.yyyy.equal b.yyyy && a.yyyz.equal b.yyyz &&
  a.yyzz.equal b.yyzz && a.yzzz.equal b.yzzz && a.zzzz.equal b.zzzz

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
noncomputable def pull : Form Diff → Mat Diff → Form Diff :=
  (fun (A : OAI.NumberTheory.Beal.Klein.Form OAI.NumberTheory.Beal.Diff) (m : OAI.NumberTheory.Beal.Klein.Mat OAI.NumberTheory.Beal.Diff) ↦
  let cse_0 := Nat.mul A.6.1;
  let cse_1 := Nat.mul A.11.1;
  let cse_2 := Nat.mul A.1.1;
  let cse_3 := Nat.mul A.10.2;
  let cse_4 := Nat.mul A.6.2;
  let cse_5 := Nat.mul A.3.2;
  let cse_6 := Nat.mul A.7.1;
  let cse_7 := Nat.mul A.3.1;
  let cse_8 := Nat.mul A.4.2;
  let cse_9 := Nat.mul A.2.1;
  let cse_10 := Nat.mul A.1.2;
  let cse_11 := Nat.mul A.15.2;
  let cse_12 := Nat.mul A.4.1;
  let cse_13 := Nat.mul A.15.1;
  let cse_14 := Nat.mul A.11.2;
  let cse_15 := Nat.mul A.10.1;
  let cse_16 := Nat.mul A.2.2;
  let cse_17 := Nat.mul A.7.2;
  let cse_18 := Nat.mul m.2.1.2;
  let cse_19 := Nat.mul m.2.1.1;
  let cse_20 := Nat.mul m.1.1.2;
  let cse_21 := Nat.mul m.2.3.2;
  let cse_22 := Nat.mul m.1.2.2;
  let cse_23 := Nat.mul m.2.3.1;
  let cse_24 := Nat.mul m.2.2.1;
  let cse_25 := Nat.mul m.3.1.1;
  let cse_26 := Nat.mul m.3.2.2;
  let cse_27 := Nat.mul m.1.3.2;
  let cse_28 := Nat.mul m.1.1.1;
  let cse_29 := Nat.mul m.2.2.2;
  let cse_30 := Nat.mul m.3.2.1;
  let cse_31 := Nat.mul m.1.2.1;
  let cse_32 := Nat.mul m.1.3.1;
  let cse_33 := Nat.mul m.3.1.2;
  let cse_34 := Nat.mul m.3.3.1;
  let cse_35 := Nat.mul m.3.3.2;
  let cse_36 := Nat.add (Nat.mul (nat_lit 2) A.11.2) (Nat.mul (nat_lit 0) A.11.1);
  let cse_37 := Nat.add (Nat.mul (nat_lit 2) A.1.2) (Nat.mul (nat_lit 0) A.1.1);
  let cse_38 := Nat.add (Nat.mul (nat_lit 2) A.11.1) (Nat.mul (nat_lit 0) A.11.2);
  let cse_39 := Nat.add (Nat.mul (nat_lit 2) A.1.1) (Nat.mul (nat_lit 0) A.1.2);
  let cse_40 := Nat.add (Nat.mul (nat_lit 2) A.15.2) (Nat.mul (nat_lit 0) A.15.1);
  let cse_41 := Nat.add (Nat.mul (nat_lit 2) A.15.1) (Nat.mul (nat_lit 0) A.15.2);
  let cse_42 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) A.8.1) (Nat.mul (nat_lit 0) A.8.2));
  let cse_43 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) A.9.1) (Nat.mul (nat_lit 0) A.9.2));
  let cse_44 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) A.8.2) (Nat.mul (nat_lit 0) A.8.1));
  let cse_45 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) A.9.2) (Nat.mul (nat_lit 0) A.9.1));
  let cse_46 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) A.14.1) (Nat.mul (nat_lit 0) A.14.2));
  let cse_47 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) A.13.2) (Nat.mul (nat_lit 0) A.13.1));
  let cse_48 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) A.5.2) (Nat.mul (nat_lit 0) A.5.1));
  let cse_49 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) A.14.2) (Nat.mul (nat_lit 0) A.14.1));
  let cse_50 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) A.5.1) (Nat.mul (nat_lit 0) A.5.2));
  let cse_51 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) A.12.2) (Nat.mul (nat_lit 0) A.12.1));
  let cse_52 := Nat.mul (Nat.add (Nat.mul (nat_lit 3) A.13.1) (Nat.mul (nat_lit 0) A.13.2));
  let cse_53 := Nat.mul (Nat.add (Nat.mul (nat_lit 2) A.12.1) (Nat.mul (nat_lit 0) A.12.2));
  let cse_54 := Nat.mul (Nat.add (cse_15 m.3.3.2) (cse_3 m.3.3.1));
  let cse_55 := Nat.mul (Nat.add (cse_0 m.2.3.1) (cse_4 m.2.3.2));
  let cse_56 := Nat.mul (Nat.add (cse_15 m.1.3.2) (cse_3 m.1.3.1));
  let cse_57 := Nat.mul (Nat.add (cse_0 m.1.3.1) (cse_4 m.1.3.2));
  let cse_58 := Nat.mul (Nat.add (cse_13 m.2.3.2) (cse_11 m.2.3.1));
  let cse_59 := Nat.mul (Nat.add (cse_13 m.1.3.2) (cse_11 m.1.3.1));
  let cse_60 := Nat.mul (Nat.add (cse_15 m.1.3.1) (cse_3 m.1.3.2));
  let cse_61 := Nat.mul (Nat.add (cse_13 m.2.3.1) (cse_11 m.2.3.2));
  let cse_62 := Nat.mul (Nat.add (cse_13 m.3.3.2) (cse_11 m.3.3.1));
  let cse_63 := Nat.mul (Nat.add (cse_15 m.2.3.1) (cse_3 m.2.3.2));
  let cse_64 := Nat.mul (Nat.add (cse_0 m.3.3.2) (cse_4 m.3.3.1));
  let cse_65 := Nat.mul (Nat.add (cse_0 m.2.3.2) (cse_4 m.2.3.1));
  let cse_66 := Nat.mul (Nat.add (cse_0 m.3.3.1) (cse_4 m.3.3.2));
  let cse_67 := Nat.mul (Nat.add (cse_13 m.1.3.1) (cse_11 m.1.3.2));
  let cse_68 := Nat.mul (Nat.add (cse_0 m.1.3.2) (cse_4 m.1.3.1));
  let cse_69 := Nat.mul (Nat.add (cse_15 m.3.3.1) (cse_3 m.3.3.2));
  let cse_70 := Nat.mul (Nat.add (cse_13 m.3.3.1) (cse_11 m.3.3.2));
  let cse_71 := Nat.mul (Nat.add (cse_15 m.2.3.2) (cse_3 m.2.3.1));
  let cse_72 := Nat.add (Nat.add (cse_9 m.2.2.2) (cse_16 m.2.2.1)) (Nat.add (cse_7 m.2.3.2) (cse_5 m.2.3.1));
  let cse_73 := Nat.add (Nat.add (cse_9 m.1.2.2) (cse_16 m.1.2.1)) (Nat.add (cse_7 m.1.3.2) (cse_5 m.1.3.1));
  let cse_74 := Nat.add (Nat.add (cse_9 m.3.2.1) (cse_16 m.3.2.2)) (Nat.add (cse_7 m.3.3.1) (cse_5 m.3.3.2));
  let cse_75 := Nat.add (Nat.add (cse_9 m.1.2.1) (cse_16 m.1.2.2)) (Nat.add (cse_7 m.1.3.1) (cse_5 m.1.3.2));
  let cse_76 := Nat.add (Nat.add (cse_9 m.2.2.1) (cse_16 m.2.2.2)) (Nat.add (cse_7 m.2.3.1) (cse_5 m.2.3.2));
  let cse_77 := Nat.add (Nat.add (cse_9 m.3.2.2) (cse_16 m.3.2.1)) (Nat.add (cse_7 m.3.3.2) (cse_5 m.3.3.1));
  let cse_78 := Nat.mul (Nat.add (cse_46 m.1.3.2) (cse_49 m.1.3.1));
  let cse_79 := Nat.mul (Nat.add (cse_43 m.1.3.1) (cse_45 m.1.3.2));
  let cse_80 := Nat.mul (Nat.add (cse_46 m.2.3.1) (cse_49 m.2.3.2));
  let cse_81 := Nat.mul (Nat.add (cse_52 m.1.3.2) (cse_47 m.1.3.1));
  let cse_82 := Nat.mul (Nat.add (cse_52 m.3.3.2) (cse_47 m.3.3.1));
  let cse_83 := Nat.mul (Nat.add (cse_46 m.3.3.2) (cse_49 m.3.3.1));
  let cse_84 := Nat.mul (Nat.add (cse_52 m.1.3.1) (cse_47 m.1.3.2));
  let cse_85 := Nat.mul (Nat.add (cse_46 m.1.3.1) (cse_49 m.1.3.2));
  let cse_86 := Nat.mul (Nat.add (cse_43 m.3.3.1) (cse_45 m.3.3.2));
  let cse_87 := Nat.mul (Nat.add (cse_43 m.1.3.2) (cse_45 m.1.3.1));
  let cse_88 := Nat.mul (Nat.add (cse_52 m.2.3.2) (cse_47 m.2.3.1));
  let cse_89 := Nat.mul (Nat.add (cse_46 m.2.3.2) (cse_49 m.2.3.1));
  let cse_90 := Nat.mul (Nat.add (cse_43 m.3.3.2) (cse_45 m.3.3.1));
  let cse_91 := Nat.mul (Nat.add (cse_52 m.2.3.1) (cse_47 m.2.3.2));
  let cse_92 := Nat.mul (Nat.add (cse_43 m.2.3.2) (cse_45 m.2.3.1));
  let cse_93 := Nat.mul (Nat.add (cse_52 m.3.3.1) (cse_47 m.3.3.2));
  let cse_94 := Nat.mul (Nat.add (cse_43 m.2.3.1) (cse_45 m.2.3.2));
  let cse_95 := Nat.mul (Nat.add (cse_46 m.3.3.1) (cse_49 m.3.3.2));
  let cse_96 := Nat.mul (Nat.add (cse_61 m.2.3.1) (cse_58 m.2.3.2));
  let cse_97 := Nat.mul (Nat.add (cse_67 m.1.3.1) (cse_59 m.1.3.2));
  let cse_98 := Nat.mul (Nat.add (cse_67 m.1.3.2) (cse_59 m.1.3.1));
  let cse_99 := Nat.mul (Nat.add (cse_60 m.1.3.1) (cse_56 m.1.3.2));
  let cse_100 := Nat.mul (Nat.add (cse_69 m.3.3.2) (cse_54 m.3.3.1));
  let cse_101 := Nat.mul (Nat.add (cse_60 m.1.3.2) (cse_56 m.1.3.1));
  let cse_102 := Nat.mul (Nat.add (cse_61 m.2.3.2) (cse_58 m.2.3.1));
  let cse_103 := Nat.mul (Nat.add (cse_63 m.2.3.1) (cse_71 m.2.3.2));
  let cse_104 := Nat.mul (Nat.add (cse_63 m.2.3.2) (cse_71 m.2.3.1));
  let cse_105 := Nat.mul (Nat.add (cse_70 m.3.3.2) (cse_62 m.3.3.1));
  let cse_106 := Nat.mul (Nat.add (cse_69 m.3.3.1) (cse_54 m.3.3.2));
  let cse_107 := Nat.mul (Nat.add (cse_70 m.3.3.1) (cse_62 m.3.3.2));
  let cse_108 := Nat.add (Nat.add (Nat.add (cse_28 A.2.1) (cse_20 A.2.2)) (Nat.add (cse_31 A.4.1) (cse_22 A.4.2))) (Nat.add (cse_32 A.5.1) (cse_27 A.5.2));
  let cse_109 := Nat.add (Nat.add (Nat.add (cse_28 A.4.1) (cse_20 A.4.2)) (Nat.add (cse_31 A.7.1) (cse_22 A.7.2))) (Nat.add (cse_32 A.8.1) (cse_27 A.8.2));
  let cse_110 := Nat.add (Nat.add (Nat.add (cse_19 A.4.1) (cse_18 A.4.2)) (Nat.add (cse_24 A.7.1) (cse_29 A.7.2))) (Nat.add (cse_23 A.8.1) (cse_21 A.8.2));
  let cse_111 := Nat.add (Nat.add (Nat.add (cse_19 A.5.1) (cse_18 A.5.2)) (Nat.add (cse_24 A.8.1) (cse_29 A.8.2))) (Nat.add (cse_23 A.9.1) (cse_21 A.9.2));
  let cse_112 := Nat.add (Nat.add (Nat.add (cse_28 A.4.2) (cse_20 A.4.1)) (Nat.add (cse_31 A.7.2) (cse_22 A.7.1))) (Nat.add (cse_32 A.8.2) (cse_27 A.8.1));
  let cse_113 := Nat.add (Nat.add (Nat.add (cse_19 A.6.1) (cse_18 A.6.2)) (Nat.add (cse_24 A.9.1) (cse_29 A.9.2))) (Nat.add (cse_23 A.10.1) (cse_21 A.10.2));
  let cse_114 := Nat.add (Nat.add (Nat.add (cse_28 A.6.1) (cse_20 A.6.2)) (Nat.add (cse_31 A.9.1) (cse_22 A.9.2))) (Nat.add (cse_32 A.10.1) (cse_27 A.10.2));
  let cse_115 := Nat.add (Nat.add (Nat.add (cse_19 A.8.2) (cse_18 A.8.1)) (Nat.add (cse_24 A.12.2) (cse_29 A.12.1))) (Nat.add (cse_23 A.13.2) (cse_21 A.13.1));
  let cse_116 := Nat.add (Nat.add (Nat.add (cse_19 A.4.2) (cse_18 A.4.1)) (Nat.add (cse_24 A.7.2) (cse_29 A.7.1))) (Nat.add (cse_23 A.8.2) (cse_21 A.8.1));
  let cse_117 := Nat.add (Nat.add (Nat.add (cse_19 A.9.2) (cse_18 A.9.1)) (Nat.add (cse_24 A.13.2) (cse_29 A.13.1))) (Nat.add (cse_23 A.14.2) (cse_21 A.14.1));
  let cse_118 := Nat.add (Nat.add (Nat.add (cse_28 A.8.1) (cse_20 A.8.2)) (Nat.add (cse_31 A.12.1) (cse_22 A.12.2))) (Nat.add (cse_32 A.13.1) (cse_27 A.13.2));
  let cse_119 := Nat.add (Nat.add (Nat.add (cse_28 A.2.2) (cse_20 A.2.1)) (Nat.add (cse_31 A.4.2) (cse_22 A.4.1))) (Nat.add (cse_32 A.5.2) (cse_27 A.5.1));
  let cse_120 := Nat.add (Nat.add (Nat.add (cse_19 A.2.2) (cse_18 A.2.1)) (Nat.add (cse_24 A.4.2) (cse_29 A.4.1))) (Nat.add (cse_23 A.5.2) (cse_21 A.5.1));
  let cse_121 := Nat.add (Nat.add (Nat.add (cse_28 A.3.2) (cse_20 A.3.1)) (Nat.add (cse_31 A.5.2) (cse_22 A.5.1))) (Nat.add (cse_32 A.6.2) (cse_27 A.6.1));
  let cse_122 := Nat.add (Nat.add (Nat.add (cse_28 A.9.2) (cse_20 A.9.1)) (Nat.add (cse_31 A.13.2) (cse_22 A.13.1))) (Nat.add (cse_32 A.14.2) (cse_27 A.14.1));
  let cse_123 := Nat.add (Nat.add (Nat.add (cse_28 A.6.2) (cse_20 A.6.1)) (Nat.add (cse_31 A.9.2) (cse_22 A.9.1))) (Nat.add (cse_32 A.10.2) (cse_27 A.10.1));
  let cse_124 := Nat.add (Nat.add (Nat.add (cse_19 A.8.1) (cse_18 A.8.2)) (Nat.add (cse_24 A.12.1) (cse_29 A.12.2))) (Nat.add (cse_23 A.13.1) (cse_21 A.13.2));
  let cse_125 := Nat.add (Nat.add (Nat.add (cse_19 A.9.1) (cse_18 A.9.2)) (Nat.add (cse_24 A.13.1) (cse_29 A.13.2))) (Nat.add (cse_23 A.14.1) (cse_21 A.14.2));
  let cse_126 := Nat.add (Nat.add (Nat.add (cse_19 A.3.2) (cse_18 A.3.1)) (Nat.add (cse_24 A.5.2) (cse_29 A.5.1))) (Nat.add (cse_23 A.6.2) (cse_21 A.6.1));
  let cse_127 := Nat.add (Nat.add (Nat.add (cse_19 A.6.2) (cse_18 A.6.1)) (Nat.add (cse_24 A.9.2) (cse_29 A.9.1))) (Nat.add (cse_23 A.10.2) (cse_21 A.10.1));
  let cse_128 := Nat.add (Nat.add (Nat.add (cse_19 A.5.2) (cse_18 A.5.1)) (Nat.add (cse_24 A.8.2) (cse_29 A.8.1))) (Nat.add (cse_23 A.9.2) (cse_21 A.9.1));
  let cse_129 := Nat.add (Nat.add (Nat.add (cse_28 A.5.1) (cse_20 A.5.2)) (Nat.add (cse_31 A.8.1) (cse_22 A.8.2))) (Nat.add (cse_32 A.9.1) (cse_27 A.9.2));
  let cse_130 := Nat.add (Nat.add (Nat.add (cse_28 A.9.1) (cse_20 A.9.2)) (Nat.add (cse_31 A.13.1) (cse_22 A.13.2))) (Nat.add (cse_32 A.14.1) (cse_27 A.14.2));
  let cse_131 := Nat.add (Nat.add (Nat.add (cse_19 A.2.1) (cse_18 A.2.2)) (Nat.add (cse_24 A.4.1) (cse_29 A.4.2))) (Nat.add (cse_23 A.5.1) (cse_21 A.5.2));
  let cse_132 := Nat.add (Nat.add (Nat.add (cse_28 A.3.1) (cse_20 A.3.2)) (Nat.add (cse_31 A.5.1) (cse_22 A.5.2))) (Nat.add (cse_32 A.6.1) (cse_27 A.6.2));
  let cse_133 := Nat.add (Nat.add (Nat.add (cse_19 A.3.1) (cse_18 A.3.2)) (Nat.add (cse_24 A.5.1) (cse_29 A.5.2))) (Nat.add (cse_23 A.6.1) (cse_21 A.6.2));
  let cse_134 := Nat.add (Nat.add (Nat.add (cse_28 A.5.2) (cse_20 A.5.1)) (Nat.add (cse_31 A.8.2) (cse_22 A.8.1))) (Nat.add (cse_32 A.9.2) (cse_27 A.9.1));
  let cse_135 := Nat.add (Nat.add (Nat.add (cse_28 A.8.2) (cse_20 A.8.1)) (Nat.add (cse_31 A.12.2) (cse_22 A.12.1))) (Nat.add (cse_32 A.13.2) (cse_27 A.13.1));
  let cse_136 := Nat.mul (Nat.add (Nat.add (cse_12 m.3.2.2) (cse_8 m.3.2.1)) (Nat.add (cse_50 m.3.3.2) (cse_48 m.3.3.1)));
  let cse_137 := Nat.mul (Nat.add (Nat.add (cse_1 m.3.2.1) (cse_14 m.3.2.2)) (Nat.add (cse_53 m.3.3.1) (cse_51 m.3.3.2)));
  let cse_138 := Nat.mul (Nat.add (Nat.add (cse_1 m.2.2.1) (cse_14 m.2.2.2)) (Nat.add (cse_53 m.2.3.1) (cse_51 m.2.3.2)));
  let cse_139 := Nat.mul (Nat.add (Nat.add (cse_12 m.3.2.1) (cse_8 m.3.2.2)) (Nat.add (cse_50 m.3.3.1) (cse_48 m.3.3.2)));
  let cse_140 := Nat.mul (Nat.add (Nat.add (cse_1 m.1.2.2) (cse_14 m.1.2.1)) (Nat.add (cse_53 m.1.3.2) (cse_51 m.1.3.1)));
  let cse_141 := Nat.mul (Nat.add (Nat.add (cse_6 m.3.2.2) (cse_17 m.3.2.1)) (Nat.add (cse_42 m.3.3.2) (cse_44 m.3.3.1)));
  let cse_142 := Nat.mul (Nat.add (Nat.add (cse_12 m.2.2.1) (cse_8 m.2.2.2)) (Nat.add (cse_50 m.2.3.1) (cse_48 m.2.3.2)));
  let cse_143 := Nat.mul (Nat.add (Nat.add (cse_12 m.1.2.2) (cse_8 m.1.2.1)) (Nat.add (cse_50 m.1.3.2) (cse_48 m.1.3.1)));
  let cse_144 := Nat.mul (Nat.add (Nat.add (cse_6 m.1.2.2) (cse_17 m.1.2.1)) (Nat.add (cse_42 m.1.3.2) (cse_44 m.1.3.1)));
  let cse_145 := Nat.mul (Nat.add (Nat.add (cse_1 m.2.2.2) (cse_14 m.2.2.1)) (Nat.add (cse_53 m.2.3.2) (cse_51 m.2.3.1)));
  let cse_146 := Nat.mul (Nat.add (Nat.add (cse_6 m.2.2.2) (cse_17 m.2.2.1)) (Nat.add (cse_42 m.2.3.2) (cse_44 m.2.3.1)));
  let cse_147 := Nat.mul (Nat.add (Nat.add (cse_1 m.3.2.2) (cse_14 m.3.2.1)) (Nat.add (cse_53 m.3.3.2) (cse_51 m.3.3.1)));
  let cse_148 := Nat.mul (Nat.add (Nat.add (cse_12 m.2.2.2) (cse_8 m.2.2.1)) (Nat.add (cse_50 m.2.3.2) (cse_48 m.2.3.1)));
  let cse_149 := Nat.mul (Nat.add (Nat.add (cse_6 m.3.2.1) (cse_17 m.3.2.2)) (Nat.add (cse_42 m.3.3.1) (cse_44 m.3.3.2)));
  let cse_150 := Nat.mul (Nat.add (Nat.add (cse_12 m.1.2.1) (cse_8 m.1.2.2)) (Nat.add (cse_50 m.1.3.1) (cse_48 m.1.3.2)));
  let cse_151 := Nat.mul (Nat.add (Nat.add (cse_6 m.1.2.1) (cse_17 m.1.2.2)) (Nat.add (cse_42 m.1.3.1) (cse_44 m.1.3.2)));
  let cse_152 := Nat.mul (Nat.add (Nat.add (cse_1 m.1.2.1) (cse_14 m.1.2.2)) (Nat.add (cse_53 m.1.3.1) (cse_51 m.1.3.2)));
  let cse_153 := Nat.mul (Nat.add (Nat.add (cse_6 m.2.2.1) (cse_17 m.2.2.2)) (Nat.add (cse_42 m.2.3.1) (cse_44 m.2.3.2)));
  let cse_154 := Nat.add (Nat.add (Nat.add (cse_19 A.7.1) (cse_18 A.7.2)) (Nat.add (cse_24 cse_38) (cse_29 cse_36))) (Nat.add (cse_23 A.12.1) (cse_21 A.12.2));
  let cse_155 := Nat.add (Nat.add (Nat.add (cse_19 cse_37) (cse_18 cse_39)) (Nat.add (cse_24 A.2.2) (cse_29 A.2.1))) (Nat.add (cse_23 A.3.2) (cse_21 A.3.1));
  let cse_156 := Nat.add (Nat.add (Nat.add (cse_28 A.10.2) (cse_20 A.10.1)) (Nat.add (cse_31 A.14.2) (cse_22 A.14.1))) (Nat.add (cse_32 cse_40) (cse_27 cse_41));
  let cse_157 := Nat.add (Nat.add (Nat.add (cse_19 A.10.1) (cse_18 A.10.2)) (Nat.add (cse_24 A.14.1) (cse_29 A.14.2))) (Nat.add (cse_23 cse_41) (cse_21 cse_40));
  let cse_158 := Nat.add (Nat.add (Nat.add (cse_28 A.7.2) (cse_20 A.7.1)) (Nat.add (cse_31 cse_36) (cse_22 cse_38))) (Nat.add (cse_32 A.12.2) (cse_27 A.12.1));
  let cse_159 := Nat.add (Nat.add (Nat.add (cse_19 A.7.2) (cse_18 A.7.1)) (Nat.add (cse_24 cse_36) (cse_29 cse_38))) (Nat.add (cse_23 A.12.2) (cse_21 A.12.1));
  let cse_160 := Nat.add (Nat.add (Nat.add (cse_28 A.10.1) (cse_20 A.10.2)) (Nat.add (cse_31 A.14.1) (cse_22 A.14.2))) (Nat.add (cse_32 cse_41) (cse_27 cse_40));
  let cse_161 := Nat.add (Nat.add (Nat.add (cse_19 A.10.2) (cse_18 A.10.1)) (Nat.add (cse_24 A.14.2) (cse_29 A.14.1))) (Nat.add (cse_23 cse_40) (cse_21 cse_41));
  let cse_162 := Nat.add (Nat.add (Nat.add (cse_28 cse_37) (cse_20 cse_39)) (Nat.add (cse_31 A.2.2) (cse_22 A.2.1))) (Nat.add (cse_32 A.3.2) (cse_27 A.3.1));
  let cse_163 := Nat.add (Nat.add (Nat.add (cse_28 A.7.1) (cse_20 A.7.2)) (Nat.add (cse_31 cse_38) (cse_22 cse_36))) (Nat.add (cse_32 A.12.1) (cse_27 A.12.2));
  let cse_164 := Nat.add (Nat.add (Nat.add (cse_28 cse_39) (cse_20 cse_37)) (Nat.add (cse_31 A.2.1) (cse_22 A.2.2))) (Nat.add (cse_32 A.3.1) (cse_27 A.3.2));
  let cse_165 := Nat.add (Nat.add (Nat.add (cse_19 cse_39) (cse_18 cse_37)) (Nat.add (cse_24 A.2.1) (cse_29 A.2.2))) (Nat.add (cse_23 A.3.1) (cse_21 A.3.2));
  let cse_166 := Nat.mul (Nat.add (cse_95 m.3.3.2) (cse_83 m.3.3.1));
  let cse_167 := Nat.mul (Nat.add (cse_85 m.1.3.2) (cse_78 m.1.3.1));
  let cse_168 := Nat.mul (Nat.add (cse_80 m.2.3.1) (cse_89 m.2.3.2));
  let cse_169 := Nat.mul (Nat.add (cse_95 m.3.3.1) (cse_83 m.3.3.2));
  let cse_170 := Nat.mul (Nat.add (cse_85 m.1.3.1) (cse_78 m.1.3.2));
  let cse_171 := Nat.mul (Nat.add (cse_80 m.2.3.2) (cse_89 m.2.3.1));
  let cse_172 := Nat.mul (Nat.add (Nat.add (cse_2 m.3.1.2) (cse_10 m.3.1.1)) (Nat.add (Nat.mul (nat_lit 2) cse_77) (Nat.mul (nat_lit 0) cse_74)));
  let cse_173 := Nat.mul (Nat.add (Nat.add (cse_2 m.1.1.2) (cse_10 m.1.1.1)) (Nat.add (Nat.mul (nat_lit 2) cse_73) (Nat.mul (nat_lit 0) cse_75)));
  let cse_174 := Nat.mul (Nat.add (Nat.add (cse_2 m.1.1.1) (cse_10 m.1.1.2)) (Nat.add (Nat.mul (nat_lit 2) cse_75) (Nat.mul (nat_lit 0) cse_73)));
  let cse_175 := Nat.mul (Nat.add (Nat.add (cse_2 m.3.1.1) (cse_10 m.3.1.2)) (Nat.add (Nat.mul (nat_lit 2) cse_74) (Nat.mul (nat_lit 0) cse_77)));
  let cse_176 := Nat.mul (Nat.add (Nat.add (cse_2 m.2.1.2) (cse_10 m.2.1.1)) (Nat.add (Nat.mul (nat_lit 2) cse_72) (Nat.mul (nat_lit 0) cse_76)));
  let cse_177 := Nat.mul (Nat.add (Nat.add (cse_2 m.2.1.1) (cse_10 m.2.1.2)) (Nat.add (Nat.mul (nat_lit 2) cse_76) (Nat.mul (nat_lit 0) cse_72)));
  let cse_178 := Nat.mul (Nat.add (cse_107 m.3.3.2) (cse_105 m.3.3.1));
  let cse_179 := Nat.mul (Nat.add (cse_96 m.2.3.1) (cse_102 m.2.3.2));
  let cse_180 := Nat.mul (Nat.add (cse_96 m.2.3.2) (cse_102 m.2.3.1));
  let cse_181 := Nat.mul (Nat.add (cse_97 m.1.3.1) (cse_98 m.1.3.2));
  let cse_182 := Nat.mul (Nat.add (cse_97 m.1.3.2) (cse_98 m.1.3.1));
  let cse_183 := Nat.mul (Nat.add (cse_107 m.3.3.1) (cse_105 m.3.3.2));
  let cse_184 := Nat.add (Nat.add (cse_150 m.1.2.1) (cse_143 m.1.2.2)) (Nat.add (cse_57 m.1.3.1) (cse_68 m.1.3.2));
  let cse_185 := Nat.add (Nat.add (cse_142 m.2.2.2) (cse_148 m.2.2.1)) (Nat.add (cse_55 m.2.3.2) (cse_65 m.2.3.1));
  let cse_186 := Nat.add (Nat.add (cse_139 m.3.2.1) (cse_136 m.3.2.2)) (Nat.add (cse_66 m.3.3.1) (cse_64 m.3.3.2));
  let cse_187 := Nat.add (Nat.add (cse_139 m.3.2.2) (cse_136 m.3.2.1)) (Nat.add (cse_66 m.3.3.2) (cse_64 m.3.3.1));
  let cse_188 := Nat.add (Nat.add (cse_150 m.1.2.2) (cse_143 m.1.2.1)) (Nat.add (cse_57 m.1.3.2) (cse_68 m.1.3.1));
  let cse_189 := Nat.add (Nat.add (cse_142 m.2.2.1) (cse_148 m.2.2.2)) (Nat.add (cse_55 m.2.3.1) (cse_65 m.2.3.2));
  let cse_190 := Nat.mul (Nat.add (Nat.add (cse_138 m.2.2.2) (cse_145 m.2.2.1)) (Nat.add (cse_91 m.2.3.2) (cse_88 m.2.3.1)));
  let cse_191 := Nat.mul (Nat.add (Nat.add (cse_151 m.1.2.1) (cse_144 m.1.2.2)) (Nat.add (cse_79 m.1.3.1) (cse_87 m.1.3.2)));
  let cse_192 := Nat.mul (Nat.add (Nat.add (cse_151 m.1.2.2) (cse_144 m.1.2.1)) (Nat.add (cse_79 m.1.3.2) (cse_87 m.1.3.1)));
  let cse_193 := Nat.mul (Nat.add (Nat.add (cse_137 m.3.2.1) (cse_147 m.3.2.2)) (Nat.add (cse_93 m.3.3.1) (cse_82 m.3.3.2)));
  let cse_194 := Nat.mul (Nat.add (Nat.add (cse_153 m.2.2.2) (cse_146 m.2.2.1)) (Nat.add (cse_94 m.2.3.2) (cse_92 m.2.3.1)));
  let cse_195 := Nat.mul (Nat.add (Nat.add (cse_153 m.2.2.1) (cse_146 m.2.2.2)) (Nat.add (cse_94 m.2.3.1) (cse_92 m.2.3.2)));
  let cse_196 := Nat.mul (Nat.add (Nat.add (cse_138 m.2.2.1) (cse_145 m.2.2.2)) (Nat.add (cse_91 m.2.3.1) (cse_88 m.2.3.2)));
  let cse_197 := Nat.mul (Nat.add (Nat.add (cse_152 m.1.2.2) (cse_140 m.1.2.1)) (Nat.add (cse_84 m.1.3.2) (cse_81 m.1.3.1)));
  let cse_198 := Nat.mul (Nat.add (Nat.add (cse_149 m.3.2.1) (cse_141 m.3.2.2)) (Nat.add (cse_86 m.3.3.1) (cse_90 m.3.3.2)));
  let cse_199 := Nat.mul (Nat.add (Nat.add (cse_149 m.3.2.2) (cse_141 m.3.2.1)) (Nat.add (cse_86 m.3.3.2) (cse_90 m.3.3.1)));
  let cse_200 := Nat.mul (Nat.add (Nat.add (cse_152 m.1.2.1) (cse_140 m.1.2.2)) (Nat.add (cse_84 m.1.3.1) (cse_81 m.1.3.2)));
  let cse_201 := Nat.mul (Nat.add (Nat.add (cse_137 m.3.2.2) (cse_147 m.3.2.1)) (Nat.add (cse_93 m.3.3.2) (cse_82 m.3.3.1)));
  let cse_202 := Nat.add (Nat.add (Nat.add (cse_19 cse_134) (cse_18 cse_129)) (Nat.add (cse_24 cse_135) (cse_29 cse_118))) (Nat.add (cse_23 cse_122) (cse_21 cse_130));
  let cse_203 := Nat.add (Nat.add (Nat.add (cse_28 cse_134) (cse_20 cse_129)) (Nat.add (cse_31 cse_135) (cse_22 cse_118))) (Nat.add (cse_32 cse_122) (cse_27 cse_130));
  let cse_204 := Nat.add (Nat.add (Nat.add (cse_25 cse_132) (cse_33 cse_121)) (Nat.add (cse_30 cse_129) (cse_26 cse_134))) (Nat.add (cse_34 cse_114) (cse_35 cse_123));
  let cse_205 := Nat.add (Nat.add (Nat.add (cse_19 cse_128) (cse_18 cse_111)) (Nat.add (cse_24 cse_115) (cse_29 cse_124))) (Nat.add (cse_23 cse_117) (cse_21 cse_125));
  let cse_206 := Nat.add (Nat.add (Nat.add (cse_19 cse_108) (cse_18 cse_119)) (Nat.add (cse_24 cse_109) (cse_29 cse_112))) (Nat.add (cse_23 cse_129) (cse_21 cse_134));
  let cse_207 := Nat.add (Nat.add (Nat.add (cse_25 cse_133) (cse_33 cse_126)) (Nat.add (cse_30 cse_111) (cse_26 cse_128))) (Nat.add (cse_34 cse_113) (cse_35 cse_127));
  let cse_208 := Nat.add (Nat.add (Nat.add (cse_25 cse_111) (cse_33 cse_128)) (Nat.add (cse_30 cse_124) (cse_26 cse_115))) (Nat.add (cse_34 cse_125) (cse_35 cse_117));
  let cse_209 := Nat.add (Nat.add (Nat.add (cse_25 cse_126) (cse_33 cse_133)) (Nat.add (cse_30 cse_128) (cse_26 cse_111))) (Nat.add (cse_34 cse_127) (cse_35 cse_113));
  let cse_210 := Nat.add (Nat.add (Nat.add (cse_28 cse_132) (cse_20 cse_121)) (Nat.add (cse_31 cse_129) (cse_22 cse_134))) (Nat.add (cse_32 cse_114) (cse_27 cse_123));
  let cse_211 := Nat.add (Nat.add (Nat.add (cse_25 cse_131) (cse_33 cse_120)) (Nat.add (cse_30 cse_110) (cse_26 cse_116))) (Nat.add (cse_34 cse_111) (cse_35 cse_128));
  let cse_212 := Nat.add (Nat.add (Nat.add (cse_19 cse_133) (cse_18 cse_126)) (Nat.add (cse_24 cse_111) (cse_29 cse_128))) (Nat.add (cse_23 cse_113) (cse_21 cse_127));
  let cse_213 := Nat.add (Nat.add (Nat.add (cse_25 cse_119) (cse_33 cse_108)) (Nat.add (cse_30 cse_112) (cse_26 cse_109))) (Nat.add (cse_34 cse_134) (cse_35 cse_129));
  let cse_214 := Nat.add (Nat.add (Nat.add (cse_19 cse_126) (cse_18 cse_133)) (Nat.add (cse_24 cse_128) (cse_29 cse_111))) (Nat.add (cse_23 cse_127) (cse_21 cse_113));
  let cse_215 := Nat.add (Nat.add (Nat.add (cse_19 cse_111) (cse_18 cse_128)) (Nat.add (cse_24 cse_124) (cse_29 cse_115))) (Nat.add (cse_23 cse_125) (cse_21 cse_117));
  let cse_216 := Nat.add (Nat.add (Nat.add (cse_19 cse_131) (cse_18 cse_120)) (Nat.add (cse_24 cse_110) (cse_29 cse_116))) (Nat.add (cse_23 cse_111) (cse_21 cse_128));
  let cse_217 := Nat.add (Nat.add (Nat.add (cse_19 cse_119) (cse_18 cse_108)) (Nat.add (cse_24 cse_112) (cse_29 cse_109))) (Nat.add (cse_23 cse_134) (cse_21 cse_129));
  let cse_218 := Nat.add (Nat.add (Nat.add (cse_19 cse_121) (cse_18 cse_132)) (Nat.add (cse_24 cse_134) (cse_29 cse_129))) (Nat.add (cse_23 cse_123) (cse_21 cse_114));
  let cse_219 := Nat.add (Nat.add (Nat.add (cse_25 cse_121) (cse_33 cse_132)) (Nat.add (cse_30 cse_134) (cse_26 cse_129))) (Nat.add (cse_34 cse_123) (cse_35 cse_114));
  let cse_220 := Nat.add (Nat.add (Nat.add (cse_25 cse_128) (cse_33 cse_111)) (Nat.add (cse_30 cse_115) (cse_26 cse_124))) (Nat.add (cse_34 cse_117) (cse_35 cse_125));
  let cse_221 := Nat.add (Nat.add (Nat.add (cse_25 cse_120) (cse_33 cse_131)) (Nat.add (cse_30 cse_116) (cse_26 cse_110))) (Nat.add (cse_34 cse_128) (cse_35 cse_111));
  let cse_222 := Nat.add (Nat.add (Nat.add (cse_25 cse_134) (cse_33 cse_129)) (Nat.add (cse_30 cse_135) (cse_26 cse_118))) (Nat.add (cse_34 cse_122) (cse_35 cse_130));
  let cse_223 := Nat.add (Nat.add (Nat.add (cse_25 cse_108) (cse_33 cse_119)) (Nat.add (cse_30 cse_109) (cse_26 cse_112))) (Nat.add (cse_34 cse_129) (cse_35 cse_134));
  let cse_224 := Nat.add (Nat.add (Nat.add (cse_28 cse_121) (cse_20 cse_132)) (Nat.add (cse_31 cse_134) (cse_22 cse_129))) (Nat.add (cse_32 cse_123) (cse_27 cse_114));
  let cse_225 := Nat.add (Nat.add (Nat.add (cse_25 cse_129) (cse_33 cse_134)) (Nat.add (cse_30 cse_118) (cse_26 cse_135))) (Nat.add (cse_34 cse_130) (cse_35 cse_122));
  let cse_226 := Nat.add (Nat.add (Nat.add (cse_19 cse_129) (cse_18 cse_134)) (Nat.add (cse_24 cse_118) (cse_29 cse_135))) (Nat.add (cse_23 cse_130) (cse_21 cse_122));
  let cse_227 := Nat.add (Nat.add (Nat.add (cse_19 cse_132) (cse_18 cse_121)) (Nat.add (cse_24 cse_129) (cse_29 cse_134))) (Nat.add (cse_23 cse_114) (cse_21 cse_123));
  let cse_228 := Nat.add (Nat.add (Nat.add (cse_28 cse_108) (cse_20 cse_119)) (Nat.add (cse_31 cse_109) (cse_22 cse_112))) (Nat.add (cse_32 cse_129) (cse_27 cse_134));
  let cse_229 := Nat.add (Nat.add (Nat.add (cse_28 cse_129) (cse_20 cse_134)) (Nat.add (cse_31 cse_118) (cse_22 cse_135))) (Nat.add (cse_32 cse_130) (cse_27 cse_122));
  let cse_230 := Nat.add (Nat.add (Nat.add (cse_19 cse_120) (cse_18 cse_131)) (Nat.add (cse_24 cse_116) (cse_29 cse_110))) (Nat.add (cse_23 cse_128) (cse_21 cse_111));
  let cse_231 := Nat.add (Nat.add (Nat.add (cse_28 cse_119) (cse_20 cse_108)) (Nat.add (cse_31 cse_112) (cse_22 cse_109))) (Nat.add (cse_32 cse_134) (cse_27 cse_129));
  let cse_232 := Nat.add (Nat.add (Nat.add (cse_28 cse_164) (cse_20 cse_162)) (Nat.add (cse_31 cse_108) (cse_22 cse_119))) (Nat.add (cse_32 cse_132) (cse_27 cse_121));
  let cse_233 := Nat.add (Nat.add (Nat.add (cse_25 cse_164) (cse_33 cse_162)) (Nat.add (cse_30 cse_108) (cse_26 cse_119))) (Nat.add (cse_34 cse_132) (cse_35 cse_121));
  let cse_234 := Nat.add (Nat.add (Nat.add (cse_25 cse_127) (cse_33 cse_113)) (Nat.add (cse_30 cse_117) (cse_26 cse_125))) (Nat.add (cse_34 cse_161) (cse_35 cse_157));
  let cse_235 := Nat.add (Nat.add (Nat.add (cse_19 cse_162) (cse_18 cse_164)) (Nat.add (cse_24 cse_119) (cse_29 cse_108))) (Nat.add (cse_23 cse_121) (cse_21 cse_132));
  let cse_236 := Nat.add (Nat.add (Nat.add (cse_19 cse_165) (cse_18 cse_155)) (Nat.add (cse_24 cse_131) (cse_29 cse_120))) (Nat.add (cse_23 cse_133) (cse_21 cse_126));
  let cse_237 := Nat.add (Nat.add (Nat.add (cse_19 cse_113) (cse_18 cse_127)) (Nat.add (cse_24 cse_125) (cse_29 cse_117))) (Nat.add (cse_23 cse_157) (cse_21 cse_161));
  let cse_238 := Nat.add (Nat.add (Nat.add (cse_28 cse_123) (cse_20 cse_114)) (Nat.add (cse_31 cse_122) (cse_22 cse_130))) (Nat.add (cse_32 cse_156) (cse_27 cse_160));
  let cse_239 := Nat.add (Nat.add (Nat.add (cse_25 cse_114) (cse_33 cse_123)) (Nat.add (cse_30 cse_130) (cse_26 cse_122))) (Nat.add (cse_34 cse_160) (cse_35 cse_156));
  let cse_240 := Nat.add (Nat.add (Nat.add (cse_19 cse_110) (cse_18 cse_116)) (Nat.add (cse_24 cse_154) (cse_29 cse_159))) (Nat.add (cse_23 cse_124) (cse_21 cse_115));
  let cse_241 := Nat.add (Nat.add (Nat.add (cse_25 cse_155) (cse_33 cse_165)) (Nat.add (cse_30 cse_120) (cse_26 cse_131))) (Nat.add (cse_34 cse_126) (cse_35 cse_133));
  let cse_242 := Nat.add (Nat.add (Nat.add (cse_25 cse_110) (cse_33 cse_116)) (Nat.add (cse_30 cse_154) (cse_26 cse_159))) (Nat.add (cse_34 cse_124) (cse_35 cse_115));
  let cse_243 := Nat.add (Nat.add (Nat.add (cse_25 cse_113) (cse_33 cse_127)) (Nat.add (cse_30 cse_125) (cse_26 cse_117))) (Nat.add (cse_34 cse_157) (cse_35 cse_161));
  let cse_244 := Nat.add (Nat.add (Nat.add (cse_19 cse_114) (cse_18 cse_123)) (Nat.add (cse_24 cse_130) (cse_29 cse_122))) (Nat.add (cse_23 cse_160) (cse_21 cse_156));
  let cse_245 := Nat.add (Nat.add (Nat.add (cse_25 cse_112) (cse_33 cse_109)) (Nat.add (cse_30 cse_158) (cse_26 cse_163))) (Nat.add (cse_34 cse_135) (cse_35 cse_118));
  let cse_246 := Nat.add (Nat.add (Nat.add (cse_19 cse_109) (cse_18 cse_112)) (Nat.add (cse_24 cse_163) (cse_29 cse_158))) (Nat.add (cse_23 cse_118) (cse_21 cse_135));
  let cse_247 := Nat.add (Nat.add (Nat.add (cse_28 cse_114) (cse_20 cse_123)) (Nat.add (cse_31 cse_130) (cse_22 cse_122))) (Nat.add (cse_32 cse_160) (cse_27 cse_156));
  let cse_248 := Nat.add (Nat.add (Nat.add (cse_25 cse_165) (cse_33 cse_155)) (Nat.add (cse_30 cse_131) (cse_26 cse_120))) (Nat.add (cse_34 cse_133) (cse_35 cse_126));
  let cse_249 := Nat.add (Nat.add (Nat.add (cse_19 cse_123) (cse_18 cse_114)) (Nat.add (cse_24 cse_122) (cse_29 cse_130))) (Nat.add (cse_23 cse_156) (cse_21 cse_160));
  let cse_250 := Nat.add (Nat.add (Nat.add (cse_25 cse_123) (cse_33 cse_114)) (Nat.add (cse_30 cse_122) (cse_26 cse_130))) (Nat.add (cse_34 cse_156) (cse_35 cse_160));
  let cse_251 := Nat.add (Nat.add (Nat.add (cse_19 cse_164) (cse_18 cse_162)) (Nat.add (cse_24 cse_108) (cse_29 cse_119))) (Nat.add (cse_23 cse_132) (cse_21 cse_121));
  let cse_252 := Nat.add (Nat.add (Nat.add (cse_28 cse_109) (cse_20 cse_112)) (Nat.add (cse_31 cse_163) (cse_22 cse_158))) (Nat.add (cse_32 cse_118) (cse_27 cse_135));
  let cse_253 := Nat.add (Nat.add (Nat.add (cse_19 cse_155) (cse_18 cse_165)) (Nat.add (cse_24 cse_120) (cse_29 cse_131))) (Nat.add (cse_23 cse_126) (cse_21 cse_133));
  let cse_254 := Nat.add (Nat.add (Nat.add (cse_25 cse_162) (cse_33 cse_164)) (Nat.add (cse_30 cse_119) (cse_26 cse_108))) (Nat.add (cse_34 cse_121) (cse_35 cse_132));
  let cse_255 := Nat.add (Nat.add (Nat.add (cse_25 cse_116) (cse_33 cse_110)) (Nat.add (cse_30 cse_159) (cse_26 cse_154))) (Nat.add (cse_34 cse_115) (cse_35 cse_124));
  let cse_256 := Nat.add (Nat.add (Nat.add (cse_28 cse_112) (cse_20 cse_109)) (Nat.add (cse_31 cse_158) (cse_22 cse_163))) (Nat.add (cse_32 cse_135) (cse_27 cse_118));
  let cse_257 := Nat.add (Nat.add (Nat.add (cse_19 cse_112) (cse_18 cse_109)) (Nat.add (cse_24 cse_158) (cse_29 cse_163))) (Nat.add (cse_23 cse_135) (cse_21 cse_118));
  let cse_258 := Nat.add (Nat.add (Nat.add (cse_19 cse_116) (cse_18 cse_110)) (Nat.add (cse_24 cse_159) (cse_29 cse_154))) (Nat.add (cse_23 cse_115) (cse_21 cse_124));
  let cse_259 := Nat.add (Nat.add (Nat.add (cse_25 cse_109) (cse_33 cse_112)) (Nat.add (cse_30 cse_163) (cse_26 cse_158))) (Nat.add (cse_34 cse_118) (cse_35 cse_135));
  let cse_260 := Nat.add (Nat.add (Nat.add (cse_28 cse_162) (cse_20 cse_164)) (Nat.add (cse_31 cse_119) (cse_22 cse_108))) (Nat.add (cse_32 cse_121) (cse_27 cse_132));
  let cse_261 := Nat.add (Nat.add (Nat.add (cse_19 cse_127) (cse_18 cse_113)) (Nat.add (cse_24 cse_117) (cse_29 cse_125))) (Nat.add (cse_23 cse_161) (cse_21 cse_157));
  let cse_262 := Nat.add (Nat.add (cse_198 m.3.2.1) (cse_199 m.3.2.2)) (Nat.add (cse_106 m.3.3.1) (cse_100 m.3.3.2));
  let cse_263 := Nat.add (Nat.add (cse_195 m.2.2.2) (cse_194 m.2.2.1)) (Nat.add (cse_103 m.2.3.2) (cse_104 m.2.3.1));
  let cse_264 := Nat.add (Nat.add (cse_198 m.3.2.2) (cse_199 m.3.2.1)) (Nat.add (cse_106 m.3.3.2) (cse_100 m.3.3.1));
  let cse_265 := Nat.add (Nat.add (cse_191 m.1.2.1) (cse_192 m.1.2.2)) (Nat.add (cse_99 m.1.3.1) (cse_101 m.1.3.2));
  let cse_266 := Nat.add (Nat.add (cse_191 m.1.2.2) (cse_192 m.1.2.1)) (Nat.add (cse_99 m.1.3.2) (cse_101 m.1.3.1));
  let cse_267 := Nat.add (Nat.add (cse_195 m.2.2.1) (cse_194 m.2.2.2)) (Nat.add (cse_103 m.2.3.1) (cse_104 m.2.3.2));
  let cse_268 := Nat.mul (Nat.add (Nat.add (cse_177 m.2.1.1) (cse_176 m.2.1.2)) (Nat.add (Nat.mul (nat_lit 3) cse_189) (Nat.mul (nat_lit 0) cse_185)));
  let cse_269 := Nat.mul (Nat.add (Nat.add (cse_177 m.2.1.2) (cse_176 m.2.1.1)) (Nat.add (Nat.mul (nat_lit 3) cse_185) (Nat.mul (nat_lit 0) cse_189)));
  let cse_270 := Nat.mul (Nat.add (Nat.add (cse_174 m.1.1.1) (cse_173 m.1.1.2)) (Nat.add (Nat.mul (nat_lit 3) cse_184) (Nat.mul (nat_lit 0) cse_188)));
  let cse_271 := Nat.mul (Nat.add (Nat.add (cse_174 m.1.1.2) (cse_173 m.1.1.1)) (Nat.add (Nat.mul (nat_lit 3) cse_188) (Nat.mul (nat_lit 0) cse_184)));
  let cse_272 := Nat.mul (Nat.add (Nat.add (cse_175 m.3.1.1) (cse_172 m.3.1.2)) (Nat.add (Nat.mul (nat_lit 3) cse_186) (Nat.mul (nat_lit 0) cse_187)));
  let cse_273 := Nat.mul (Nat.add (Nat.add (cse_175 m.3.1.2) (cse_172 m.3.1.1)) (Nat.add (Nat.mul (nat_lit 3) cse_187) (Nat.mul (nat_lit 0) cse_186)));
  let cse_274 := Nat.mul (Nat.add (Nat.add (cse_200 m.1.2.2) (cse_197 m.1.2.1)) (Nat.add (cse_170 m.1.3.2) (cse_167 m.1.3.1)));
  let cse_275 := Nat.mul (Nat.add (Nat.add (cse_196 m.2.2.2) (cse_190 m.2.2.1)) (Nat.add (cse_168 m.2.3.2) (cse_171 m.2.3.1)));
  let cse_276 := Nat.mul (Nat.add (Nat.add (cse_200 m.1.2.1) (cse_197 m.1.2.2)) (Nat.add (cse_170 m.1.3.1) (cse_167 m.1.3.2)));
  let cse_277 := Nat.mul (Nat.add (Nat.add (cse_196 m.2.2.1) (cse_190 m.2.2.2)) (Nat.add (cse_168 m.2.3.1) (cse_171 m.2.3.2)));
  let cse_278 := Nat.mul (Nat.add (Nat.add (cse_193 m.3.2.2) (cse_201 m.3.2.1)) (Nat.add (cse_169 m.3.3.2) (cse_166 m.3.3.1)));
  let cse_279 := Nat.mul (Nat.add (Nat.add (cse_193 m.3.2.1) (cse_201 m.3.2.2)) (Nat.add (cse_169 m.3.3.1) (cse_166 m.3.3.2)));
  let cse_280 := Nat.mul (Nat.add (Nat.add (cse_272 m.3.1.1) (cse_273 m.3.1.2)) (Nat.add (Nat.mul (nat_lit 2) cse_262) (Nat.mul (nat_lit 0) cse_264)));
  let cse_281 := Nat.mul (Nat.add (Nat.add (cse_268 m.2.1.2) (cse_269 m.2.1.1)) (Nat.add (Nat.mul (nat_lit 2) cse_263) (Nat.mul (nat_lit 0) cse_267)));
  let cse_282 := Nat.mul (Nat.add (Nat.add (cse_270 m.1.1.2) (cse_271 m.1.1.1)) (Nat.add (Nat.mul (nat_lit 2) cse_266) (Nat.mul (nat_lit 0) cse_265)));
  let cse_283 := Nat.mul (Nat.add (Nat.add (cse_272 m.3.1.2) (cse_273 m.3.1.1)) (Nat.add (Nat.mul (nat_lit 2) cse_264) (Nat.mul (nat_lit 0) cse_262)));
  let cse_284 := Nat.mul (Nat.add (Nat.add (cse_268 m.2.1.1) (cse_269 m.2.1.2)) (Nat.add (Nat.mul (nat_lit 2) cse_267) (Nat.mul (nat_lit 0) cse_263)));
  let cse_285 := Nat.mul (Nat.add (Nat.add (cse_270 m.1.1.1) (cse_271 m.1.1.2)) (Nat.add (Nat.mul (nat_lit 2) cse_265) (Nat.mul (nat_lit 0) cse_266)));
  let cse_286 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_213) (cse_33 cse_223)) (Nat.add (cse_30 cse_245) (cse_26 cse_259))) (Nat.add (cse_34 cse_222) (cse_35 cse_225)));
  let cse_287 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_230) (cse_33 cse_216)) (Nat.add (cse_30 cse_258) (cse_26 cse_240))) (Nat.add (cse_34 cse_205) (cse_35 cse_215)));
  let cse_288 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_241) (cse_33 cse_248)) (Nat.add (cse_30 cse_221) (cse_26 cse_211))) (Nat.add (cse_34 cse_209) (cse_35 cse_207)));
  let cse_289 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_231) (cse_33 cse_228)) (Nat.add (cse_30 cse_256) (cse_26 cse_252))) (Nat.add (cse_34 cse_203) (cse_35 cse_229)));
  let cse_290 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_224) (cse_33 cse_210)) (Nat.add (cse_30 cse_203) (cse_26 cse_229))) (Nat.add (cse_34 cse_238) (cse_35 cse_247)));
  let cse_291 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_227) (cse_18 cse_218)) (Nat.add (cse_24 cse_226) (cse_29 cse_202))) (Nat.add (cse_23 cse_244) (cse_21 cse_249)));
  let cse_292 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_28 cse_224) (cse_20 cse_210)) (Nat.add (cse_31 cse_203) (cse_22 cse_229))) (Nat.add (cse_32 cse_238) (cse_27 cse_247)));
  let cse_293 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_210) (cse_18 cse_224)) (Nat.add (cse_24 cse_229) (cse_29 cse_203))) (Nat.add (cse_23 cse_247) (cse_21 cse_238)));
  let cse_294 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_216) (cse_18 cse_230)) (Nat.add (cse_24 cse_240) (cse_29 cse_258))) (Nat.add (cse_23 cse_215) (cse_21 cse_205)));
  let cse_295 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_227) (cse_33 cse_218)) (Nat.add (cse_30 cse_226) (cse_26 cse_202))) (Nat.add (cse_34 cse_244) (cse_35 cse_249)));
  let cse_296 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_231) (cse_18 cse_228)) (Nat.add (cse_24 cse_256) (cse_29 cse_252))) (Nat.add (cse_23 cse_203) (cse_21 cse_229)));
  let cse_297 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_236) (cse_18 cse_253)) (Nat.add (cse_24 cse_216) (cse_29 cse_230))) (Nat.add (cse_23 cse_212) (cse_21 cse_214)));
  let cse_298 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_221) (cse_33 cse_211)) (Nat.add (cse_30 cse_255) (cse_26 cse_242))) (Nat.add (cse_34 cse_220) (cse_35 cse_208)));
  let cse_299 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_28 cse_228) (cse_20 cse_231)) (Nat.add (cse_31 cse_252) (cse_22 cse_256))) (Nat.add (cse_32 cse_229) (cse_27 cse_203)));
  let cse_300 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_253) (cse_33 cse_236)) (Nat.add (cse_30 cse_230) (cse_26 cse_216))) (Nat.add (cse_34 cse_214) (cse_35 cse_212)));
  let cse_301 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_217) (cse_18 cse_206)) (Nat.add (cse_24 cse_257) (cse_29 cse_246))) (Nat.add (cse_23 cse_202) (cse_21 cse_226)));
  let cse_302 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_210) (cse_33 cse_224)) (Nat.add (cse_30 cse_229) (cse_26 cse_203))) (Nat.add (cse_34 cse_247) (cse_35 cse_238)));
  let cse_303 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_218) (cse_18 cse_227)) (Nat.add (cse_24 cse_202) (cse_29 cse_226))) (Nat.add (cse_23 cse_249) (cse_21 cse_244)));
  let cse_304 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_206) (cse_33 cse_217)) (Nat.add (cse_30 cse_246) (cse_26 cse_257))) (Nat.add (cse_34 cse_226) (cse_35 cse_202)));
  let cse_305 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_211) (cse_33 cse_221)) (Nat.add (cse_30 cse_242) (cse_26 cse_255))) (Nat.add (cse_34 cse_208) (cse_35 cse_220)));
  let cse_306 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_214) (cse_18 cse_212)) (Nat.add (cse_24 cse_205) (cse_29 cse_215))) (Nat.add (cse_23 cse_261) (cse_21 cse_237)));
  let cse_307 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_228) (cse_18 cse_231)) (Nat.add (cse_24 cse_252) (cse_29 cse_256))) (Nat.add (cse_23 cse_229) (cse_21 cse_203)));
  let cse_308 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_212) (cse_33 cse_214)) (Nat.add (cse_30 cse_215) (cse_26 cse_205))) (Nat.add (cse_34 cse_237) (cse_35 cse_261)));
  let cse_309 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_253) (cse_18 cse_236)) (Nat.add (cse_24 cse_230) (cse_29 cse_216))) (Nat.add (cse_23 cse_214) (cse_21 cse_212)));
  let cse_310 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_216) (cse_33 cse_230)) (Nat.add (cse_30 cse_240) (cse_26 cse_258))) (Nat.add (cse_34 cse_215) (cse_35 cse_205)));
  let cse_311 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_217) (cse_33 cse_206)) (Nat.add (cse_30 cse_257) (cse_26 cse_246))) (Nat.add (cse_34 cse_202) (cse_35 cse_226)));
  let cse_312 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_28 cse_232) (cse_20 cse_260)) (Nat.add (cse_31 cse_228) (cse_22 cse_231))) (Nat.add (cse_32 cse_210) (cse_27 cse_224)));
  let cse_313 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_254) (cse_33 cse_233)) (Nat.add (cse_30 cse_213) (cse_26 cse_223))) (Nat.add (cse_34 cse_219) (cse_35 cse_204)));
  let cse_314 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_260) (cse_33 cse_232)) (Nat.add (cse_30 cse_231) (cse_26 cse_228))) (Nat.add (cse_34 cse_224) (cse_35 cse_210)));
  let cse_315 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_228) (cse_33 cse_231)) (Nat.add (cse_30 cse_252) (cse_26 cse_256))) (Nat.add (cse_34 cse_229) (cse_35 cse_203)));
  let cse_316 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_28 cse_231) (cse_20 cse_228)) (Nat.add (cse_31 cse_256) (cse_22 cse_252))) (Nat.add (cse_32 cse_203) (cse_27 cse_229)));
  let cse_317 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_212) (cse_18 cse_214)) (Nat.add (cse_24 cse_215) (cse_29 cse_205))) (Nat.add (cse_23 cse_237) (cse_21 cse_261)));
  let cse_318 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_209) (cse_33 cse_207)) (Nat.add (cse_30 cse_220) (cse_26 cse_208))) (Nat.add (cse_34 cse_234) (cse_35 cse_243)));
  let cse_319 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_207) (cse_33 cse_209)) (Nat.add (cse_30 cse_208) (cse_26 cse_220))) (Nat.add (cse_34 cse_243) (cse_35 cse_234)));
  let cse_320 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_28 cse_260) (cse_20 cse_232)) (Nat.add (cse_31 cse_231) (cse_22 cse_228))) (Nat.add (cse_32 cse_224) (cse_27 cse_210)));
  let cse_321 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_233) (cse_33 cse_254)) (Nat.add (cse_30 cse_223) (cse_26 cse_213))) (Nat.add (cse_34 cse_204) (cse_35 cse_219)));
  let cse_322 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_251) (cse_33 cse_235)) (Nat.add (cse_30 cse_206) (cse_26 cse_217))) (Nat.add (cse_34 cse_227) (cse_35 cse_218)));
  let cse_323 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_235) (cse_33 cse_251)) (Nat.add (cse_30 cse_217) (cse_26 cse_206))) (Nat.add (cse_34 cse_218) (cse_35 cse_227)));
  let cse_324 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_219) (cse_33 cse_204)) (Nat.add (cse_30 cse_222) (cse_26 cse_225))) (Nat.add (cse_34 cse_250) (cse_35 cse_239)));
  let cse_325 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_206) (cse_18 cse_217)) (Nat.add (cse_24 cse_246) (cse_29 cse_257))) (Nat.add (cse_23 cse_226) (cse_21 cse_202)));
  let cse_326 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_260) (cse_18 cse_232)) (Nat.add (cse_24 cse_231) (cse_29 cse_228))) (Nat.add (cse_23 cse_224) (cse_21 cse_210)));
  let cse_327 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_214) (cse_33 cse_212)) (Nat.add (cse_30 cse_205) (cse_26 cse_215))) (Nat.add (cse_34 cse_261) (cse_35 cse_237)));
  let cse_328 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_28 cse_210) (cse_20 cse_224)) (Nat.add (cse_31 cse_229) (cse_22 cse_203))) (Nat.add (cse_32 cse_247) (cse_27 cse_238)));
  let cse_329 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_236) (cse_33 cse_253)) (Nat.add (cse_30 cse_216) (cse_26 cse_230))) (Nat.add (cse_34 cse_212) (cse_35 cse_214)));
  let cse_330 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_251) (cse_18 cse_235)) (Nat.add (cse_24 cse_206) (cse_29 cse_217))) (Nat.add (cse_23 cse_227) (cse_21 cse_218)));
  let cse_331 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_232) (cse_18 cse_260)) (Nat.add (cse_24 cse_228) (cse_29 cse_231))) (Nat.add (cse_23 cse_210) (cse_21 cse_224)));
  let cse_332 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_248) (cse_33 cse_241)) (Nat.add (cse_30 cse_211) (cse_26 cse_221))) (Nat.add (cse_34 cse_207) (cse_35 cse_209)));
  let cse_333 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_235) (cse_18 cse_251)) (Nat.add (cse_24 cse_217) (cse_29 cse_206))) (Nat.add (cse_23 cse_218) (cse_21 cse_227)));
  let cse_334 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_218) (cse_33 cse_227)) (Nat.add (cse_30 cse_202) (cse_26 cse_226))) (Nat.add (cse_34 cse_249) (cse_35 cse_244)));
  let cse_335 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_224) (cse_18 cse_210)) (Nat.add (cse_24 cse_203) (cse_29 cse_229))) (Nat.add (cse_23 cse_238) (cse_21 cse_247)));
  let cse_336 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_204) (cse_33 cse_219)) (Nat.add (cse_30 cse_225) (cse_26 cse_222))) (Nat.add (cse_34 cse_239) (cse_35 cse_250)));
  let cse_337 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_19 cse_230) (cse_18 cse_216)) (Nat.add (cse_24 cse_258) (cse_29 cse_240))) (Nat.add (cse_23 cse_205) (cse_21 cse_215)));
  let cse_338 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_232) (cse_33 cse_260)) (Nat.add (cse_30 cse_228) (cse_26 cse_231))) (Nat.add (cse_34 cse_210) (cse_35 cse_224)));
  let cse_339 := Nat.mul (Nat.add (Nat.add (Nat.add (cse_25 cse_223) (cse_33 cse_213)) (Nat.add (cse_30 cse_259) (cse_26 cse_245))) (Nat.add (cse_34 cse_225) (cse_35 cse_222)));
  @OAI.NumberTheory.Beal.Klein.Form.mk OAI.NumberTheory.Beal.Diff (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (cse_285 m.1.1.1) (cse_282 m.1.1.2)) (Nat.add (Nat.add (cse_276 m.1.2.1) (cse_274 m.1.2.2)) (Nat.add (cse_181 m.1.3.1) (cse_182 m.1.3.2)))) (Nat.add (Nat.add (cse_285 m.1.1.2) (cse_282 m.1.1.1)) (Nat.add (Nat.add (cse_276 m.1.2.2) (cse_274 m.1.2.1)) (Nat.add (cse_181 m.1.3.2) (cse_182 m.1.3.1))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_312 m.2.1.1) (cse_320 m.2.1.2)) (Nat.add (cse_299 m.2.2.1) (cse_316 m.2.2.2))) (Nat.add (cse_328 m.2.3.1) (cse_292 m.2.3.2))) (Nat.add (Nat.add (Nat.add (cse_312 m.2.1.2) (cse_320 m.2.1.1)) (Nat.add (cse_299 m.2.2.2) (cse_316 m.2.2.1))) (Nat.add (cse_328 m.2.3.2) (cse_292 m.2.3.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_312 m.3.1.1) (cse_320 m.3.1.2)) (Nat.add (cse_299 m.3.2.1) (cse_316 m.3.2.2))) (Nat.add (cse_328 m.3.3.1) (cse_292 m.3.3.2))) (Nat.add (Nat.add (Nat.add (cse_312 m.3.1.2) (cse_320 m.3.1.1)) (Nat.add (cse_299 m.3.2.2) (cse_316 m.3.2.1))) (Nat.add (cse_328 m.3.3.2) (cse_292 m.3.3.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_331 m.2.1.1) (cse_326 m.2.1.2)) (Nat.add (cse_307 m.2.2.1) (cse_296 m.2.2.2))) (Nat.add (cse_293 m.2.3.1) (cse_335 m.2.3.2))) (Nat.add (Nat.add (Nat.add (cse_331 m.2.1.2) (cse_326 m.2.1.1)) (Nat.add (cse_307 m.2.2.2) (cse_296 m.2.2.1))) (Nat.add (cse_293 m.2.3.2) (cse_335 m.2.3.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_331 m.3.1.1) (cse_326 m.3.1.2)) (Nat.add (cse_307 m.3.2.1) (cse_296 m.3.2.2))) (Nat.add (cse_293 m.3.3.1) (cse_335 m.3.3.2))) (Nat.add (Nat.add (Nat.add (cse_331 m.3.1.2) (cse_326 m.3.1.1)) (Nat.add (cse_307 m.3.2.2) (cse_296 m.3.2.1))) (Nat.add (cse_293 m.3.3.2) (cse_335 m.3.3.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_338 m.3.1.1) (cse_314 m.3.1.2)) (Nat.add (cse_315 m.3.2.1) (cse_289 m.3.2.2))) (Nat.add (cse_302 m.3.3.1) (cse_290 m.3.3.2))) (Nat.add (Nat.add (Nat.add (cse_338 m.3.1.2) (cse_314 m.3.1.1)) (Nat.add (cse_315 m.3.2.2) (cse_289 m.3.2.1))) (Nat.add (cse_302 m.3.3.2) (cse_290 m.3.3.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_330 m.2.1.1) (cse_333 m.2.1.2)) (Nat.add (cse_325 m.2.2.1) (cse_301 m.2.2.2))) (Nat.add (cse_291 m.2.3.1) (cse_303 m.2.3.2))) (Nat.add (Nat.add (Nat.add (cse_330 m.2.1.2) (cse_333 m.2.1.1)) (Nat.add (cse_325 m.2.2.2) (cse_301 m.2.2.1))) (Nat.add (cse_291 m.2.3.2) (cse_303 m.2.3.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_330 m.3.1.1) (cse_333 m.3.1.2)) (Nat.add (cse_325 m.3.2.1) (cse_301 m.3.2.2))) (Nat.add (cse_291 m.3.3.1) (cse_303 m.3.3.2))) (Nat.add (Nat.add (Nat.add (cse_330 m.3.1.2) (cse_333 m.3.1.1)) (Nat.add (cse_325 m.3.2.2) (cse_301 m.3.2.1))) (Nat.add (cse_291 m.3.3.2) (cse_303 m.3.3.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_322 m.3.1.1) (cse_323 m.3.1.2)) (Nat.add (cse_304 m.3.2.1) (cse_311 m.3.2.2))) (Nat.add (cse_295 m.3.3.1) (cse_334 m.3.3.2))) (Nat.add (Nat.add (Nat.add (cse_322 m.3.1.2) (cse_323 m.3.1.1)) (Nat.add (cse_304 m.3.2.2) (cse_311 m.3.2.1))) (Nat.add (cse_295 m.3.3.2) (cse_334 m.3.3.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_321 m.3.1.1) (cse_313 m.3.1.2)) (Nat.add (cse_339 m.3.2.1) (cse_286 m.3.2.2))) (Nat.add (cse_336 m.3.3.1) (cse_324 m.3.3.2))) (Nat.add (Nat.add (Nat.add (cse_321 m.3.1.2) (cse_313 m.3.1.1)) (Nat.add (cse_339 m.3.2.2) (cse_286 m.3.2.1))) (Nat.add (cse_336 m.3.3.2) (cse_324 m.3.3.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (cse_284 m.2.1.1) (cse_281 m.2.1.2)) (Nat.add (Nat.add (cse_277 m.2.2.1) (cse_275 m.2.2.2)) (Nat.add (cse_179 m.2.3.1) (cse_180 m.2.3.2)))) (Nat.add (Nat.add (cse_284 m.2.1.2) (cse_281 m.2.1.1)) (Nat.add (Nat.add (cse_277 m.2.2.2) (cse_275 m.2.2.1)) (Nat.add (cse_179 m.2.3.2) (cse_180 m.2.3.1))))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_297 m.3.1.1) (cse_309 m.3.1.2)) (Nat.add (cse_294 m.3.2.1) (cse_337 m.3.2.2))) (Nat.add (cse_317 m.3.3.1) (cse_306 m.3.3.2))) (Nat.add (Nat.add (Nat.add (cse_297 m.3.1.2) (cse_309 m.3.1.1)) (Nat.add (cse_294 m.3.2.2) (cse_337 m.3.2.1))) (Nat.add (cse_317 m.3.3.2) (cse_306 m.3.3.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_329 m.3.1.1) (cse_300 m.3.1.2)) (Nat.add (cse_310 m.3.2.1) (cse_287 m.3.2.2))) (Nat.add (cse_308 m.3.3.1) (cse_327 m.3.3.2))) (Nat.add (Nat.add (Nat.add (cse_329 m.3.1.2) (cse_300 m.3.1.1)) (Nat.add (cse_310 m.3.2.2) (cse_287 m.3.2.1))) (Nat.add (cse_308 m.3.3.2) (cse_327 m.3.3.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (Nat.add (cse_332 m.3.1.1) (cse_288 m.3.1.2)) (Nat.add (cse_305 m.3.2.1) (cse_298 m.3.2.2))) (Nat.add (cse_319 m.3.3.1) (cse_318 m.3.3.2))) (Nat.add (Nat.add (Nat.add (cse_332 m.3.1.2) (cse_288 m.3.1.1)) (Nat.add (cse_305 m.3.2.2) (cse_298 m.3.2.1))) (Nat.add (cse_319 m.3.3.2) (cse_318 m.3.3.1)))) (OAI.NumberTheory.Beal.Diff.mk (Nat.add (Nat.add (cse_280 m.3.1.1) (cse_283 m.3.1.2)) (Nat.add (Nat.add (cse_279 m.3.2.1) (cse_278 m.3.2.2)) (Nat.add (cse_183 m.3.3.1) (cse_178 m.3.3.2)))) (Nat.add (Nat.add (cse_280 m.3.1.2) (cse_283 m.3.1.1)) (Nat.add (Nat.add (cse_279 m.3.2.2) (cse_278 m.3.2.1)) (Nat.add (cse_183 m.3.3.2) (cse_178 m.3.3.1))))))

/-- Reduction to one of the models for the final box search. -/
noncomputable def box (c : Chart) (T : Triple) (b : Box) : Bool :=
  basis c T 1 b.d && blocked c T 2 && blocked c T 3 &&
  formEq ((pull c.A T.P).scale b.g) (b.A.cast.scale (T.r^4))

inductive Cert where
  | good (p : ℕ) (z : Vec Diff)
  | obstruction (T : Triple) (p : ℕ) (n d : ℤ)
  | box (T : Triple) (i : ℕ)

noncomputable def method (c : Chart) : Cert → Bool
  | .good p z => good c p z
  | .obstruction T p n d => obstruction c T p n d
  | .box T i => boxes[i]?.any (box c T)

noncomputable def verify (a : InvData ℤ) (cert : Cert) : Bool :=
  let c := select a.cast
  nonzero c.d && method c cert

/-- Verifier goal. -/
def Verified : Prop :=
  ∀ a ∈ candidates, ∃ cert, verify a cert = true

end OAI.NumberTheory.Beal.Klein.Elimination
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

/-! ### Exact test -/

/-! ### Direct sieve -/

-- In addition to y=0, remove y=z (irrelevant when checking points with
-- coprime |y| and z, except z=1; we then know Z=y^j=1).
def initial (bias count z : Nat) : Nat :=
  let m := low count
  let rm := (1 <<< bias) ||| (1 <<< (bias+z))
  m &&& (m ^^^ rm)

end OAI.NumberTheory.Beal.Pair
end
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

/-- Tile a mask of width `period` to total width `width`. -/
def tile (period width mask : ℕ) : ℕ :=
  copies period (width/period + 1) (mask &&& low period) &&& low width

/-- Mask from a predicate on an interval starting at zero. -/
def bits (n : ℕ) (f : ℕ → Bool) : ℕ :=
  unionBits n fun i => bif f i then Nat.shiftLeft 1 i else 0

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

/-! ### Modular sieve -/

def lineSlow (p : ℕ) (A : Form ℕ) (offset y z : ℕ) : ℕ :=
  bits p fun x => A.q ⟨x+offset,y+offset,z⟩ % p == 0

def plane (p : ℕ) (A : Form ℤ) (z : ℤ) : ℕ :=
  memo (fun r =>
    let block := unionBits p fun j =>
      let row := line p (A.map (residue p)) (residue p (-100)) j r
      (tile p width row) <<< (width*j)
    tile (width*p) size block)
    (residue p z)

def sieve (A : Form ℤ) (z : ℤ) : ℕ :=
  sift (fun p => plane (max 1 p) A z) [5,7,11,13,17] (low size)

/-! ### Exact test -/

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

/-! ### Local masks -/

def localRow (n k mask : ℕ) (q h : ℤ) : ℕ :=
  memo (fun r =>
    tile k width (bits k fun i => maskTest n k mask q r (tval i)))
    (residue n h)

def initial (q h : ℤ) : ℕ :=
  localRow 4 4 mask4 q h &&& localRow 5 5 mask5 q h &&& localRow 9 3 mask9 q h

/-! ### Square sieve -/

def squares (p : ℕ) : ℕ :=
  unionBits p fun i => 1 <<< (i^2 % p)

def cellSlow (p m q h offset : ℕ) : ℕ :=
  bits p fun i =>
    (squares p).testBit (poly m q h (i+offset) % p)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Optimized tile, by inlining. -/
def cell : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  (fun (p m q h offset : Nat) ↦ @Nat.rec (fun (x : Nat) ↦ Nat) (nat_lit 0) (fun (a s : Nat) ↦ Nat.lor (@cond Nat (Bool.not (@Decidable.rec (@Eq Nat (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0)) (fun (x : Decidable (@Eq Nat (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0))) ↦ Bool) (fun (h : @Eq Nat (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0) → False) ↦ Bool.false) (fun (h : @Eq Nat (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0)) ↦ Bool.true) (@Bool.rec (fun (x : Bool) ↦ @Eq Bool (Nat.beq (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0)) x → Decidable (@Eq Nat (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0))) (fun (h_1 : @Eq Bool (Nat.beq (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0)) Bool.false) ↦ @Decidable.isFalse (@Eq Nat (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0)) (@Nat.ne_of_beq_eq_false (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0) h_1)) (fun (h_1 : @Eq Bool (Nat.beq (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0)) Bool.true) ↦ @Decidable.isTrue (@Eq Nat (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0)) (@Nat.eq_of_beq_eq_true (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0) h_1)) (Nat.beq (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0)) (@Eq.refl Bool (Nat.beq (Nat.land (nat_lit 1) (Nat.shiftRight (OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.squares p) (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.pow h (nat_lit 7)) (Nat.mul (Nat.mul (nat_lit 938) (Nat.pow h (nat_lit 5))) (Nat.pow q (nat_lit 3)))) (Nat.mul (Nat.mul (nat_lit 9288) (Nat.pow h (nat_lit 3))) (Nat.pow q (nat_lit 6)))) (Nat.mul (Nat.mul (nat_lit 23328) h) (Nat.pow q (nat_lit 9)))) (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul (nat_lit 21) (Nat.pow h (nat_lit 4))) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul (nat_lit 612) (Nat.pow h (nat_lit 2))) (Nat.pow q (nat_lit 4))) (Nat.mul (nat_lit 3888) (Nat.pow q (nat_lit 7)))))) (Nat.mul m (Nat.mul (Nat.add (Nat.mul (Nat.mul (nat_lit 66) h) (Nat.pow q (nat_lit 2))) (Nat.add a offset)) (Nat.add a offset)))) (Nat.add a offset))) p))) (nat_lit 0)))))) (Nat.shiftLeft (nat_lit 1) a) (nat_lit 0)) s) p)

def row (p : ℕ) (q h : ℤ) : ℕ :=
  memo (fun r =>
    tile p width (cell p (residue p (-1)) (residue p q) r (residue p (-163840))))
    (residue p h)

def sieve (q h : ℤ) : ℕ :=
  sift (fun p => row (max 1 p) q h)
    [7,11,13,16,17,19,23,25,29,31,37,41,43,47,53] (initial q h)

/-! ### Candidate lookup

Rightmost leaf of each left subtree serves as a pivot. No correctness of
the key order or uniqueness is needed; test for equality at the leaf.
-/

/-! ### Run -/

end Syzygy
end OAI.NumberTheory.Beal.Klein.Sieve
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2000 in
def quick : Recursor → ℕ → ℕ → Test := (let cse_0 := Nat.mul (nat_lit 3750000000) (nat_lit 524288);
let cse_1 := Nat.pow (nat_lit 2) (nat_lit 20);
let cse_2 := Nat.pow (nat_lit 2) (nat_lit 6);
let cse_3 := OAI.NumberTheory.Beal.Mordell.Check.Z.mk (nat_lit 1) (nat_lit 0);
let cse_4 := OAI.NumberTheory.Beal.Mordell.Check.Z.mk (nat_lit 0) (nat_lit 0);
let cse_5 := Nat.pow (nat_lit 2) (nat_lit 7);
let cse_6 := fun (x x_1 : Nat) ↦ nat_lit 0;
let cse_7 := fun (x : Nat) ↦ Nat → Nat;
let cse_8 := fun (x x_1 : Nat) ↦ nat_lit 3;
let cse_9 := fun (x x_1 : Nat) ↦ nat_lit 148676;
let cse_10 := Nat.add (nat_lit 524288) (nat_lit 1);
let cse_11 := Nat.add (nat_lit 0) (nat_lit 1);
let cse_12 := fun (x : Nat) ↦ Nat → Nat → Nat;
let cse_13 := OAI.NumberTheory.Beal.Mordell.Check.Vec.mk (nat_lit 1) cse_4;
let cse_14 := OAI.NumberTheory.Beal.Mordell.Check.Vec.mk (nat_lit 1) cse_3;
let cse_15 := OAI.NumberTheory.Beal.Mordell.Check.Vec.mk (nat_lit 1) (OAI.NumberTheory.Beal.Mordell.Check.Z.mk (nat_lit 0) (nat_lit 1));
let cse_16 := OAI.NumberTheory.Beal.Mordell.Check.Vec.mk (nat_lit 0) cse_3;
let cse_17 := Nat.mul (nat_lit 1) cse_11;
let cse_18 := OAI.NumberTheory.Beal.Mordell.Check.Vec.mk (nat_lit 0) cse_4;
let cse_19 := fun (x : Nat) (x_1 : Nat → Nat) (x_2 : Nat) ↦ nat_lit 0;
let cse_20 := fun (x : Nat) (x_1 : Nat → Nat) (tape : Nat) ↦ tape;
let cse_21 := @OAI.NumberTheory.Beal.Mordell.Check.hold (Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat);
let cse_22 := @OAI.NumberTheory.Beal.Mordell.Check.hold (Nat → Nat → Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Beal.Mordell.Check.Vec → Nat → Nat);
let cse_23 := @OAI.NumberTheory.Beal.Mordell.Check.hold (Nat → Nat → Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Beal.Mordell.Check.Vec → Nat → Nat → Nat → Nat);
fun (r : {motive : Nat → Type} → motive (nat_lit 0) → ((n : Nat) → motive n → motive (Nat.add n (nat_lit 1))) → (n : Nat) → motive n) (l r_1 tape : Nat) ↦
let cse_0_1 := @r cse_12 cse_6;
let cse_1_1 := @r fun (x : Nat) ↦ Nat;
let cse_2_1 := Nat.shiftRight tape (nat_lit 20);
let cse_3 := Nat.mod tape cse_1;
let cse_4 := @r fun (x : Nat) ↦ OAI.NumberTheory.Beal.Mordell.Check.Z;
let cse_5_1 := cse_1_1 (nat_lit 0);
let cse_6 := @r cse_7 fun (tape : Nat) ↦ tape;
let cse_7_1 := cse_1_1 (nat_lit 1) cse_8;
let cse_8_1 := Nat.mod cse_2_1 cse_1;
let cse_9_1 := Nat.add cse_8_1;
let cse_10_1 := cse_9_1 (nat_lit 0);
let cse_11_1 := Nat.sub cse_10_1;
let cse_12 := Nat.add (nat_lit 0) (Nat.mul (nat_lit 3750000000) cse_10_1);
let cse_13_1 := Nat.add cse_12;
let cse_14_1 :=
  cse_22 fun (a b c₁ c₂ d₁ d₂ m : Nat) (r_2 : OAI.NumberTheory.Beal.Mordell.Check.Vec) (tape : Nat) ↦
    let cse_0 := Nat.shiftRight tape (nat_lit 7);
    let cse_1 := Nat.pow (nat_lit 2) (Nat.mod tape cse_5);
    let cse_2_2 := Nat.add (nat_lit 0) (Nat.mul a c₁);
    let cse_3 := Nat.shiftRight cse_0 (nat_lit 6);
    let cse_4 := Nat.mod cse_0 cse_2;
    let cse_5_2 := Nat.add (nat_lit 0) (Nat.mul b d₁);
    let cse_6_1 := Nat.mul cse_2_2;
    let cse_7_2 := Nat.add cse_4 (nat_lit 1);
    let cse_8_2 := Nat.pow (nat_lit 2) cse_4;
    let cse_9 := Nat.add (Nat.pow b (nat_lit 2)) (Nat.mul a c₂);
    let cse_10 := Nat.mul cse_9;
    let cse_11 := Nat.div (Nat.add (Nat.mul b c₁) (Nat.mul a d₂)) (nat_lit 2);
    let cse_12 := Nat.div (Nat.add (Nat.mul b c₂) (Nat.mul a d₁)) (nat_lit 2);
    let cse_13 := Nat.pow (nat_lit 2) cse_7_2;
    let cse_14 := Nat.mul cse_12;
    let cse_15 := Nat.mul cse_11;
    let cse_16 := Nat.shiftRight cse_3 cse_7_2;
    let cse_17 := Nat.add (Nat.pow (Nat.add (Nat.sub c₁ c₂) (Nat.sub c₂ c₁)) (nat_lit 2)) (Nat.mul b d₂);
    let cse_18 := Nat.mod cse_3 cse_13;
    let cse_19_1 := Nat.mul cse_18;
    let cse_20_1 := Nat.pow cse_18;
    let cse_21 := cse_20_1 (nat_lit 2);
    let cse_22 := Nat.mul (Nat.mul (nat_lit 2) cse_18);
    let cse_23_1 := Nat.mul cse_21;
    let cse_24 := Nat.mul (Nat.mul (nat_lit 3) cse_18);
    let cse_25 := Nat.mul (Nat.mul (Nat.mul (nat_lit 3) b) cse_21);
    let cse_26 := Nat.mod cse_16 cse_13;
    let cse_27 := Nat.add (cse_19_1 r_2.2.1) (Nat.mul r_2.1 cse_8_2);
    let cse_28 := Nat.add (nat_lit 0) (Nat.add (cse_10 cse_17) (cse_6_1 cse_5_2));
    let cse_29 := Nat.add (cse_19_1 r_2.2.2) (Nat.mul r_2.1 cse_26);
    let cse_30 := Nat.add (Nat.sub cse_26 cse_8_2) (Nat.sub cse_8_2 cse_26);
    let cse_31 := Nat.mul (Nat.pow cse_30 (nat_lit 2));
    let cse_32 := Nat.add (Nat.pow (Nat.add (Nat.sub cse_11 cse_12) (Nat.sub cse_12 cse_11)) (nat_lit 2)) (Nat.add (cse_10 cse_5_2) (cse_6_1 cse_17));
    let cse_33 := Nat.sub cse_32 cse_28;
    let cse_34 := Nat.mul (Nat.mul (nat_lit 2) cse_33);
    let cse_35 := Nat.add (Nat.add (nat_lit 0) (cse_25 cse_8_2)) (cse_31 (Nat.add (cse_24 c₂) (Nat.add (Nat.mul d₁ cse_8_2) (Nat.mul d₂ cse_26))));
    let cse_36 := Nat.add (Nat.add (cse_23_1 cse_2_2) (cse_22 (Nat.add (cse_15 cse_8_2) (cse_14 cse_26)))) (cse_31 cse_5_2);
    let cse_37 := Nat.add (Nat.add (cse_23_1 cse_9) (cse_22 (Nat.add (cse_15 cse_26) (cse_14 cse_8_2)))) (cse_31 cse_17);
    let cse_38 := Nat.add (Nat.add (Nat.mul a (cse_20_1 (nat_lit 3))) (cse_25 cse_26)) (cse_31 (Nat.add (cse_24 c₁) (Nat.add (Nat.mul d₁ cse_26) (Nat.mul d₂ cse_8_2))));
    let cse_39 := Nat.add cse_33 (Nat.sub cse_28 cse_32);
    let cse_40 := Nat.pow cse_39 m;
    let cse_41 := Nat.add (Nat.sub cse_38 cse_35) (Nat.sub cse_35 cse_38);
    let cse_42 := Nat.add (Nat.sub cse_37 cse_36) (Nat.sub cse_36 cse_37);
    let cse_43 := Nat.mul (Nat.pow cse_42 (nat_lit 2));
    let cse_44 := Nat.gcd cse_40 cse_41;
    @r cse_7
      (cse_0_1
        (fun (x : Nat) (rest : Nat → Nat → Nat) (L : Nat) ↦
          @r cse_7
            (fun (tape : Nat) ↦
              let cse_0 := Nat.pow (nat_lit 2) (Nat.mod tape cse_5);
              cse_5_1 (fun (i x : Nat) ↦ rest cse_0 (Nat.add i (nat_lit 1)))
                (cse_23
                  (fun (a b c₁ c₂ d₁ d₂ m : Nat) (r_3 : OAI.NumberTheory.Beal.Mordell.Check.Vec) (L U tape : Nat) ↦
                    let cse_0 := Nat.shiftRight tape (nat_lit 6);
                    let cse_1 := Nat.mod tape cse_2;
                    let cse_2_3 := Nat.mul (Nat.mul (nat_lit 3) b);
                    let cse_3 := Nat.add cse_1 (nat_lit 1);
                    let cse_4 := Nat.add (nat_lit 0) (Nat.mul a c₁);
                    let cse_5 := Nat.add (nat_lit 0) (Nat.mul b d₁);
                    let cse_6_2 := Nat.pow (nat_lit 2) cse_1;
                    let cse_7_3 := Nat.mul cse_4;
                    let cse_8_3 := Nat.mul (Nat.mul (Nat.pow L (nat_lit 2)) U);
                    let cse_9 := Nat.mul cse_5;
                    let cse_10 := Nat.pow (nat_lit 2) cse_3;
                    let cse_11 := Nat.add (Nat.pow b (nat_lit 2)) (Nat.mul a c₂);
                    let cse_12 := Nat.mul cse_11;
                    let cse_13 := Nat.div (Nat.add (Nat.mul b c₁) (Nat.mul a d₂)) (nat_lit 2);
                    let cse_14 := Nat.shiftRight cse_0 cse_3;
                    let cse_15 := Nat.div (Nat.add (Nat.mul b c₂) (Nat.mul a d₁)) (nat_lit 2);
                    let cse_16 := Nat.mul cse_15;
                    let cse_17 := Nat.mul cse_13;
                    let cse_18 := Nat.mod cse_0 cse_10;
                    let cse_19_2 := Nat.mul cse_18;
                    let cse_20_2 := Nat.pow cse_18;
                    let cse_21 := Nat.add (Nat.pow (Nat.add (Nat.sub c₁ c₂) (Nat.sub c₂ c₁)) (nat_lit 2)) (Nat.mul b d₂);
                    let cse_22 := cse_20_2 (nat_lit 2);
                    let cse_23 := Nat.mul (Nat.mul (nat_lit 2) cse_18);
                    let cse_24 := Nat.mul (Nat.mul (nat_lit 3) cse_18);
                    let cse_25 := Nat.mul cse_22;
                    let cse_26 := Nat.mul cse_21;
                    let cse_27 := Nat.mod cse_14 cse_10;
                    let cse_28 := Nat.mul (cse_2_3 cse_22);
                    let cse_29 := Nat.add (cse_19_2 r_3.2.1) (Nat.mul r_3.1 cse_6_2);
                    let cse_30 := Nat.add (cse_19_2 r_3.2.2) (Nat.mul r_3.1 cse_27);
                    let cse_31 := Nat.add (nat_lit 0) (Nat.add (cse_12 cse_21) (cse_7_3 cse_5));
                    let cse_32 := Nat.mul (Nat.add (cse_26 cse_27) (cse_9 cse_6_2));
                    let cse_33 := Nat.mul (Nat.add (cse_26 cse_6_2) (cse_9 cse_27));
                    let cse_34 := Nat.add (Nat.sub cse_27 cse_6_2) (Nat.sub cse_6_2 cse_27);
                    let cse_35 := Nat.mul (Nat.pow cse_34 (nat_lit 2));
                    let cse_36 := Nat.add (Nat.pow (Nat.add (Nat.sub cse_13 cse_15) (Nat.sub cse_15 cse_13)) (nat_lit 2)) (Nat.add (cse_12 cse_5) (cse_7_3 cse_21));
                    let cse_37 := Nat.sub cse_36 cse_31;
                    let cse_38 := Nat.mul (Nat.mul (nat_lit 2) cse_37);
                    let cse_39 := Nat.add (Nat.add (nat_lit 0) (cse_28 cse_6_2)) (cse_35 (Nat.add (cse_24 c₂) (Nat.add (Nat.mul d₁ cse_6_2) (Nat.mul d₂ cse_27))));
                    let cse_40 := Nat.add (Nat.add (cse_25 cse_4) (cse_23 (Nat.add (cse_17 cse_6_2) (cse_16 cse_27)))) (cse_35 cse_5);
                    let cse_41 := Nat.add (Nat.add (cse_25 cse_11) (cse_23 (Nat.add (cse_17 cse_27) (cse_16 cse_6_2)))) (cse_35 cse_21);
                    let cse_42 := Nat.add (Nat.add (Nat.mul a (cse_20_2 (nat_lit 3))) (cse_28 cse_27)) (cse_35 (Nat.add (cse_24 c₁) (Nat.add (Nat.mul d₁ cse_27) (Nat.mul d₂ cse_6_2))));
                    let cse_43 := Nat.add cse_37 (Nat.sub cse_31 cse_36);
                    let cse_44 := Nat.mod cse_43 (nat_lit 3);
                    let cse_45 := Nat.pow cse_43 m;
                    let cse_46 := Nat.gcd cse_45;
                    let cse_47 := Nat.mul (Nat.pow cse_45 (nat_lit 2));
                    let cse_48 := Nat.add (Nat.sub cse_42 cse_39) (Nat.sub cse_39 cse_42);
                    let cse_49 := Nat.pow cse_48 (nat_lit 2);
                    let cse_50 := Nat.add (Nat.sub cse_41 cse_40) (Nat.sub cse_40 cse_41);
                    let cse_51 := Nat.pow cse_50 (nat_lit 2);
                    let cse_52 := Nat.mul cse_51;
                    let cse_53 := cse_46 cse_48;
                    @r cse_7
                      (@r cse_7
                        (fun (tape : Nat) ↦
                          let cse_0 := Nat.shiftRight tape (nat_lit 6);
                          let cse_1 := Nat.mod tape cse_2;
                          let cse_2_4 := Nat.pow (nat_lit 2) cse_1;
                          let cse_3 := Nat.add cse_1 (nat_lit 1);
                          let cse_4_1 := Nat.pow (nat_lit 2) cse_3;
                          let cse_5_3 := Nat.shiftRight cse_0 cse_3;
                          let cse_6_3 := Nat.mod cse_0 cse_4_1;
                          let cse_7 := Nat.mul cse_6_3;
                          let cse_8_4 := Nat.pow cse_6_3;
                          let cse_9_2 := Nat.mul (cse_19_2 cse_6_3);
                          let cse_10 := cse_8_4 (nat_lit 2);
                          let cse_11_2 := Nat.mul (Nat.mul (nat_lit 2) cse_6_3);
                          let cse_12 := Nat.mul cse_10;
                          let cse_13 := Nat.mul (Nat.mul (nat_lit 3) cse_6_3);
                          let cse_14 := Nat.shiftRight cse_5_3 cse_3;
                          let cse_15 := Nat.mul (cse_2_3 cse_10);
                          let cse_16_1 := Nat.shiftRight cse_14 (nat_lit 6);
                          let cse_17_1 := Nat.mod cse_5_3 cse_4_1;
                          let cse_18_1 := Nat.mod cse_14 cse_2;
                          let cse_19_3 := Nat.pow (nat_lit 2) cse_18_1;
                          let cse_20 := Nat.add cse_18_1 (nat_lit 1);
                          let cse_21_1 := Nat.add (cse_7 cse_6_2) (cse_19_2 cse_2_4);
                          let cse_22 := Nat.pow (nat_lit 2) cse_20;
                          let cse_23 := Nat.add (cse_7 r_3.2.1) (Nat.mul r_3.1 cse_2_4);
                          let cse_24 := Nat.mul (Nat.add (cse_26 cse_17_1) (cse_9 cse_2_4));
                          let cse_25 := Nat.mul (Nat.add (cse_26 cse_2_4) (cse_9 cse_17_1));
                          let cse_26_1 := Nat.add (cse_7 cse_27) (cse_19_2 cse_17_1);
                          let cse_27_1 := Nat.add (cse_7 r_3.2.2) (Nat.mul r_3.1 cse_17_1);
                          let cse_28 := Nat.shiftRight cse_16_1 cse_20;
                          let cse_29 := Nat.mod cse_16_1 cse_22;
                          let cse_30 := Nat.pow cse_29;
                          let cse_31 := Nat.mul cse_29;
                          let cse_32_1 := cse_30 (nat_lit 2);
                          let cse_33_1 := Nat.mul (Nat.mul (nat_lit 3) cse_29);
                          let cse_34 := Nat.mul cse_32_1;
                          let cse_35 := Nat.mul (Nat.mul (nat_lit 2) cse_29);
                          let cse_36 := Nat.mul (cse_31 cse_18);
                          let cse_37 := Nat.mul (cse_2_3 cse_32_1);
                          let cse_38_1 := Nat.add (Nat.sub cse_17_1 cse_2_4) (Nat.sub cse_2_4 cse_17_1);
                          let cse_39 := Nat.mul (Nat.pow cse_38_1 (nat_lit 2));
                          let cse_40 := Nat.mul (cse_7 cse_29);
                          let cse_41 := Nat.mod cse_28 cse_22;
                          let cse_42 := Nat.add (cse_19_2 cse_19_3) (cse_31 cse_6_2);
                          let cse_43 := Nat.add (cse_31 r_3.2.1) (Nat.mul r_3.1 cse_19_3);
                          let cse_44_1 := Nat.add (cse_31 cse_2_4) (cse_7 cse_19_3);
                          let cse_45_1 := Nat.mul (Nat.add (cse_26 cse_19_3) (cse_9 cse_41));
                          let cse_46_1 := Nat.mul (Nat.add (cse_26 cse_41) (cse_9 cse_19_3));
                          let cse_47_1 := Nat.mul (Nat.add (Nat.add (cse_9_2 cse_11) (Nat.add (cse_17 cse_26_1) (cse_16 cse_21_1))) (Nat.add (cse_32 cse_17_1) (cse_33 cse_2_4)));
                          let cse_48 := Nat.mul (Nat.add (Nat.add (cse_9_2 cse_4) (Nat.add (cse_17 cse_21_1) (cse_16 cse_26_1))) (Nat.add (cse_32 cse_2_4) (cse_33 cse_17_1)));
                          let cse_49 := Nat.add (cse_19_2 cse_41) (cse_31 cse_27);
                          let cse_50 := Nat.add (cse_31 r_3.2.2) (Nat.mul r_3.1 cse_41);
                          let cse_51 := Nat.add (Nat.add (cse_12 cse_4) (cse_11_2 (Nat.add (cse_17 cse_2_4) (cse_16 cse_17_1)))) (cse_39 cse_5);
                          let cse_52 := Nat.add (Nat.add (cse_12 cse_11) (cse_11_2 (Nat.add (cse_17 cse_17_1) (cse_16 cse_2_4)))) (cse_39 cse_21);
                          let cse_53 := Nat.add (Nat.add (nat_lit 0) (cse_15 cse_2_4)) (cse_39 (Nat.add (cse_13 c₂) (Nat.add (Nat.mul d₁ cse_2_4) (Nat.mul d₂ cse_17_1))));
                          let cse_54 := Nat.add (cse_31 cse_17_1) (cse_7 cse_41);
                          let cse_55 := Nat.add (Nat.add (Nat.mul a (cse_8_4 (nat_lit 3))) (cse_15 cse_17_1)) (cse_39 (Nat.add (cse_13 c₁) (Nat.add (Nat.mul d₁ cse_17_1) (Nat.mul d₂ cse_2_4))));
                          let cse_56 := Nat.add (Nat.sub cse_41 cse_19_3) (Nat.sub cse_19_3 cse_41);
                          let cse_57 := Nat.mul (Nat.pow cse_56 (nat_lit 2));
                          let cse_58 := Nat.add (Nat.add (cse_34 cse_4) (cse_35 (Nat.add (cse_17 cse_19_3) (cse_16 cse_41)))) (cse_57 cse_5);
                          let cse_59 := Nat.add (Nat.add (cse_34 cse_11) (cse_35 (Nat.add (cse_17 cse_41) (cse_16 cse_19_3)))) (cse_57 cse_21);
                          let cse_60 := Nat.add (Nat.add (nat_lit 0) (cse_37 cse_19_3)) (cse_57 (Nat.add (cse_33_1 c₂) (Nat.add (Nat.mul d₁ cse_19_3) (Nat.mul d₂ cse_41))));
                          let cse_61 := Nat.add (Nat.add (cse_36 cse_4) (Nat.add (cse_17 cse_42) (cse_16 cse_49))) (Nat.add (cse_46_1 cse_6_2) (cse_45_1 cse_27));
                          let cse_62 := Nat.add (Nat.add (cse_36 cse_11) (Nat.add (cse_17 cse_49) (cse_16 cse_42))) (Nat.add (cse_46_1 cse_27) (cse_45_1 cse_6_2));
                          let cse_63 := Nat.add (Nat.add (cse_40 cse_4) (Nat.add (cse_17 cse_44_1) (cse_16 cse_54))) (Nat.add (cse_24 cse_19_3) (cse_25 cse_41));
                          let cse_64 := Nat.add (Nat.add (cse_40 cse_11) (Nat.add (cse_17 cse_54) (cse_16 cse_44_1))) (Nat.add (cse_24 cse_41) (cse_25 cse_19_3));
                          let cse_65 := Nat.add (Nat.sub cse_52 cse_51) (Nat.sub cse_51 cse_52);
                          let cse_66 := Nat.pow cse_65 (nat_lit 2);
                          let cse_67 := Nat.mul cse_66;
                          let cse_68 := Nat.add (Nat.add (Nat.mul a (cse_30 (nat_lit 3))) (cse_37 cse_41)) (cse_57 (Nat.add (cse_33_1 c₁) (Nat.add (Nat.mul d₁ cse_41) (Nat.mul d₂ cse_19_3))));
                          let cse_69 := Nat.add (Nat.sub cse_55 cse_53) (Nat.sub cse_53 cse_55);
                          let cse_70 := cse_46 cse_69;
                          let cse_71 := Nat.pow cse_69 (nat_lit 2);
                          let cse_72 := Nat.mul (Nat.add (cse_47_1 cse_64) (cse_48 cse_63));
                          let cse_73 := Nat.mul (Nat.add (cse_47_1 cse_63) (cse_48 cse_64));
                          let cse_74 := Nat.add (Nat.sub cse_59 cse_58) (Nat.sub cse_58 cse_59);
                          let cse_75 := Nat.pow cse_74 (nat_lit 2);
                          let cse_76 := Nat.mul cse_75;
                          let cse_77 := Nat.add (Nat.sub cse_68 cse_60) (Nat.sub cse_60 cse_68);
                          let cse_78 := cse_46 cse_77;
                          let cse_79 := Nat.pow cse_77 (nat_lit 2);
                          cse_6 cse_19 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.xor (Nat.gcd cse_6_3 cse_38_1) (nat_lit 1)) (Nat.sub (nat_lit 1) (Nat.xor cse_69 cse_45))) (Nat.sub (Nat.add (Nat.mul (nat_lit 2) (Nat.add (cse_8_3 cse_71) (cse_47 (Nat.sub (Nat.add (cse_67 cse_52) (cse_38 cse_71)) (Nat.add (cse_67 cse_51) (nat_lit 0)))))) (nat_lit 1)) (Nat.mul (Nat.pow (Nat.mul (Nat.div cse_70 (Nat.gcd cse_70 (Nat.mul (nat_lit 3) (Nat.pow (Nat.mul (cse_1_1 (cse_7_1 (Nat.mod (Nat.add (Nat.sub cse_23 cse_27_1) (Nat.sub cse_27_1 cse_23)) (nat_lit 3))) cse_8 cse_44) cse_65) m)))) L) (nat_lit 2)) cse_66))) (Nat.add (Nat.add (Nat.xor (Nat.gcd cse_29 cse_56) (nat_lit 1)) (Nat.sub (nat_lit 1) (Nat.xor cse_77 cse_45))) (Nat.sub (Nat.add (Nat.mul (nat_lit 2) (Nat.add (cse_8_3 cse_79) (cse_47 (Nat.sub (Nat.add (cse_76 cse_59) (cse_38 cse_79)) (Nat.add (cse_76 cse_58) (nat_lit 0)))))) (nat_lit 1)) (Nat.mul (Nat.pow (Nat.mul (Nat.div cse_78 (Nat.gcd cse_78 (Nat.mul (nat_lit 3) (Nat.pow (Nat.mul (cse_1_1 (cse_7_1 (Nat.mod (Nat.add (Nat.sub cse_43 cse_50) (Nat.sub cse_50 cse_43)) (nat_lit 3))) cse_8 cse_44) cse_74) m)))) L) (nat_lit 2)) cse_75)))) (Nat.sub (Nat.add (cse_72 cse_62) (cse_73 cse_61)) (Nat.add (cse_72 cse_61) (cse_73 cse_62)))) (Nat.shiftRight cse_28 cse_20))
                        cse_20 (Nat.sub (Nat.add cse_36 (nat_lit 1)) cse_31))
                      cse_19 (Nat.add (Nat.add (Nat.xor (Nat.gcd cse_18 cse_34) (nat_lit 1)) (Nat.sub (nat_lit 1) (Nat.xor cse_48 cse_45))) (Nat.sub (Nat.add (Nat.mul (nat_lit 2) (Nat.add (cse_8_3 cse_49) (cse_47 (Nat.sub (Nat.add (cse_52 cse_41) (cse_38 cse_49)) (Nat.add (cse_52 cse_40) (nat_lit 0)))))) (nat_lit 1)) (Nat.mul (Nat.pow (Nat.mul (Nat.div cse_53 (Nat.gcd cse_53 (Nat.mul (nat_lit 3) (Nat.pow (Nat.mul (cse_1_1 (cse_7_1 (Nat.mod (Nat.add (Nat.sub cse_29 cse_30) (Nat.sub cse_30 cse_29)) (nat_lit 3))) cse_8 cse_44) cse_50) m)))) L) (nat_lit 2)) cse_51))) (Nat.shiftRight cse_14 cse_3))
                  a b c₁ c₂ d₁ d₂ m r_2 L cse_0 (Nat.shiftRight tape (nat_lit 7))))
            cse_20 (Nat.sub (Nat.add L (nat_lit 1)) (Nat.pow (nat_lit 2) (nat_lit 64))))
        (nat_lit 16) cse_1)
      cse_19 (Nat.add (Nat.add (Nat.xor (Nat.gcd cse_18 cse_30) (nat_lit 1)) (Nat.sub (nat_lit 1) (Nat.xor cse_41 cse_40))) (Nat.sub (Nat.add (Nat.mul (Nat.sub (Nat.add (cse_43 cse_37) (cse_34 (Nat.pow cse_41 (nat_lit 2)))) (Nat.add (cse_43 cse_36) (nat_lit 0))) (Nat.add (Nat.pow cse_1 (nat_lit 3)) (cse_34 (Nat.pow cse_40 (nat_lit 2))))) (nat_lit 1)) (Nat.pow (Nat.mul cse_39 (Nat.pow (Nat.div cse_44 (Nat.gcd cse_44 (Nat.mul (nat_lit 3) (Nat.pow (Nat.mul (cse_1_1 (cse_7_1 (Nat.mod (Nat.add (Nat.sub cse_27 cse_29) (Nat.sub cse_29 cse_27)) (nat_lit 3))) cse_8 (Nat.mod cse_39 (nat_lit 3))) cse_42) m)))) (nat_lit 2))) (nat_lit 3)))) (Nat.shiftRight cse_16 cse_7_2);
let cse_15 :=
  cse_21 fun (a b c₁ c₂ d₁ d₂ m : Nat) ↦
    let cse_0 := Nat.add (nat_lit 0) d₂;
    let cse_1 := Nat.add (nat_lit 0) (Nat.mul b d₁);
    let cse_2 := Nat.add (nat_lit 0) (Nat.mul a c₁);
    let cse_3 := Nat.add (Nat.mul (nat_lit 3) b) d₁;
    let cse_4 := Nat.mul cse_2;
    let cse_5 := Nat.add (Nat.add a (Nat.mul (nat_lit 3) c₁));
    let cse_6 := Nat.add (Nat.add (nat_lit 0) (Nat.mul (nat_lit 3) c₂));
    let cse_7_2 := Nat.add (Nat.pow b (nat_lit 2)) (Nat.mul a c₂);
    let cse_8 := Nat.mul cse_7_2;
    let cse_9 := cse_14_1 a b c₁ c₂ d₁ d₂ m;
    let cse_10 := Nat.div (Nat.add (Nat.mul b c₁) (Nat.mul a d₂)) (nat_lit 2);
    let cse_11 := cse_6 cse_0;
    let cse_12 := Nat.mod (Nat.add (Nat.sub d₁ d₂) (Nat.sub d₂ d₁)) (nat_lit 9);
    let cse_13_2 := Nat.mod (Nat.add (Nat.sub a (nat_lit 0)) (Nat.sub (nat_lit 0) a)) (nat_lit 9);
    let cse_14_2 := cse_5 cse_0;
    let cse_15_1 := Nat.div (Nat.add (Nat.mul b c₂) (Nat.mul a d₁)) (nat_lit 2);
    let cse_16_1 := cse_5 cse_3;
    let cse_17 := Nat.mul (nat_lit 2) cse_10;
    let cse_18_1 := cse_6 cse_3;
    let cse_19 := Nat.mul (nat_lit 2) cse_15_1;
    let cse_20_1 := Nat.add (Nat.add cse_2 cse_1);
    let cse_21 := Nat.add (Nat.pow (Nat.add (Nat.sub c₁ c₂) (Nat.sub c₂ c₁)) (nat_lit 2)) (Nat.mul b d₂);
    let cse_22 := Nat.add (Nat.add cse_7_2 cse_21);
    let cse_23 := cse_20_1 cse_19;
    let cse_24 := cse_20_1 cse_17;
    let cse_25 := cse_22 cse_19;
    let cse_26 := cse_22 cse_17;
    let cse_27 := Nat.add (nat_lit 0) (Nat.add (cse_8 cse_21) (cse_4 cse_1));
    let cse_28 := Nat.mod (Nat.add (Nat.sub cse_14_2 cse_18_1) (Nat.sub cse_18_1 cse_14_2)) (nat_lit 9);
    let cse_29 := Nat.mod (Nat.add (Nat.sub cse_16_1 cse_11) (Nat.sub cse_11 cse_16_1)) (nat_lit 9);
    let cse_30 := Nat.add (Nat.pow (Nat.add (Nat.sub cse_10 cse_15_1) (Nat.sub cse_15_1 cse_10)) (nat_lit 2)) (Nat.add (cse_8 cse_1) (cse_4 cse_21));
    let cse_31 := Nat.add (Nat.sub cse_30 cse_27) (Nat.sub cse_27 cse_30);
    let cse_32 := Nat.mod (Nat.pow cse_31 m) (nat_lit 9);
    let cse_33 := Nat.mul (Nat.xor cse_12 cse_32) (Nat.xor (Nat.add cse_12 cse_32) (nat_lit 9));
    let cse_34 := Nat.mul (Nat.xor cse_13_2 cse_32) (Nat.xor (Nat.add cse_13_2 cse_32) (nat_lit 9));
    let cse_35 := Nat.mul (Nat.xor cse_29 cse_32) (Nat.xor (Nat.add cse_29 cse_32) (nat_lit 9));
    let cse_36 := Nat.mul (Nat.xor cse_28 cse_32) (Nat.xor (Nat.add cse_28 cse_32) (nat_lit 9));
    @r cse_7 (fun (tape : Nat) ↦ cse_5_1 (fun (i x : Nat) ↦ cse_5_1 (fun (i x : Nat) ↦ cse_5_1 (fun (i x : Nat) ↦ @r cse_7 (cse_9 cse_15) cse_20 (Nat.add cse_36 (Nat.sub (nat_lit 1) (Nat.mod (Nat.add (Nat.sub cse_25 cse_24) (Nat.sub cse_24 cse_25)) (nat_lit 3)))) (Nat.add i (nat_lit 1))) (@r cse_7 (cse_9 cse_14) cse_20 (Nat.add cse_35 (Nat.sub (nat_lit 1) (Nat.mod (Nat.add (Nat.sub cse_26 cse_23) (Nat.sub cse_23 cse_26)) (nat_lit 3)))) (Nat.add i (nat_lit 1)))) (@r cse_7 (cse_9 cse_16) cse_20 (Nat.add cse_33 (Nat.sub (nat_lit 1) (Nat.mod (Nat.add (Nat.sub cse_21 cse_1) (Nat.sub cse_1 cse_21)) (nat_lit 3)))) (Nat.add i (nat_lit 1)))) (@r cse_7 (cse_9 cse_13) cse_20 (Nat.add cse_34 (Nat.sub (nat_lit 1) (Nat.mod (Nat.add (Nat.sub cse_7_2 cse_2) (Nat.sub cse_2 cse_7_2)) (nat_lit 3)))) tape)) (fun (x : Nat) (x_1 : Nat → Nat) ↦ @r cse_7 (cse_9 cse_18) cse_20 (Nat.mul cse_34 (Nat.mul cse_33 (Nat.mul cse_35 cse_36)))) (Nat.mod cse_31 (nat_lit 3));
@r cse_7
  (cse_6
    (fun (i : Nat) (rest : Nat → Nat) (tape : Nat) ↦
      let cse_0 := Nat.mod tape cse_1;
      let cse_1_2 := Nat.shiftRight tape (nat_lit 20);
      let cse_2 := Nat.mod cse_1_2 cse_1;
      let cse_3 := Nat.add (nat_lit 524288) (Nat.add i (nat_lit 1));
      let cse_4_1 := Nat.add cse_2;
      let cse_5 := cse_11_1 cse_3;
      let cse_6_1 := Nat.mul (nat_lit 3750000000) cse_3;
      let cse_7_2 := cse_4_1 (nat_lit 0);
      let cse_8 := Nat.mul cse_5;
      let cse_9_2 := OAI.NumberTheory.Beal.Mordell.Check.Z.mk cse_7_2;
      let cse_10_2 := Nat.sub cse_7_2;
      let cse_11_2 := cse_8 (nat_lit 524288);
      let cse_12_1 := Nat.add l cse_6_1;
      let cse_13 := Nat.add (Nat.add r_1 cse_6_1);
      let cse_14 := Nat.add cse_12_1;
      let cse_15_1 := OAI.NumberTheory.Beal.Mordell.Check.Z.mk (Nat.add cse_7_2 (nat_lit 0));
      let cse_16 := cse_4 (OAI.NumberTheory.Beal.Mordell.Check.Z.mk (Nat.add cse_0 (nat_lit 0)) cse_10) (fun (x : Nat) (x_1 : OAI.NumberTheory.Beal.Mordell.Check.Z) ↦ OAI.NumberTheory.Beal.Mordell.Check.Z.mk cse_0 (nat_lit 524288)) cse_5;
      let cse_17_1 := cse_16.1;
      let cse_18 := cse_16.2;
      let cse_19_1 := cse_4 (cse_9_2 cse_10) (fun (x : Nat) (x_1 : OAI.NumberTheory.Beal.Mordell.Check.Z) ↦ OAI.NumberTheory.Beal.Mordell.Check.Z.mk cse_2 (nat_lit 524288)) cse_5;
      let cse_20_1 := cse_19_1.2;
      let cse_21 := cse_19_1.1;
      cse_5_1 (fun (i x : Nat) ↦ rest (Nat.add i (nat_lit 1)))
        (@r cse_7
          (cse_6
            (fun (i : Nat) (rest : Nat → Nat) (tape : Nat) ↦
              let cse_0 := Nat.mod tape cse_1;
              let cse_1_3 := Nat.shiftRight tape (nat_lit 20);
              let cse_2 := Nat.mod cse_1_3 cse_1;
              let cse_3 := Nat.add (nat_lit 524288) (Nat.add i (nat_lit 1));
              let cse_4_2 := Nat.add cse_2;
              let cse_5_2 := cse_10_2 cse_3;
              let cse_6_2 := Nat.mul cse_5_2;
              let cse_7_3 := cse_4_2 (nat_lit 0);
              let cse_8_2 := Nat.mul (nat_lit 2) cse_5_2;
              let cse_9_3 := Nat.pow cse_5_2 (nat_lit 2);
              let cse_10 := Nat.add cse_9_3;
              let cse_11_3 := Nat.mul cse_8_2;
              let cse_12 := Nat.add (nat_lit 0) (cse_8 cse_7_3);
              let cse_13_2 := Nat.add (nat_lit 0) (cse_10 cse_11_2);
              let cse_14_2 := Nat.mul (Nat.mul (nat_lit 4) cse_12);
              let cse_15_2 := Nat.add (cse_6_2 cse_7_3) cse_11_2;
              let cse_16 := Nat.sub cse_15_2;
              let cse_17_2 := cse_1_1 (Nat.sub (nat_lit 148676) (Nat.sub (nat_lit 148676) (Nat.mul (nat_lit 816) cse_9_3))) cse_9 cse_5;
              let cse_18 := cse_4 (cse_15_1 (Nat.add cse_3 (nat_lit 1))) (fun (x : Nat) (x_1 : OAI.NumberTheory.Beal.Mordell.Check.Z) ↦ cse_9_2 cse_3) cse_5;
              let cse_19_2 := Nat.add (Nat.add cse_17_2 (nat_lit 1));
              let cse_20_2 := Nat.mul (nat_lit 150000000) cse_18.2;
              let cse_21 := cse_13_1 (Nat.mul (nat_lit 150000000) cse_18.1);
              let cse_22 := cse_14 cse_20_2;
              let cse_23 := Nat.add (cse_13 cse_20_2);
              let cse_24 := Nat.add cse_21;
              let cse_25 := cse_4 (OAI.NumberTheory.Beal.Mordell.Check.Z.mk cse_0 (nat_lit 524288)) (fun (x : Nat) (x_1 : OAI.NumberTheory.Beal.Mordell.Check.Z) ↦ OAI.NumberTheory.Beal.Mordell.Check.Z.mk (Nat.add (nat_lit 222) (Nat.add (nat_lit 0) (cse_8 cse_0))) cse_13_2) cse_5;
              let cse_26 := cse_25.1;
              let cse_27 := cse_25.2;
              let cse_28 := cse_4 (OAI.NumberTheory.Beal.Mordell.Check.Z.mk cse_2 (nat_lit 524288)) (fun (x : Nat) (x_1 : OAI.NumberTheory.Beal.Mordell.Check.Z) ↦ OAI.NumberTheory.Beal.Mordell.Check.Z.mk (Nat.add (nat_lit 222) (Nat.add (nat_lit 0) (cse_8 cse_2))) cse_13_2) cse_5;
              let cse_29 := cse_28.1;
              let cse_30 := cse_28.2;
              let cse_31 := Nat.add (cse_11_3 cse_12) (cse_8 cse_15_2);
              cse_5_1 (fun (i x : Nat) ↦ rest (Nat.add i (nat_lit 1)))
                (@r cse_7
                  (cse_6
                    (fun (i : Nat) (rest : Nat → Nat) (tape : Nat) ↦
                      let cse_0 := Nat.shiftRight tape (nat_lit 20);
                      let cse_1_4 := Nat.mod tape cse_1;
                      let cse_2 := Nat.mod cse_0 cse_1;
                      let cse_3 := Nat.add (nat_lit 524288) (Nat.add i (nat_lit 1));
                      let cse_4_3 := Nat.add (nat_lit 0) (cse_6_2 cse_1_4);
                      let cse_5_3 := Nat.add cse_2;
                      let cse_6_3 := cse_10 (cse_8 cse_3);
                      let cse_7_4 := Nat.add (cse_6_2 cse_3);
                      let cse_8_3 := Nat.add (nat_lit 0) (cse_6_2 cse_2);
                      let cse_9 := Nat.add (cse_11_3 cse_6_3);
                      let cse_10 := Nat.mul (Nat.mul (nat_lit 4) cse_6_3);
                      let cse_11_4 := cse_7_4 (cse_8 cse_1_4);
                      let cse_12_2 := cse_7_4 (cse_8 cse_2);
                      let cse_13 := Nat.add (Nat.pow (Nat.add (Nat.sub cse_7_3 cse_3) (Nat.sub cse_3 cse_7_3)) (nat_lit 2)) (cse_6_2 (nat_lit 524288));
                      let cse_14 := cse_14_2 cse_13;
                      let cse_15_3 := cse_4 (OAI.NumberTheory.Beal.Mordell.Check.Z.mk cse_7_3 cse_3) (fun (x : Nat) (x_1 : OAI.NumberTheory.Beal.Mordell.Check.Z) ↦ OAI.NumberTheory.Beal.Mordell.Check.Z.mk (Nat.add (nat_lit 222) cse_12) (Nat.add (nat_lit 0) cse_6_3)) cse_5;
                      let cse_16_1 := Nat.mul (nat_lit 300000) cse_15_3.2;
                      let cse_17_3 := cse_24 (Nat.mul (nat_lit 300000) cse_15_3.1);
                      let cse_18 := Nat.add (cse_10 cse_13);
                      let cse_19_3 := Nat.add (cse_5_1 (fun (x x_1 : Nat) ↦ Nat.sub (cse_19_2 (Nat.add (Nat.pow (Nat.add (cse_16 cse_11_4) (Nat.sub cse_11_4 cse_15_2)) (nat_lit 2)) (Nat.add (cse_10 cse_4_3) cse_14))) (Nat.add (nat_lit 0) (Nat.add (nat_lit 0) (cse_18 (cse_14_2 cse_4_3))))) (Nat.sub (Nat.add (cse_9 (cse_8 cse_11_4)) (nat_lit 1)) cse_31)) (nat_lit 0);
                      let cse_20_3 := Nat.add (cse_5_1 (fun (x x_1 : Nat) ↦ Nat.sub (cse_19_2 (Nat.add (Nat.pow (Nat.add (cse_16 cse_12_2) (Nat.sub cse_12_2 cse_15_2)) (nat_lit 2)) (Nat.add (cse_10 cse_8_3) cse_14))) (Nat.add (nat_lit 0) (Nat.add (nat_lit 0) (cse_18 (cse_14_2 cse_8_3))))) (Nat.sub (Nat.add (cse_9 (cse_8 cse_12_2)) (nat_lit 1)) cse_31)) (nat_lit 0);
                      cse_5_1 (fun (i x : Nat) ↦ rest (Nat.add i (nat_lit 1)))
                        (@r cse_7
                          (cse_6
                            (fun (i : Nat) (rest : Nat → Nat) (tape : Nat) ↦
                              cse_5_1 (fun (i x : Nat) ↦ rest (Nat.add i (nat_lit 1)))
                                (@OAI.NumberTheory.Beal.Mordell.Check.hold (Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
                                  (fun (a b c₁ c₂ d₁ d₂ : Nat) ↦
                                    let cse_0 := Nat.add (nat_lit 0) (Nat.mul b d₁);
                                    let cse_1 := Nat.add (nat_lit 0) (Nat.mul a c₁);
                                    let cse_2 := Nat.mul cse_1;
                                    let cse_3 := Nat.add (Nat.pow b (nat_lit 2)) (Nat.mul a c₂);
                                    let cse_4 := Nat.add (Nat.mul b c₁) (Nat.mul a d₂);
                                    let cse_5 := Nat.add (Nat.mul b c₂) (Nat.mul a d₁);
                                    let cse_6 := cse_15 a b c₁ c₂ d₁ d₂;
                                    let cse_7_5 := Nat.mul cse_3;
                                    let cse_8 := Nat.div cse_5 (nat_lit 2);
                                    let cse_9 := Nat.div cse_4 (nat_lit 2);
                                    let cse_10 := Nat.add (Nat.pow (Nat.add (Nat.sub c₁ c₂) (Nat.sub c₂ c₁)) (nat_lit 2)) (Nat.mul b d₂);
                                    let cse_11 := Nat.add (Nat.sub cse_3 cse_1) (Nat.sub cse_1 cse_3);
                                    let cse_12 := Nat.add (nat_lit 0) (Nat.add (cse_7_5 cse_10) (cse_2 cse_0));
                                    let cse_13 := Nat.add (Nat.sub cse_9 cse_8) (Nat.sub cse_8 cse_9);
                                    let cse_14 := Nat.add (Nat.pow cse_13 (nat_lit 2)) (Nat.add (cse_7_5 cse_0) (cse_2 cse_10));
                                    let cse_15 := Nat.add (Nat.sub cse_14 cse_12) (Nat.sub cse_12 cse_14);
                                    @r cse_7
                                      (@r cse_7
                                        (cse_0_1
                                          (fun (x : Nat) (rest : Nat → Nat → Nat) (m : Nat) ↦
                                            let cse_0 := Nat.add m (nat_lit 1);
                                            @r cse_7 (fun (tape : Nat) ↦ cse_5_1 (fun (i x : Nat) ↦ rest cse_0 (Nat.add i (nat_lit 1))) (cse_6 m tape)) (fun (x : Nat) (x_1 : Nat → Nat) ↦ cse_6 m) (Nat.sub (Nat.pow cse_15 (Nat.add (Nat.mul (nat_lit 2) cse_0) (nat_lit 1))) (Nat.pow (nat_lit 2) (nat_lit 167))))
                                          (nat_lit 100) (nat_lit 5))
                                        cse_20 (Nat.add (Nat.add (Nat.add (Nat.sub (nat_lit 2) cse_15) (Nat.sub (Nat.mul (nat_lit 3) (Nat.pow cse_11 (nat_lit 2))) (Nat.mul (nat_lit 4) cse_15))) (Nat.sub (Nat.mul (nat_lit 27) (Nat.pow a (nat_lit 4))) (Nat.mul (nat_lit 256) cse_15))) (Nat.xor (Nat.gcd (Nat.gcd cse_11 cse_13) (Nat.add (Nat.sub cse_10 cse_0) (Nat.sub cse_0 cse_10))) (nat_lit 1))))
                                      cse_20 (Nat.mod (Nat.add cse_4 cse_5) (nat_lit 2)))
                                  cse_5 cse_5_2 cse_7_3 cse_3 (cse_5_3 (nat_lit 0)) (Nat.add (nat_lit 524288) (Nat.add i (nat_lit 1))) tape))
                            (Nat.sub (Nat.add (cse_5_3 (nat_lit 524288)) (nat_lit 0)) (Nat.add (Nat.add (nat_lit 524288) cse_1_4) (nat_lit 1))))
                          cse_19 (Nat.add (Nat.mul (Nat.sub (Nat.add cse_19_3 (nat_lit 1)) cse_11) (Nat.sub (Nat.add (Nat.add (Nat.mul (nat_lit 1) cse_19_3) (nat_lit 1)) cse_17_3) (Nat.add (Nat.add cse_17 (nat_lit 0)) (Nat.add cse_22 cse_16_1)))) (Nat.mul (Nat.sub (Nat.add (Nat.add (Nat.mul (nat_lit 2) cse_17_2) (nat_lit 1)) cse_11) (Nat.add (nat_lit 0) cse_20_3)) (Nat.sub (Nat.add (cse_23 cse_16_1) cse_17) (Nat.add cse_17_3 (Nat.mul (nat_lit 1) cse_20_3))))) (Nat.shiftRight cse_0 (nat_lit 20))))
                    (Nat.sub (Nat.add (cse_4_2 (nat_lit 524288)) (nat_lit 0)) (Nat.add (Nat.add (nat_lit 524288) cse_0) (nat_lit 1))))
                  cse_19 (Nat.add (Nat.mul (Nat.sub (Nat.add cse_26 (nat_lit 1)) cse_27) (Nat.sub (Nat.add (Nat.add (Nat.mul (nat_lit 300000) cse_26) (nat_lit 300000)) cse_21) (Nat.add (Nat.add (Nat.mul (nat_lit 300000) cse_27) (nat_lit 0)) cse_22))) (Nat.mul (Nat.sub (Nat.add (cse_1_1 cse_8_2 (fun (x x_1 : Nat) ↦ nat_lit 445) cse_5) cse_30) (Nat.add (nat_lit 0) cse_29)) (Nat.sub (cse_23 (Nat.mul (nat_lit 300000) cse_30)) (cse_24 (Nat.mul (nat_lit 300000) cse_29))))) (Nat.shiftRight cse_1_3 (nat_lit 20))))
            (Nat.sub (Nat.add (cse_4_1 (nat_lit 524288)) (nat_lit 0)) (Nat.add (Nat.add (nat_lit 524288) cse_0) (nat_lit 1))))
          cse_19 (Nat.add (Nat.mul (Nat.sub (Nat.add cse_17_1 (nat_lit 1)) cse_18) (Nat.sub (Nat.add (Nat.add (Nat.mul (nat_lit 150000000) cse_17_1) (nat_lit 150000000)) cse_12) (Nat.add (Nat.add (Nat.mul (nat_lit 150000000) cse_18) (nat_lit 0)) cse_12_1))) (Nat.mul (Nat.sub (Nat.add (cse_1_1 (nat_lit 14) (fun (x x_1 : Nat) ↦ cse_5) cse_5) cse_20_1) (Nat.add (nat_lit 0) cse_21)) (Nat.sub (cse_13 (Nat.mul (nat_lit 150000000) cse_20_1)) (cse_13_1 (Nat.mul (nat_lit 150000000) cse_21))))) (Nat.shiftRight cse_1_2 (nat_lit 20))))
    (Nat.sub (Nat.add (cse_9_1 (nat_lit 524288)) (nat_lit 0)) (Nat.add (Nat.add (nat_lit 524288) cse_3) (nat_lit 1))))
  cse_19 (Nat.add (Nat.mul (Nat.sub (Nat.add cse_3 (nat_lit 1)) (nat_lit 524288)) (Nat.sub (Nat.add (Nat.add (Nat.mul (nat_lit 3750000000) cse_3) (nat_lit 3750000000)) (nat_lit 0)) (Nat.add (Nat.add cse_0 (nat_lit 0)) l))) (Nat.mul (Nat.sub (Nat.add (nat_lit 25) (nat_lit 524288)) (Nat.add (nat_lit 0) cse_8_1)) (Nat.sub (Nat.add r_1 cse_0) (Nat.add (nat_lit 0) (Nat.mul (nat_lit 3750000000) cse_8_1))))) (Nat.shiftRight cse_2_1 (nat_lit 20)))

def fast := quick (@Nat.rec)

end OAI.NumberTheory.Beal.Mordell.Check
end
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

/-- PNT estimates. Endpoint-flexible convention in `mertens`: `s` the primes
in [x,y] on log scale, possibly omitting either or both endpoints. -/
structure Result : Prop where
  theta : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    |(∑ p ∈ primes x, log p.val) - exp x| ≤ exp (x - c * √x)
  mertens : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∀ y : ℝ, x ≤ y → ∀ s : Finset Nat.Primes,
      (∀ p : Nat.Primes, x < log p.val → log p.val < y → p ∈ s) →
      (∀ p ∈ s, x ≤ log p.val ∧ log p.val ≤ y) →
      |(∑ p ∈ s, log p.val / p.val) - (y - x)| ≤ exp (-c * √x)
  exists_prime : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∃ p : Nat.Primes, x < log p.val ∧ log p.val < x + exp (-c * √x)

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Denominators
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win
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

/-- Denominator primes. -/
def denominators (I D : Band) : Finset Nat.Primes :=
  PrimeEstimate.primes (log (D.lo / I.lo)) \ PrimeEstimate.primes (log (D.hi / I.hi))

/-- Sum of logs of denominator primes. -/
def denLog (I D : Band) : ℝ :=
  ∑ p ∈ denominators I D, log p.val

variable {I D : Band} {p : Nat.Primes}

variable (h : PrimeEstimate.Result)
include h

omit h in
/-- A band of logarithmic length `g`, starting at `exp t`. -/
def logBand {g : ℝ} (hg : 0 < g) (t : ℝ) : Band :=
  ⟨exp t, exp g * exp t, exp_pos _, lt_mul_of_one_lt_left (exp_pos _) (one_lt_exp_iff.mpr hg)⟩

omit h in
@[simp] lemma logBand_lo {g : ℝ} (hg : 0 < g) (t : ℝ) :
    (logBand hg t).lo = exp t := rfl

omit h in
@[simp] lemma logBand_hi {g : ℝ} (hg : 0 < g) (t : ℝ) :
    (logBand hg t).hi = exp g * exp t := rfl

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Gauge_NF
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap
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
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Infinity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.extension_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap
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

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Approx
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding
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
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Minkowski
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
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

namespace Box

variable (B : Box K) (v : FinPlace K)

def UnitDet : Prop := v.abv B.det = 1

def Exact : Prop := ∀ i, ∃ a : K, v.abv a = exp (B.w i)

def Contains (x : Row K) : Prop :=
  ∃ c : Fin 2 → K, (∀ i, v.abv (c i) ≤ exp (B.w i)) ∧ x = ∑ i, c i • B.b i

@[simp] lemma unitDet_std : UnitDet std v := by simp [UnitDet, det, std]

omit [NumberField K] in
@[simp] lemma vol_std : (std : Box K).vol = 0 := by simp [std, vol]

@[simp] lemma exact_std : Exact std v := fun _ => ⟨1, by simp [std]⟩

end Box
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_LocalBoxes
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

/-- Flag coefficient budgets (in log units). -/
def flagRate (F : Flag) (D : Band) (i : Fin 2) : ℝ :=
  if i = 0 then D.lo * (F.w / 2) else -D.hi * (F.w / 2)

def flagBox (F : Flag) (D : Band) : Box K :=
  ⟨fun i j => (F.mat i j : K), flagRate F D⟩

open scoped Topology

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Periods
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

/-- Coverage of positive frequencies by shifts by powers of a prime. -/
def Covers (p : Nat.Primes) {ι : Type} (D : ι → Band) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ (i : ι) (n : ℤ), (p.val : ℝ)^n * u ∈ D i

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Cooling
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

open Spectral Gauge

/-- Scale if the prime occurs as denominator. -/
def cooling (I : Band) (δ : ℝ) (p : Nat.Primes) : ℝ :=
  (2 / (I.lo * δ)) * (log p.val / p.val)

variable {I D : Band} {δ : ℝ} {p : Nat.Primes}

/-- Cooling plan for a family of auxiliary bands, with cost bound `M`.
-/
structure Plan (I : Band) (δ : ℝ) (G : FinPlace K → Prop)
    {m : ℕ} (D : Fin m → Band) (M : ℝ) where
  scale : FinPlace K → ℝ
  range (v) : scale v ∈ Set.Icc (0 : ℝ) 1
  hits (v i) : v.resPrime ∈ denominators I (D i) → G v ∧ scale v = cooling I δ v.resPrime
  cost (V : Finset (FinPlace K)) : ∑ v ∈ V, v.place.weight * scale v ≤ M

end OAI.NumberTheory.Beal.NeutralSubstitution
end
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

/-- Allowed values for wheel modulus p, given Z mod p. Check that
d = (M/p)*t as y would pass the power and primitivity tests mod p. -/
def choicesAux (p z : Nat) : Nat → List Nat :=
  Nat.rec [] fun t ds =>
    let w := M / p
    let d := w * t
    let r := row 3 5 p w 0 z
    bif r.testBit t && Nat.gcd (Nat.gcd p z) d == 1 then d :: ds else ds

def choices (p Z : Nat) : List Nat :=
  -- Match encourages sharing across Z with the same residue.
  Nat.rec [] (fun z _ => choicesAux p z p) ((Z.mod p).add 1)

end OAI.NumberTheory.Beal.Pair.Wheel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PowerPrice_PowerSensors
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.Beal.PowerPrice

@[ext] structure Rig (A X : Type) [Field A] {S : Type} (ι : S → Type) where
  env : Env X
  tap : View Plane X
  top : S → ℝ
  coeff : ∀ s, ι s → X → A
  tap_zero : tap.Has 0 id
  integral : ∀ s i x, IsIntegral ℤ (coeff s i x)

namespace Rig

variable {A X S : Type} [Field A] {ι : S → Type} (R : Rig A X ι)

lemma separates : R.tap.Separates :=
  fun _ _ h => R.tap_zero (h 0)

def Typed (I : S → Sector) : Prop :=
  ∀ s i, R.env.Typed (I s) (R.coeff s i)

def scale (g : ℝ) : Rig A X ι :=
  { R with
    tap := R.tap.map (g • ·)
    top := fun s => g * R.top s
    tap_zero := fun _ _ h => R.tap_zero (h 0 (smul_zero g)) }

variable [∀ s, Fintype (ι s)] {B C : Type} [CommRing B] [CommRing C]

/-- The input to the power leg of sensor `s`, evaluated in a field (or
polynomial ring) `B`. -/
def signal (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (x : X) : B :=
  ∑ i, z s i * e (R.coeff s i x)

end Rig
end OAI.NumberTheory.Beal.PowerPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PowerPrice_Cost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice.Rig
open Cone

variable {A X S B : Type} [Field A] [Field B] {ι : S → Type}
variable (R : Rig A X ι)

variable [∀ s, Fintype (ι s)]

variable [Finite X]

def leg (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (f : ℕ → ℝ) :
    Leg p.lab X :=
  Leg.series p.lab (R.signal e z s) f

variable [Fintype S]
variable (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (f : S → ℕ → ℝ)

def body : Body p.lab X :=
  Body.view p.lab R.tap + ∑ s, (R.leg p e z s (f s)).atSite (up (R.top s))

def charge : ℝ := (R.body p e z f).cost R.env

/-- The price without penalties. -/
def cost : ℝ := R.charge p e z 0

end OAI.NumberTheory.Beal.PowerPrice.Rig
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

@[expose] def Rig.RMS [∀ s, Fintype (ι s)] [NumberField K] [Fintype X]
    (R : Rig A X ι) (e : K →+* A) (ρ : (K →+* ℂ) → ∀ s, ι s → ℝ) : Prop :=
  ∃ B : (K →+* ℂ) → S → ℝ,
    (∀ (σ : A →+* ℂ) s, ∑ i, exp (2 * ρ (σ.comp e) s i) *
      (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B (σ.comp e) s) ∧
    (∀ s, 𝔼 σ, B σ s ≤ 1)

end OAI.NumberTheory.Beal.PowerPrice
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Desmooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Desmoothing and removing prime powers -/

open Real Filter Chebyshev MeasureTheory

namespace OAI.NumberTheory.Beal.PrimeEstimate

variable {L x : ℝ}

@[expose] noncomputable def th (x : ℝ) := ∑ p ∈ primes x, log p.val

end OAI.NumberTheory.Beal.PrimeEstimate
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

def e (t : ℝ) := th t * exp (-t) - 1

def interval (x y : ℝ) := primes y \ primes x

end OAI.NumberTheory.Beal.PrimeEstimate
end
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Ladder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

section

noncomputable section

variable (s : Rate)

def step : ℝ := log (s.r 1) / res

/-- Log coordinates on the ladder. -/
def f (i : ℤ) : ℝ :=
  if _ : cap < i then exp (f (i-cap))
  else if _ : i < -cap then - exp (f (-i-cap))
  else i * step s
termination_by i.natAbs
decreasing_by
  all_goals have := cap_pos; omega

end

end

section
noncomputable section

variable (s : Rate)

/-- Ladder indexed by integer. Definition hidden; use the rounding lemmas. -/
def L (i : ℤ) := exp (f s i)

end
end

end OAI.NumberTheory.Beal.Rate.Ladder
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

namespace U

/-- Upper bound denoted. -/
def B (s : Rate) (x : ℝ) : U → Prop
  | pos i => x ≤ L s i
  | zero => x ≤ 0
  | neg i => x ≤ -L s i
  | any => True

variable {s : Rate} {x y : ℝ}

variable {u v : U}

/-- Product upper bound, assuming the left factor nonnegative and right bounded above.
Left lower bound supplied as a bound for its negative. -/
def mulNN (lx ux uy : U) : U :=
  if ux.le zero then zero  -- left zero
  else match uy with
    | any => any
    | pos j => match ux with
      | pos i => pos (plus i j)
      | _ => any
    | zero => zero
    | neg j => match lx with
      | neg i => neg (-plus (-i) (-j))
      | _ => zero

def mul (lx ux ly uy : U) : U :=
  if lx.le zero then mulNN lx ux uy
  else if ux.le zero then mulNN ux lx ly
  else (mulNN lx ux uy).max (mulNN ux lx ly)

/-- Nonpositive difference test. For bounds `u` on x and `v` on −y.
Must avoid addition rounding loss; add nonpositive iff sum. -/
def nonpos (u v : U) : Bool := (u.add v).le zero

def negative (u : U) : Bool :=
  match u with
  | neg _ => true
  | _ => false

def sqrtU : U → U
  | any => any
  | pos i => pos (half i)
  | _ => zero

def sqrtL : U → U
  | neg i => neg (-half (-i))
  | _ => zero

def expU : U → U
  | any => any
  | pos i => pos (if 0 < i then i+cap else 1)
  | zero => pos 0
  | neg i => pos (if 0 < i then -(i+cap) else 0)

/-- A lower bound supplied on x encoded as an upper bound on −x.
Reuse expU(-x) via inversion. -/
def expL (u : U) : U :=
  match u.expU with
  | pos i => neg (-i)
  | _ => zero

/-- Upper bound of log(L i). -/
def logPos (i : ℤ) : U :=
  if cap < i then pos (i-cap)
  else if cap < -i then neg (-i-cap)
  else if i < 0 then neg 0
  else if 0 < i then pos 1
  else zero

def logU (l u : U) : U :=
  match u with
  | any => any
  | pos i => if l.negative then logPos i else (logPos i).max zero
  | _ => zero

def logL (l u : U) : U :=
  match l with
  | neg i => logPos (-i)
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

namespace Box

def zero : Box := ⟨.zero, .zero⟩
def one : Box := rung 0

def le (a b : Box) : Bool := a.u.nonpos b.l
def lt (a b : Box) : Bool := (a.u.add b.l).negative

def sub (a b : Box) : Box := add a (neg b)
def mul (a b : Box) : Box :=
  ⟨U.mul a.l a.u b.u b.l, U.mul a.l a.u b.l b.u⟩
def div (a b : Box) : Box := mul a (inv b)

def sq (a : Box) : Box := (a.mul a).inter nn

def exp (a : Box) : Box := ⟨a.l.expL, a.u.expU⟩
def logNN (a : Box) : Box := ⟨U.logL a.l a.u, U.logU a.l a.u⟩
def log (a : Box) : Box := logNN a.abs
def sqrt (a : Box) : Box := ⟨a.l.sqrtL, a.u.sqrtU⟩

end Box

/-- Denotation. -/
def Fits (s : Rate) (x : ℝ) (a : Box) : Prop :=
  a.l.B s (-x) ∧ a.u.B s x

namespace Box

/-- Box for literals up to this scale. -/
def tiny : Box := ⟨.neg 0, .pos 1⟩

def lit (n : ℕ) : Box :=
  if n == 0 then .zero
  else if n == 1 then .one
  else if n ≤ 1000000000000000000000000000000 then tiny
  else ⟨.neg 0, .any⟩

end Box

namespace Box

def home (k : ℤ) := rung (k * res)

end Box

end OAI.NumberTheory.Beal.Rate.Ladder
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Mesh
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open Cone Profile MeasureTheory Set

namespace Mesh
variable (M : Mesh)

/-- Integrated exposure before multiplying by sector mass. -/
def exposure (j : M.J) : ℝ := ∫ r, load M.h M.s j r ∂logHaar

/-- Exposure-weighted gain. -/
def gain : ℝ := ∑ j, M.e j * M.exposure j

/-- Every possible discounted-line problem in a product estimate occurs
inside the target output window (wide middle sector, band `D`, height `t`).
There the target window's energy covers twice the discount. -/
def Fits (g : Angle) (D : Band) (t : ℝ) : Prop :=
  ∀ x ∈ g.left, ∀ y ∈ g.right, ∀ z r₁ r₂ r : ℝ,
    0 ≤ r₁ → 0 ≤ r₂ → 0 < r → r₁ + r₂ = r → r₁*x + r₂*y = r*z →
    ∀ j, M.gap j r₁ + M.gap j r₂ < M.e j →
      z ∈ Ioo g.wide.lo g.wide.hi ∧ r ∈ D ∧ 2 * M.e j ≤ r * t

end Mesh
end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_TwoCubes_Data
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra

/-- Put ρ = √−3. The three factors of the sum of cubes,
after dividing by ρ^e to make them relatively prime, are
α^n, (−1)^e·star (α^n), and minus their sum. -/
structure Solution where
  n : ℕ
  e : ℕ
  α : Eisenstein
  s : ℤ
  prime : n.Prime
  five : 5 ≤ n
  case_e : e = 0 ∨ e = 1
  big : 7 ≤ α.norm
  coprime : IsCoprime α (star α)
  ne : s ≠ 0
  eqn : sqrtm3 ^ e * (α ^ n + (-1) ^ e * star (α ^ n)) =
    -(3 ^ (e * (n-1)) * (s : Eisenstein) ^ n)

namespace Solution

variable (S : Solution)

def X : Eisenstein := S.α ^ S.n
def Z : Eisenstein := (-1) ^ S.e * star S.X
def Y : Eisenstein := S.X + S.Z

/-- Trace (sum of the conjugates). -/
def A : ℤ := 2 * S.α.re - S.α.im

/-- Difference of conjugates, divided by √−3. -/
def B : ℤ := S.α.im

end Solution

end OAI.NumberTheory.Beal.TwoCubes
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

/-- States a value for `wsum` with finiteness. -/
structure Total (f : FinPlace K → ℝ) (a : ℝ) : Prop where
  finite : f.HasFiniteSupport
  eq : wsum f = a

end OAI.NumberTheory.Beal.Weighted
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Test
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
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

/-- Only taps -/
abbrev Taps : Test K A → Prop := All (fun _ => False)

/-- Integral (trivial denominators) with no requested discount -/
abbrev Pure : Test K A → Prop := All (fun w => w.d = 1 ∧ w.tau = 0)

/-- No denominators outside `s` -/
abbrev Covered (s : Finset (FinPlace K)) : Test K A → Prop :=
  All (fun w => ∀ v : FinPlace K, v ∉ s → v.abv w.d = 1)

end Test

end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Sphere
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open NumberField Module Matrix Filter MeasureTheory Real
open scoped Topology Pointwise Kronecker

/-! ### Integer vectors counted for a real matrix -/

/-! ### Real domain coordinates on algebraic integers -/

variable (K : Type) [Field K] [NumberField K]

open scoped ComplexConjugate

/-! ### Sharp volume constant -/

@[expose] def sphereTerm : ℝ :=
  OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - log (2 * π * exp 1) / 2

/-! ### Conclusion -/

open scoped BigOperators

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Shape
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

section

/-- Residue field. -/
def Res (v : FinPlace K) : Type := 𝓞 K ⧸ v.asIdeal

end

/-! ### Candidates -/

/-! ### Shape and existence -/

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Schanuel_TensorPrice_Labels
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

lemma bits_two : bits (Fin 2) = 1 := by norm_num [bits]

/-! ### Shared selection -/

/-! ### The power unit and comparison -/

/-! ### Motion

Given separating functions that work concurrently as local
observables in the old and new layouts, ship all of them.
-/

/-! ### Sharp shared-label summation -/

/-! ### Wire laws in the complex case -/
open WireGeometry

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchDecoder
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

/-! ## Cut compression -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseA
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

abbrev z := peak + 10^10

end PhaseA

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end


