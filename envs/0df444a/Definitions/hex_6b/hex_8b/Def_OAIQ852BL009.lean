-- Prove2me | Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
-- name    : OAIQ852BL009
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T01:56:19.330529+00:00
-- url     : https://prove2.me/theorems/6b8b7fda-cba3-5b88-bdc9-3e5871ede7c9
-- title:
--   Definitions bundle OAIQ852BL009 of the split of OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math) at commit d8a83e9, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 543 declarations of OpenAI's Lean: 528 definitions, 3 inductive types or structures and 12 theorems. The definitions and types are `OAI.NumberTheory.Beal.Klein.Pack.Band.fits`, `OAI.NumberTheory.Beal.Klein.Pack.P.terms`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_12`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_0`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_1`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_10`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_100`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_101`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_102`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_103`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_104`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_105`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_106`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_107`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_108`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_109`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_11`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_110`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_111`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_112`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_113`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_114`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_115`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_116`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_117`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_118`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_119`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_12`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_120`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_121`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_122`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_123`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_124`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_125`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_126`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_127`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_128`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_129`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_13`, `OAI.NumberTheory.Beal.Klein.Phys.ec56534_1331_1_130` and 491 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory, in whole or in part: `Beal_Klein_PhysicalCovariance`, `Beal_Klein_PhysicalFrames`, `Beal_Klein_PhysicalPackPositive`, `Beal_Klein_RealGeometry`, `Beal_Mordell_Sound`, `Beal_NeutralSubstitution_Coercive`, `Beal_NeutralSubstitution_Tile`, `Beal_Pair_FifthSplit`, `Beal_Pair_WheelProof`, `Beal_PowerPrice_Torus`, `Beal_PrimeEstimate_Inversion`, `Beal_Segre_Grid`, `Beal_Segre_Roof`, `Beal_SpectralBound_GlobalEstimate`, `Beal_Tactic_PackedRingCore`, `Beal_Width_Reduction`, `Beal_WindowProtocol_RMS`, `Transcendence_Shared_Batcher`, `Transcendence_Shared_SpectralBooks_Energy`, `Transcendence_Shared_SpectralBooks_Fermion`, `Transcendence_Shared_SpectralBooks_Kernel`, `Transcendence_Tensor_Diagonal_DiskRouting`.
--
--   **Imports.** It imports the bundles `OAIQ852BL000`, `OAIQ852BL001`, `OAIQ852BL002`, `OAIQ852BL003` and `OAIQ852BL004` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ852BL015`; the proofs of `OAI.NumberTheory.Beal.Edwards.Good.almost_q852`, `OAI.NumberTheory.Beal.Edwards.Good.flip_q852`, `OAI.NumberTheory.Beal.Edwards.Good.last_q852`, `OAI.NumberTheory.Beal.Edwards.ShortPair.boundB_q852`, `OAI.NumberTheory.Beal.Edwards.ShortPair.boundC_q852`, `OAI.NumberTheory.Beal.Edwards.ShortPair.box_q852`, `OAI.NumberTheory.Beal.Edwards.exclude345_q852`, `OAI.NumberTheory.Beal.Edwards.exists_good_q852`, `OAI.NumberTheory.Beal.Edwards.jacobian_q852`, `OAI.NumberTheory.Beal.Edwards.recoverY_q852`, `OAI.NumberTheory.Beal.Edwards.recoverZ_q852`, `OAI.NumberTheory.Beal.Edwards.scale_polar_q852`, `OAI.NumberTheory.Beal.Edwards.shear_polar_q852`, `OAI.NumberTheory.Beal.Edwards.transvectant_q852`, `OAI_NumberTheory_Beal_Klein_Elimination_verified`, `OAI.NumberTheory.Beal.Klein.Pack.E.equal_q852`, `OAI.NumberTheory.Beal.Klein.Phys.changeModel_q852`, `OAI.NumberTheory.Beal.Klein.Phys.eval_model_q852`, `OAI.NumberTheory.Beal.Klein.Phys.mainModel_q852`, `OAI.NumberTheory.Beal.Klein.Phys.mainVol_q852`, `OAI.NumberTheory.Beal.Klein.Phys.sideModel_q852`, `OAI.NumberTheory.Beal.Klein.physicalTheory_q852`, `OAI.NumberTheory.Beal.Mordell.Check.sound_q852`, `OAI.NumberTheory.Beal.Mordell.exclusion_q852`, `OAI.NumberTheory.Beal.Mordell.piece100_q852`, `OAI.NumberTheory.Beal.Mordell.piece101_q852`, `OAI.NumberTheory.Beal.Mordell.piece102_q852`, `OAI.NumberTheory.Beal.Mordell.piece103_q852`, `OAI.NumberTheory.Beal.Mordell.piece104_q852`, `OAI.NumberTheory.Beal.Mordell.piece105_q852`, `OAI.NumberTheory.Beal.Mordell.piece106_q852`, `OAI.NumberTheory.Beal.Mordell.piece107_q852`, `OAI.NumberTheory.Beal.Mordell.piece108_q852`, `OAI.NumberTheory.Beal.Mordell.piece109_q852`, `OAI.NumberTheory.Beal.Mordell.piece10_q852`, `OAI.NumberTheory.Beal.Mordell.piece110_q852`, `OAI.NumberTheory.Beal.Mordell.piece111_q852`, `OAI.NumberTheory.Beal.Mordell.piece112_q852`, `OAI.NumberTheory.Beal.Mordell.piece113_q852`, `OAI.NumberTheory.Beal.Mordell.piece114_q852`, `OAI.NumberTheory.Beal.Mordell.piece115_q852`, `OAI.NumberTheory.Beal.Mordell.piece116_q852`, `OAI.NumberTheory.Beal.Mordell.piece117_q852`, `OAI.NumberTheory.Beal.Mordell.piece118_q852`, `OAI.NumberTheory.Beal.Mordell.piece119_q852`, `OAI.NumberTheory.Beal.Mordell.piece11_q852`, `OAI.NumberTheory.Beal.Mordell.piece120_q852`, `OAI.NumberTheory.Beal.Mordell.piece121_q852`, `OAI.NumberTheory.Beal.Mordell.piece122_q852`, `OAI.NumberTheory.Beal.Mordell.piece123_q852`, `OAI.NumberTheory.Beal.Mordell.piece124_q852`, `OAI.NumberTheory.Beal.Mordell.piece125_q852`, `OAI.NumberTheory.Beal.Mordell.piece126_q852`, `OAI.NumberTheory.Beal.Mordell.piece127_q852`, `OAI.NumberTheory.Beal.Mordell.piece128_q852`, `OAI.NumberTheory.Beal.Mordell.piece129_q852`, `OAI.NumberTheory.Beal.Mordell.piece12_q852`, `OAI.NumberTheory.Beal.Mordell.piece130_q852`, `OAI.NumberTheory.Beal.Mordell.piece131_q852`, `OAI.NumberTheory.Beal.Mordell.piece132_q852`, `OAI.NumberTheory.Beal.Mordell.piece133_q852`, `OAI.NumberTheory.Beal.Mordell.piece134_q852`, `OAI.NumberTheory.Beal.Mordell.piece135_q852`, `OAI.NumberTheory.Beal.Mordell.piece136_q852`, `OAI.NumberTheory.Beal.Mordell.piece137_q852`, `OAI.NumberTheory.Beal.Mordell.piece138_q852`, `OAI.NumberTheory.Beal.Mordell.piece139_q852`, `OAI.NumberTheory.Beal.Mordell.piece13_q852`, `OAI.NumberTheory.Beal.Mordell.piece140_q852`, `OAI.NumberTheory.Beal.Mordell.piece141_q852`, `OAI.NumberTheory.Beal.Mordell.piece142_q852`, `OAI.NumberTheory.Beal.Mordell.piece143_q852`, `OAI.NumberTheory.Beal.Mordell.piece144_q852`, `OAI.NumberTheory.Beal.Mordell.piece145_q852`, `OAI.NumberTheory.Beal.Mordell.piece146_q852`, `OAI.NumberTheory.Beal.Mordell.piece147_q852`, `OAI.NumberTheory.Beal.Mordell.piece148_q852`, `OAI.NumberTheory.Beal.Mordell.piece149_q852`, `OAI.NumberTheory.Beal.Mordell.piece14_q852`, `OAI.NumberTheory.Beal.Mordell.piece150_q852`, `OAI.NumberTheory.Beal.Mordell.piece151_q852`, `OAI.NumberTheory.Beal.Mordell.piece152_q852`, `OAI.NumberTheory.Beal.Mordell.piece153_q852`, `OAI.NumberTheory.Beal.Mordell.piece154_q852`, `OAI.NumberTheory.Beal.Mordell.piece155_q852`, `OAI.NumberTheory.Beal.Mordell.piece156_q852`, `OAI.NumberTheory.Beal.Mordell.piece157_q852`, `OAI.NumberTheory.Beal.Mordell.piece158_q852`, `OAI.NumberTheory.Beal.Mordell.piece159_q852`, `OAI.NumberTheory.Beal.Mordell.piece15_q852`, `OAI.NumberTheory.Beal.Mordell.piece160_q852`, `OAI.NumberTheory.Beal.Mordell.piece161_q852`, `OAI.NumberTheory.Beal.Mordell.piece162_q852`, `OAI.NumberTheory.Beal.Mordell.piece163_q852`, `OAI.NumberTheory.Beal.Mordell.piece164_q852`, `OAI.NumberTheory.Beal.Mordell.piece165_q852`, `OAI.NumberTheory.Beal.Mordell.piece167_q852`, `OAI.NumberTheory.Beal.Mordell.piece168_q852`, `OAI.NumberTheory.Beal.Mordell.piece169_q852`, `OAI.NumberTheory.Beal.Mordell.piece16_q852`, `OAI.NumberTheory.Beal.Mordell.piece170_q852`, `OAI.NumberTheory.Beal.Mordell.piece171_q852`, `OAI.NumberTheory.Beal.Mordell.piece172_q852`, `OAI.NumberTheory.Beal.Mordell.piece173_q852`, `OAI.NumberTheory.Beal.Mordell.piece174_q852`, `OAI.NumberTheory.Beal.Mordell.piece175_q852`, `OAI.NumberTheory.Beal.Mordell.piece176_q852`, `OAI.NumberTheory.Beal.Mordell.piece177_q852`, `OAI.NumberTheory.Beal.Mordell.piece178_q852`, `OAI.NumberTheory.Beal.Mordell.piece179_q852`, `OAI.NumberTheory.Beal.Mordell.piece17_q852`, `OAI.NumberTheory.Beal.Mordell.piece180_q852`, `OAI.NumberTheory.Beal.Mordell.piece181_q852`, `OAI.NumberTheory.Beal.Mordell.piece182_q852`, `OAI.NumberTheory.Beal.Mordell.piece183_q852`, `OAI.NumberTheory.Beal.Mordell.piece184_q852`, `OAI.NumberTheory.Beal.Mordell.piece185_q852`, `OAI.NumberTheory.Beal.Mordell.piece186_q852`, `OAI.NumberTheory.Beal.Mordell.piece187_q852`, `OAI.NumberTheory.Beal.Mordell.piece188_q852`, `OAI.NumberTheory.Beal.Mordell.piece189_q852`, `OAI.NumberTheory.Beal.Mordell.piece190_q852`, `OAI.NumberTheory.Beal.Mordell.piece191_q852`, `OAI.NumberTheory.Beal.Mordell.piece192_q852`, `OAI.NumberTheory.Beal.Mordell.piece193_q852`, `OAI.NumberTheory.Beal.Mordell.piece194_q852`, `OAI.NumberTheory.Beal.Mordell.piece195_q852`, `OAI.NumberTheory.Beal.Mordell.piece196_q852`, `OAI.NumberTheory.Beal.Mordell.piece197_q852`, `OAI.NumberTheory.Beal.Mordell.piece198_q852`, `OAI.NumberTheory.Beal.Mordell.piece199_q852`, `OAI.NumberTheory.Beal.Mordell.piece19_q852`, `OAI.NumberTheory.Beal.Mordell.piece200_q852`, `OAI.NumberTheory.Beal.Mordell.piece201_q852`, `OAI.NumberTheory.Beal.Mordell.piece202_q852`, `OAI.NumberTheory.Beal.Mordell.piece203_q852`, `OAI.NumberTheory.Beal.Mordell.piece204_q852`, `OAI.NumberTheory.Beal.Mordell.piece205_q852`, `OAI.NumberTheory.Beal.Mordell.piece206_q852`, `OAI.NumberTheory.Beal.Mordell.piece207_q852`, `OAI.NumberTheory.Beal.Mordell.piece208_q852`, `OAI.NumberTheory.Beal.Mordell.piece209_q852`, `OAI.NumberTheory.Beal.Mordell.piece210_q852`, `OAI.NumberTheory.Beal.Mordell.piece211_q852`, `OAI.NumberTheory.Beal.Mordell.piece212_q852`, `OAI.NumberTheory.Beal.Mordell.piece213_q852`, `OAI.NumberTheory.Beal.Mordell.piece214_q852`, `OAI.NumberTheory.Beal.Mordell.piece215_q852`, `OAI.NumberTheory.Beal.Mordell.piece216_q852`, `OAI.NumberTheory.Beal.Mordell.piece217_q852`, `OAI.NumberTheory.Beal.Mordell.piece218_q852`, `OAI.NumberTheory.Beal.Mordell.piece219_q852`, `OAI.NumberTheory.Beal.Mordell.piece220_q852`, `OAI.NumberTheory.Beal.Mordell.piece221_q852`, `OAI.NumberTheory.Beal.Mordell.piece222_q852`, `OAI.NumberTheory.Beal.Mordell.piece223_q852`, `OAI.NumberTheory.Beal.Mordell.piece224_q852`, `OAI.NumberTheory.Beal.Mordell.piece225_q852`, `OAI.NumberTheory.Beal.Mordell.piece226_q852`, `OAI.NumberTheory.Beal.Mordell.piece227_q852`, `OAI.NumberTheory.Beal.Mordell.piece228_q852`, `OAI.NumberTheory.Beal.Mordell.piece229_q852`, `OAI.NumberTheory.Beal.Mordell.piece230_q852`, `OAI.NumberTheory.Beal.Mordell.piece231_q852`, `OAI.NumberTheory.Beal.Mordell.piece232_q852`, `OAI.NumberTheory.Beal.Mordell.piece233_q852`, `OAI.NumberTheory.Beal.Mordell.piece234_q852`, `OAI.NumberTheory.Beal.Mordell.piece235_q852`, `OAI.NumberTheory.Beal.Mordell.piece236_q852`, `OAI.NumberTheory.Beal.Mordell.piece237_q852`, `OAI.NumberTheory.Beal.Mordell.piece238_q852`, `OAI.NumberTheory.Beal.Mordell.piece239_q852`, `OAI.NumberTheory.Beal.Mordell.piece240_q852`, `OAI.NumberTheory.Beal.Mordell.piece241_q852`, `OAI.NumberTheory.Beal.Mordell.piece242_q852`, `OAI.NumberTheory.Beal.Mordell.piece243_q852`, `OAI.NumberTheory.Beal.Mordell.piece244_q852`, `OAI.NumberTheory.Beal.Mordell.piece245_q852`, `OAI.NumberTheory.Beal.Mordell.piece246_q852`, `OAI.NumberTheory.Beal.Mordell.piece247_q852`, `OAI.NumberTheory.Beal.Mordell.piece248_q852`, `OAI.NumberTheory.Beal.Mordell.piece249_q852`, `OAI.NumberTheory.Beal.Mordell.piece250_q852`, `OAI.NumberTheory.Beal.Mordell.piece251_q852`, `OAI.NumberTheory.Beal.Mordell.piece252_q852`, `OAI.NumberTheory.Beal.Mordell.piece253_q852`, `OAI.NumberTheory.Beal.Mordell.piece254_q852`, `OAI.NumberTheory.Beal.Mordell.piece255_q852`, `OAI.NumberTheory.Beal.Mordell.piece256_q852`, `OAI.NumberTheory.Beal.Mordell.piece257_q852`, `OAI.NumberTheory.Beal.Mordell.piece258_q852`, `OAI.NumberTheory.Beal.Mordell.piece259_q852`, `OAI.NumberTheory.Beal.Mordell.piece260_q852`, `OAI.NumberTheory.Beal.Mordell.piece261_q852`, `OAI.NumberTheory.Beal.Mordell.piece262_q852`, `OAI.NumberTheory.Beal.Mordell.piece263_q852`, `OAI.NumberTheory.Beal.Mordell.piece264_q852`, `OAI.NumberTheory.Beal.Mordell.piece265_q852`, `OAI.NumberTheory.Beal.Mordell.piece266_q852`, `OAI.NumberTheory.Beal.Mordell.piece267_q852`, `OAI.NumberTheory.Beal.Mordell.piece268_q852`, `OAI.NumberTheory.Beal.Mordell.piece269_q852`, `OAI.NumberTheory.Beal.Mordell.piece270_q852`, `OAI.NumberTheory.Beal.Mordell.piece271_q852`, `OAI.NumberTheory.Beal.Mordell.piece272_q852`, `OAI.NumberTheory.Beal.Mordell.piece273_q852`, `OAI.NumberTheory.Beal.Mordell.piece275_q852`, `OAI.NumberTheory.Beal.Mordell.piece276_q852`, `OAI.NumberTheory.Beal.Mordell.piece277_q852`, `OAI.NumberTheory.Beal.Mordell.piece279_q852`, `OAI.NumberTheory.Beal.Mordell.piece280_q852`, `OAI.NumberTheory.Beal.Mordell.piece281_q852`, `OAI.NumberTheory.Beal.Mordell.piece283_q852`, `OAI.NumberTheory.Beal.Mordell.piece284_q852`, `OAI.NumberTheory.Beal.Mordell.piece285_q852`, `OAI.NumberTheory.Beal.Mordell.piece286_q852`, `OAI.NumberTheory.Beal.Mordell.piece287_q852`, `OAI.NumberTheory.Beal.Mordell.piece288_q852`, `OAI.NumberTheory.Beal.Mordell.piece289_q852`, `OAI.NumberTheory.Beal.Mordell.piece290_q852`, `OAI.NumberTheory.Beal.Mordell.piece291_q852`, `OAI.NumberTheory.Beal.Mordell.piece292_q852`, `OAI.NumberTheory.Beal.Mordell.piece293_q852`, `OAI.NumberTheory.Beal.Mordell.piece294_q852`, `OAI.NumberTheory.Beal.Mordell.piece295_q852`, `OAI.NumberTheory.Beal.Mordell.piece296_q852`, `OAI.NumberTheory.Beal.Mordell.piece297_q852`, `OAI.NumberTheory.Beal.Mordell.piece298_q852`, `OAI.NumberTheory.Beal.Mordell.piece299_q852`, `OAI.NumberTheory.Beal.Mordell.piece300_q852`, `OAI.NumberTheory.Beal.Mordell.piece301_q852`, `OAI.NumberTheory.Beal.Mordell.piece302_q852`, `OAI.NumberTheory.Beal.Mordell.piece303_q852`, `OAI.NumberTheory.Beal.Mordell.piece304_q852`, `OAI.NumberTheory.Beal.Mordell.piece305_q852`, `OAI.NumberTheory.Beal.Mordell.piece306_q852`, `OAI.NumberTheory.Beal.Mordell.piece307_q852`, `OAI.NumberTheory.Beal.Mordell.piece312_q852`, `OAI.NumberTheory.Beal.Mordell.piece313_q852`, `OAI.NumberTheory.Beal.Mordell.piece314_q852`, `OAI.NumberTheory.Beal.Mordell.piece315_q852`, `OAI.NumberTheory.Beal.Mordell.piece316_q852`, `OAI.NumberTheory.Beal.Mordell.piece317_q852`, `OAI.NumberTheory.Beal.Mordell.piece318_q852`, `OAI.NumberTheory.Beal.Mordell.piece319_q852`, `OAI.NumberTheory.Beal.Mordell.piece320_q852`, `OAI.NumberTheory.Beal.Mordell.piece321_q852`, `OAI.NumberTheory.Beal.Mordell.piece322_q852`, `OAI.NumberTheory.Beal.Mordell.piece323_q852`, `OAI.NumberTheory.Beal.Mordell.piece324_q852`, `OAI.NumberTheory.Beal.Mordell.piece325_q852`, `OAI.NumberTheory.Beal.Mordell.piece326_q852`, `OAI.NumberTheory.Beal.Mordell.piece327_q852`, `OAI.NumberTheory.Beal.Mordell.piece328_q852`, `OAI.NumberTheory.Beal.Mordell.piece329_q852`, `OAI.NumberTheory.Beal.Mordell.piece330_q852`, `OAI.NumberTheory.Beal.Mordell.piece331_q852`, `OAI.NumberTheory.Beal.Mordell.piece332_q852`, `OAI.NumberTheory.Beal.Mordell.piece333_q852`, `OAI.NumberTheory.Beal.Mordell.piece334_q852`, `OAI.NumberTheory.Beal.Mordell.piece335_q852`, `OAI.NumberTheory.Beal.Mordell.piece336_q852`, `OAI.NumberTheory.Beal.Mordell.piece337_q852`, `OAI.NumberTheory.Beal.Mordell.piece338_q852`, `OAI.NumberTheory.Beal.Mordell.piece339_q852`, `OAI.NumberTheory.Beal.Mordell.piece340_q852`, `OAI.NumberTheory.Beal.Mordell.piece341_q852`, `OAI.NumberTheory.Beal.Mordell.piece342_q852`, `OAI.NumberTheory.Beal.Mordell.piece343_q852`, `OAI.NumberTheory.Beal.Mordell.piece344_q852`, `OAI.NumberTheory.Beal.Mordell.piece345_q852`, `OAI.NumberTheory.Beal.Mordell.piece346_q852`, `OAI.NumberTheory.Beal.Mordell.piece347_q852`, `OAI.NumberTheory.Beal.Mordell.piece348_q852`, `OAI.NumberTheory.Beal.Mordell.piece349_q852`, `OAI.NumberTheory.Beal.Mordell.piece350_q852`, `OAI.NumberTheory.Beal.Mordell.piece351_q852`, `OAI.NumberTheory.Beal.Mordell.piece352_q852`, `OAI.NumberTheory.Beal.Mordell.piece353_q852`, `OAI.NumberTheory.Beal.Mordell.piece354_q852`, `OAI.NumberTheory.Beal.Mordell.piece355_q852`, `OAI.NumberTheory.Beal.Mordell.piece356_q852`, `OAI.NumberTheory.Beal.Mordell.piece357_q852`, `OAI.NumberTheory.Beal.Mordell.piece358_q852`, `OAI.NumberTheory.Beal.Mordell.piece359_q852`, `OAI.NumberTheory.Beal.Mordell.piece360_q852`, `OAI.NumberTheory.Beal.Mordell.piece361_q852`, `OAI.NumberTheory.Beal.Mordell.piece362_q852`, `OAI.NumberTheory.Beal.Mordell.piece363_q852`, `OAI.NumberTheory.Beal.Mordell.piece364_q852`, `OAI.NumberTheory.Beal.Mordell.piece365_q852`, `OAI.NumberTheory.Beal.Mordell.piece366_q852`, `OAI.NumberTheory.Beal.Mordell.piece367_q852`, `OAI.NumberTheory.Beal.Mordell.piece368_q852`, `OAI.NumberTheory.Beal.Mordell.piece369_q852`, `OAI.NumberTheory.Beal.Mordell.piece370_q852`, `OAI.NumberTheory.Beal.Mordell.piece371_q852`, `OAI.NumberTheory.Beal.Mordell.piece372_q852`, `OAI.NumberTheory.Beal.Mordell.piece373_q852`, `OAI.NumberTheory.Beal.Mordell.piece374_q852`, `OAI.NumberTheory.Beal.Mordell.piece375_q852`, `OAI.NumberTheory.Beal.Mordell.piece376_q852`, `OAI.NumberTheory.Beal.Mordell.piece377_q852`, `OAI.NumberTheory.Beal.Mordell.piece378_q852`, `OAI.NumberTheory.Beal.Mordell.piece379_q852`, `OAI.NumberTheory.Beal.Mordell.piece380_q852`, `OAI.NumberTheory.Beal.Mordell.piece381_q852`, `OAI.NumberTheory.Beal.Mordell.piece382_q852`, `OAI.NumberTheory.Beal.Mordell.piece383_q852`, `OAI.NumberTheory.Beal.Mordell.piece384_q852`, `OAI.NumberTheory.Beal.Mordell.piece385_q852`, `OAI.NumberTheory.Beal.Mordell.piece386_q852`, `OAI.NumberTheory.Beal.Mordell.piece387_q852`, `OAI.NumberTheory.Beal.Mordell.piece388_q852`, `OAI.NumberTheory.Beal.Mordell.piece389_q852`, `OAI.NumberTheory.Beal.Mordell.piece390_q852`, `OAI.NumberTheory.Beal.Mordell.piece391_q852`, `OAI.NumberTheory.Beal.Mordell.piece392_q852`, `OAI.NumberTheory.Beal.Mordell.piece393_q852`, `OAI.NumberTheory.Beal.Mordell.piece394_q852`, `OAI.NumberTheory.Beal.Mordell.piece395_q852`, `OAI.NumberTheory.Beal.Mordell.piece396_q852`, `OAI.NumberTheory.Beal.Mordell.piece397_q852`, `OAI.NumberTheory.Beal.Mordell.piece398_q852`, `OAI.NumberTheory.Beal.Mordell.piece399_q852`, `OAI.NumberTheory.Beal.Mordell.piece400_q852`, `OAI.NumberTheory.Beal.Mordell.piece401_q852`, `OAI.NumberTheory.Beal.Mordell.piece402_q852`, `OAI.NumberTheory.Beal.Mordell.piece403_q852`, `OAI.NumberTheory.Beal.Mordell.piece404_q852`, `OAI.NumberTheory.Beal.Mordell.piece405_q852`, `OAI.NumberTheory.Beal.Mordell.piece406_q852`, `OAI.NumberTheory.Beal.Mordell.piece407_q852`, `OAI.NumberTheory.Beal.Mordell.piece408_q852`, `OAI.NumberTheory.Beal.Mordell.piece409_q852`, `OAI.NumberTheory.Beal.Mordell.piece410_q852`, `OAI.NumberTheory.Beal.Mordell.piece411_q852`, `OAI.NumberTheory.Beal.Mordell.piece412_q852`, `OAI.NumberTheory.Beal.Mordell.piece413_q852`, `OAI.NumberTheory.Beal.Mordell.piece414_q852`, `OAI.NumberTheory.Beal.Mordell.piece415_q852`, `OAI.NumberTheory.Beal.Mordell.piece416_q852`, `OAI.NumberTheory.Beal.Mordell.piece417_q852`, `OAI.NumberTheory.Beal.Mordell.piece418_q852`, `OAI.NumberTheory.Beal.Mordell.piece419_q852`, `OAI.NumberTheory.Beal.Mordell.piece420_q852`, `OAI.NumberTheory.Beal.Mordell.piece421_q852`, `OAI.NumberTheory.Beal.Mordell.piece422_q852`, `OAI.NumberTheory.Beal.Mordell.piece423_q852`, `OAI.NumberTheory.Beal.Mordell.piece424_q852`, `OAI.NumberTheory.Beal.Mordell.piece425_q852`, `OAI.NumberTheory.Beal.Mordell.piece426_q852`, `OAI.NumberTheory.Beal.Mordell.piece427_q852`, `OAI.NumberTheory.Beal.Mordell.piece428_q852`, `OAI.NumberTheory.Beal.Mordell.piece429_q852`, `OAI.NumberTheory.Beal.Mordell.piece430_q852`, `OAI.NumberTheory.Beal.Mordell.piece431_q852`, `OAI.NumberTheory.Beal.Mordell.piece432_q852`, `OAI.NumberTheory.Beal.Mordell.piece433_q852`, `OAI.NumberTheory.Beal.Mordell.piece434_q852`, `OAI.NumberTheory.Beal.Mordell.piece435_q852`, `OAI.NumberTheory.Beal.Mordell.piece436_q852`, `OAI.NumberTheory.Beal.Mordell.piece437_q852`, `OAI.NumberTheory.Beal.Mordell.piece438_q852`, `OAI.NumberTheory.Beal.Mordell.piece439_q852`, `OAI.NumberTheory.Beal.Mordell.piece440_q852`, `OAI.NumberTheory.Beal.Mordell.piece441_q852`, `OAI.NumberTheory.Beal.Mordell.piece442_q852`, `OAI.NumberTheory.Beal.Mordell.piece443_q852`, `OAI.NumberTheory.Beal.Mordell.piece444_q852`, `OAI.NumberTheory.Beal.Mordell.piece445_q852`, `OAI.NumberTheory.Beal.Mordell.piece446_q852`, `OAI.NumberTheory.Beal.Mordell.piece447_q852`, `OAI.NumberTheory.Beal.Mordell.piece448_q852`, `OAI.NumberTheory.Beal.Mordell.piece449_q852`, `OAI.NumberTheory.Beal.Mordell.piece450_q852`, `OAI.NumberTheory.Beal.Mordell.piece451_q852`, `OAI.NumberTheory.Beal.Mordell.piece452_q852`, `OAI.NumberTheory.Beal.Mordell.piece453_q852`, `OAI.NumberTheory.Beal.Mordell.piece454_q852`, `OAI.NumberTheory.Beal.Mordell.piece455_q852`, `OAI.NumberTheory.Beal.Mordell.piece456_q852`, `OAI.NumberTheory.Beal.Mordell.piece457_q852`, `OAI.NumberTheory.Beal.Mordell.piece458_q852`, `OAI.NumberTheory.Beal.Mordell.piece459_q852`, `OAI.NumberTheory.Beal.Mordell.piece460_q852`, `OAI.NumberTheory.Beal.Mordell.piece461_q852`, `OAI.NumberTheory.Beal.Mordell.piece462_q852`, `OAI.NumberTheory.Beal.Mordell.piece463_q852`, `OAI.NumberTheory.Beal.Mordell.piece464_q852`, `OAI.NumberTheory.Beal.Mordell.piece465_q852`, `OAI.NumberTheory.Beal.Mordell.piece466_q852`, `OAI.NumberTheory.Beal.Mordell.piece467_q852`, `OAI.NumberTheory.Beal.Mordell.piece468_q852`, `OAI.NumberTheory.Beal.Mordell.piece469_q852`, `OAI.NumberTheory.Beal.Mordell.piece470_q852`, `OAI.NumberTheory.Beal.Mordell.piece471_q852`, `OAI.NumberTheory.Beal.Mordell.piece472_q852`, `OAI.NumberTheory.Beal.Mordell.piece473_q852`, `OAI.NumberTheory.Beal.Mordell.piece474_q852`, `OAI.NumberTheory.Beal.Mordell.piece475_q852`, `OAI.NumberTheory.Beal.Mordell.piece476_q852`, `OAI.NumberTheory.Beal.Mordell.piece477_q852`, `OAI.NumberTheory.Beal.Mordell.piece478_q852`, `OAI.NumberTheory.Beal.Mordell.piece479_q852`, `OAI.NumberTheory.Beal.Mordell.piece480_q852`, `OAI.NumberTheory.Beal.Mordell.piece481_q852`, `OAI.NumberTheory.Beal.Mordell.piece482_q852`, `OAI.NumberTheory.Beal.Mordell.piece483_q852`, `OAI.NumberTheory.Beal.Mordell.piece484_q852`, `OAI.NumberTheory.Beal.Mordell.piece485_q852`, `OAI.NumberTheory.Beal.Mordell.piece486_q852`, `OAI.NumberTheory.Beal.Mordell.piece487_q852`, `OAI.NumberTheory.Beal.Mordell.piece488_q852`, `OAI.NumberTheory.Beal.Mordell.piece489_q852`, `OAI.NumberTheory.Beal.Mordell.piece490_q852`, `OAI.NumberTheory.Beal.Mordell.piece491_q852`, `OAI.NumberTheory.Beal.Mordell.piece492_q852`, `OAI.NumberTheory.Beal.Mordell.piece493_q852`, `OAI.NumberTheory.Beal.Mordell.piece494_q852`, `OAI.NumberTheory.Beal.Mordell.piece495_q852`, `OAI.NumberTheory.Beal.Mordell.piece496_q852`, `OAI.NumberTheory.Beal.Mordell.piece497_q852`, `OAI.NumberTheory.Beal.Mordell.piece498_q852`, `OAI.NumberTheory.Beal.Mordell.piece499_q852`, `OAI.NumberTheory.Beal.Mordell.piece500_q852`, `OAI.NumberTheory.Beal.Mordell.piece501_q852`, `OAI.NumberTheory.Beal.Mordell.piece502_q852`, `OAI.NumberTheory.Beal.Mordell.piece503_q852`, `OAI.NumberTheory.Beal.Mordell.piece504_q852`, `OAI.NumberTheory.Beal.Mordell.piece505_q852`, `OAI.NumberTheory.Beal.Mordell.piece506_q852`, `OAI.NumberTheory.Beal.Mordell.piece507_q852`, `OAI.NumberTheory.Beal.Mordell.piece508_q852`, `OAI.NumberTheory.Beal.Mordell.piece509_q852`, `OAI.NumberTheory.Beal.Mordell.piece510_q852`, `OAI.NumberTheory.Beal.Mordell.piece511_q852`, `OAI.NumberTheory.Beal.Mordell.piece512_q852`, `OAI.NumberTheory.Beal.Mordell.piece513_q852`, `OAI.NumberTheory.Beal.Mordell.piece514_q852`, `OAI.NumberTheory.Beal.Mordell.piece516_q852`, `OAI.NumberTheory.Beal.Mordell.piece517_q852`, `OAI.NumberTheory.Beal.Mordell.piece518_q852`, `OAI.NumberTheory.Beal.Mordell.piece519_q852`, `OAI.NumberTheory.Beal.Mordell.piece520_q852`, `OAI.NumberTheory.Beal.Mordell.piece521_q852`, `OAI.NumberTheory.Beal.Mordell.piece522_q852`, `OAI.NumberTheory.Beal.Mordell.piece523_q852`, `OAI.NumberTheory.Beal.Mordell.piece524_q852`, `OAI.NumberTheory.Beal.Mordell.piece525_q852`, `OAI.NumberTheory.Beal.Mordell.piece526_q852`, `OAI.NumberTheory.Beal.Mordell.piece527_q852`, `OAI.NumberTheory.Beal.Mordell.piece528_q852`, `OAI.NumberTheory.Beal.Mordell.piece529_q852`, `OAI.NumberTheory.Beal.Mordell.piece530_q852`, `OAI.NumberTheory.Beal.Mordell.piece531_q852`, `OAI.NumberTheory.Beal.Mordell.piece532_q852`, `OAI.NumberTheory.Beal.Mordell.piece533_q852`, `OAI.NumberTheory.Beal.Mordell.piece534_q852`, `OAI.NumberTheory.Beal.Mordell.piece535_q852`, `OAI.NumberTheory.Beal.Mordell.piece536_q852`, `OAI.NumberTheory.Beal.Mordell.piece537_q852`, `OAI.NumberTheory.Beal.Mordell.piece538_q852`, `OAI.NumberTheory.Beal.Mordell.piece539_q852`, `OAI.NumberTheory.Beal.Mordell.piece540_q852`, `OAI.NumberTheory.Beal.Mordell.piece541_q852`, `OAI.NumberTheory.Beal.Mordell.piece542_q852`, `OAI.NumberTheory.Beal.Mordell.piece543_q852`, `OAI.NumberTheory.Beal.Mordell.piece544_q852`, `OAI.NumberTheory.Beal.Mordell.piece545_q852`, `OAI.NumberTheory.Beal.Mordell.piece546_q852`, `OAI.NumberTheory.Beal.Mordell.piece547_q852`, `OAI.NumberTheory.Beal.Mordell.piece548_q852`, `OAI.NumberTheory.Beal.Mordell.piece549_q852`, `OAI.NumberTheory.Beal.Mordell.piece54_q852`, `OAI.NumberTheory.Beal.Mordell.piece550_q852`, `OAI.NumberTheory.Beal.Mordell.piece551_q852`, `OAI.NumberTheory.Beal.Mordell.piece552_q852`, `OAI.NumberTheory.Beal.Mordell.piece553_q852`, `OAI.NumberTheory.Beal.Mordell.piece554_q852`, `OAI.NumberTheory.Beal.Mordell.piece555_q852`, `OAI.NumberTheory.Beal.Mordell.piece556_q852`, `OAI.NumberTheory.Beal.Mordell.piece557_q852`, `OAI.NumberTheory.Beal.Mordell.piece558_q852`, `OAI.NumberTheory.Beal.Mordell.piece559_q852`, `OAI.NumberTheory.Beal.Mordell.piece560_q852`, `OAI.NumberTheory.Beal.Mordell.piece561_q852`, `OAI.NumberTheory.Beal.Mordell.piece562_q852`, `OAI.NumberTheory.Beal.Mordell.piece563_q852`, `OAI.NumberTheory.Beal.Mordell.piece564_q852`, `OAI.NumberTheory.Beal.Mordell.piece565_q852`, `OAI.NumberTheory.Beal.Mordell.piece566_q852`, `OAI.NumberTheory.Beal.Mordell.piece567_q852`, `OAI.NumberTheory.Beal.Mordell.piece568_q852`, `OAI.NumberTheory.Beal.Mordell.piece569_q852`, `OAI.NumberTheory.Beal.Mordell.piece56_q852`, `OAI.NumberTheory.Beal.Mordell.piece570_q852`, `OAI.NumberTheory.Beal.Mordell.piece571_q852`, `OAI.NumberTheory.Beal.Mordell.piece572_q852`, `OAI.NumberTheory.Beal.Mordell.piece573_q852`, `OAI.NumberTheory.Beal.Mordell.piece574_q852`, `OAI.NumberTheory.Beal.Mordell.piece575_q852`, `OAI.NumberTheory.Beal.Mordell.piece576_q852`, `OAI.NumberTheory.Beal.Mordell.piece577_q852`, `OAI.NumberTheory.Beal.Mordell.piece578_q852`, `OAI.NumberTheory.Beal.Mordell.piece579_q852`, `OAI.NumberTheory.Beal.Mordell.piece580_q852`, `OAI.NumberTheory.Beal.Mordell.piece581_q852`, `OAI.NumberTheory.Beal.Mordell.piece582_q852`, `OAI.NumberTheory.Beal.Mordell.piece583_q852`, `OAI.NumberTheory.Beal.Mordell.piece584_q852`, `OAI.NumberTheory.Beal.Mordell.piece585_q852`, `OAI.NumberTheory.Beal.Mordell.piece586_q852`, `OAI.NumberTheory.Beal.Mordell.piece587_q852`, `OAI.NumberTheory.Beal.Mordell.piece588_q852`, `OAI.NumberTheory.Beal.Mordell.piece589_q852`, `OAI.NumberTheory.Beal.Mordell.piece590_q852`, `OAI.NumberTheory.Beal.Mordell.piece591_q852`, `OAI.NumberTheory.Beal.Mordell.piece592_q852`, `OAI.NumberTheory.Beal.Mordell.piece593_q852`, `OAI.NumberTheory.Beal.Mordell.piece594_q852`, `OAI.NumberTheory.Beal.Mordell.piece595_q852`, `OAI.NumberTheory.Beal.Mordell.piece596_q852`, `OAI.NumberTheory.Beal.Mordell.piece597_q852`, `OAI.NumberTheory.Beal.Mordell.piece598_q852`, `OAI.NumberTheory.Beal.Mordell.piece599_q852`, `OAI.NumberTheory.Beal.Mordell.piece600_q852`, `OAI.NumberTheory.Beal.Mordell.piece601_q852`, `OAI.NumberTheory.Beal.Mordell.piece602_q852`, `OAI.NumberTheory.Beal.Mordell.piece603_q852`, `OAI.NumberTheory.Beal.Mordell.piece604_q852`, `OAI.NumberTheory.Beal.Mordell.piece605_q852`, `OAI.NumberTheory.Beal.Mordell.piece606_q852`, `OAI.NumberTheory.Beal.Mordell.piece607_q852`, `OAI.NumberTheory.Beal.Mordell.piece608_q852`, `OAI.NumberTheory.Beal.Mordell.piece609_q852`, `OAI.NumberTheory.Beal.Mordell.piece610_q852`, `OAI.NumberTheory.Beal.Mordell.piece611_q852`, `OAI.NumberTheory.Beal.Mordell.piece612_q852`, `OAI.NumberTheory.Beal.Mordell.piece613_q852`, `OAI.NumberTheory.Beal.Mordell.piece614_q852`, `OAI.NumberTheory.Beal.Mordell.piece615_q852`, `OAI.NumberTheory.Beal.Mordell.piece616_q852`, `OAI.NumberTheory.Beal.Mordell.piece617_q852`, `OAI.NumberTheory.Beal.Mordell.piece618_q852`, `OAI.NumberTheory.Beal.Mordell.piece619_q852`, `OAI.NumberTheory.Beal.Mordell.piece620_q852`, `OAI.NumberTheory.Beal.Mordell.piece621_q852`, `OAI.NumberTheory.Beal.Mordell.piece622_q852`, `OAI.NumberTheory.Beal.Mordell.piece623_q852`, `OAI.NumberTheory.Beal.Mordell.piece624_q852`, `OAI.NumberTheory.Beal.Mordell.piece625_q852`, `OAI.NumberTheory.Beal.Mordell.piece626_q852`, `OAI.NumberTheory.Beal.Mordell.piece627_q852`, `OAI.NumberTheory.Beal.Mordell.piece628_q852`, `OAI.NumberTheory.Beal.Mordell.piece629_q852`, `OAI.NumberTheory.Beal.Mordell.piece630_q852`, `OAI.NumberTheory.Beal.Mordell.piece631_q852`, `OAI.NumberTheory.Beal.Mordell.piece633_q852`, `OAI.NumberTheory.Beal.Mordell.piece634_q852`, `OAI.NumberTheory.Beal.Mordell.piece635_q852`, `OAI.NumberTheory.Beal.Mordell.piece636_q852`, `OAI.NumberTheory.Beal.Mordell.piece637_q852`, `OAI.NumberTheory.Beal.Mordell.piece638_q852`, `OAI.NumberTheory.Beal.Mordell.piece639_q852`, `OAI.NumberTheory.Beal.Mordell.piece640_q852`, `OAI.NumberTheory.Beal.Mordell.piece641_q852`, `OAI.NumberTheory.Beal.Mordell.piece642_q852`, `OAI.NumberTheory.Beal.Mordell.piece643_q852`, `OAI.NumberTheory.Beal.Mordell.piece644_q852`, `OAI.NumberTheory.Beal.Mordell.piece645_q852`, `OAI.NumberTheory.Beal.Mordell.piece646_q852`, `OAI.NumberTheory.Beal.Mordell.piece647_q852`, `OAI.NumberTheory.Beal.Mordell.piece648_q852`, `OAI.NumberTheory.Beal.Mordell.piece649_q852`, `OAI.NumberTheory.Beal.Mordell.piece650_q852`, `OAI.NumberTheory.Beal.Mordell.piece651_q852`, `OAI.NumberTheory.Beal.Mordell.piece652_q852`, `OAI.NumberTheory.Beal.Mordell.piece653_q852`, `OAI.NumberTheory.Beal.Mordell.piece654_q852`, `OAI.NumberTheory.Beal.Mordell.piece655_q852`, `OAI.NumberTheory.Beal.Mordell.piece656_q852`, `OAI.NumberTheory.Beal.Mordell.piece657_q852`, `OAI.NumberTheory.Beal.Mordell.piece658_q852`, `OAI.NumberTheory.Beal.Mordell.piece659_q852`, `OAI.NumberTheory.Beal.Mordell.piece660_q852`, `OAI.NumberTheory.Beal.Mordell.piece661_q852`, `OAI.NumberTheory.Beal.Mordell.piece662_q852`, `OAI.NumberTheory.Beal.Mordell.piece663_q852`, `OAI.NumberTheory.Beal.Mordell.piece664_q852`, `OAI.NumberTheory.Beal.Mordell.piece665_q852`, `OAI.NumberTheory.Beal.Mordell.piece666_q852`, `OAI.NumberTheory.Beal.Mordell.piece667_q852`, `OAI.NumberTheory.Beal.Mordell.piece668_q852`, `OAI.NumberTheory.Beal.Mordell.piece669_q852`, `OAI.NumberTheory.Beal.Mordell.piece670_q852`, `OAI.NumberTheory.Beal.Mordell.piece671_q852`, `OAI.NumberTheory.Beal.Mordell.piece672_q852`, `OAI.NumberTheory.Beal.Mordell.piece673_q852`, `OAI.NumberTheory.Beal.Mordell.piece674_q852`, `OAI.NumberTheory.Beal.Mordell.piece675_q852`, `OAI.NumberTheory.Beal.Mordell.piece676_q852`, `OAI.NumberTheory.Beal.Mordell.piece677_q852`, `OAI.NumberTheory.Beal.Mordell.piece678_q852`, `OAI.NumberTheory.Beal.Mordell.piece679_q852`, `OAI.NumberTheory.Beal.Mordell.piece680_q852`, `OAI.NumberTheory.Beal.Mordell.piece681_q852`, `OAI.NumberTheory.Beal.Mordell.piece682_q852`, `OAI.NumberTheory.Beal.Mordell.piece683_q852`, `OAI.NumberTheory.Beal.Mordell.piece684_q852`, `OAI.NumberTheory.Beal.Mordell.piece685_q852`, `OAI.NumberTheory.Beal.Mordell.piece686_q852`, `OAI.NumberTheory.Beal.Mordell.piece687_q852`, `OAI.NumberTheory.Beal.Mordell.piece688_q852`, `OAI.NumberTheory.Beal.Mordell.piece689_q852`, `OAI.NumberTheory.Beal.Mordell.piece68_q852`, `OAI.NumberTheory.Beal.Mordell.piece690_q852`, `OAI.NumberTheory.Beal.Mordell.piece691_q852`, `OAI.NumberTheory.Beal.Mordell.piece692_q852`, `OAI.NumberTheory.Beal.Mordell.piece693_q852`, `OAI.NumberTheory.Beal.Mordell.piece694_q852`, `OAI.NumberTheory.Beal.Mordell.piece695_q852`, `OAI.NumberTheory.Beal.Mordell.piece696_q852`, `OAI.NumberTheory.Beal.Mordell.piece697_q852`, `OAI.NumberTheory.Beal.Mordell.piece698_q852`, `OAI.NumberTheory.Beal.Mordell.piece699_q852`, `OAI.NumberTheory.Beal.Mordell.piece69_q852`, `OAI.NumberTheory.Beal.Mordell.piece700_q852`, `OAI.NumberTheory.Beal.Mordell.piece701_q852`, `OAI.NumberTheory.Beal.Mordell.piece702_q852`, `OAI.NumberTheory.Beal.Mordell.piece703_q852`, `OAI.NumberTheory.Beal.Mordell.piece704_q852`, `OAI.NumberTheory.Beal.Mordell.piece705_q852`, `OAI.NumberTheory.Beal.Mordell.piece706_q852`, `OAI.NumberTheory.Beal.Mordell.piece707_q852`, `OAI.NumberTheory.Beal.Mordell.piece708_q852`, `OAI.NumberTheory.Beal.Mordell.piece709_q852`, `OAI.NumberTheory.Beal.Mordell.piece70_q852`, `OAI.NumberTheory.Beal.Mordell.piece710_q852`, `OAI.NumberTheory.Beal.Mordell.piece711_q852`, `OAI.NumberTheory.Beal.Mordell.piece712_q852`, `OAI.NumberTheory.Beal.Mordell.piece713_q852`, `OAI.NumberTheory.Beal.Mordell.piece714_q852`, `OAI.NumberTheory.Beal.Mordell.piece715_q852`, `OAI.NumberTheory.Beal.Mordell.piece716_q852`, `OAI.NumberTheory.Beal.Mordell.piece718_q852`, `OAI.NumberTheory.Beal.Mordell.piece719_q852`, `OAI.NumberTheory.Beal.Mordell.piece71_q852`, `OAI.NumberTheory.Beal.Mordell.piece720_q852`, `OAI.NumberTheory.Beal.Mordell.piece721_q852`, `OAI.NumberTheory.Beal.Mordell.piece722_q852`, `OAI.NumberTheory.Beal.Mordell.piece723_q852`, `OAI.NumberTheory.Beal.Mordell.piece724_q852`, `OAI.NumberTheory.Beal.Mordell.piece726_q852`, `OAI.NumberTheory.Beal.Mordell.piece727_q852`, `OAI.NumberTheory.Beal.Mordell.piece728_q852`, `OAI.NumberTheory.Beal.Mordell.piece729_q852`, `OAI.NumberTheory.Beal.Mordell.piece72_q852`, `OAI.NumberTheory.Beal.Mordell.piece730_q852`, `OAI.NumberTheory.Beal.Mordell.piece732_q852`, `OAI.NumberTheory.Beal.Mordell.piece733_q852`, `OAI.NumberTheory.Beal.Mordell.piece734_q852`, `OAI.NumberTheory.Beal.Mordell.piece735_q852`, `OAI.NumberTheory.Beal.Mordell.piece736_q852`, `OAI.NumberTheory.Beal.Mordell.piece737_q852`, `OAI.NumberTheory.Beal.Mordell.piece738_q852`, `OAI.NumberTheory.Beal.Mordell.piece739_q852`, `OAI.NumberTheory.Beal.Mordell.piece740_q852`, `OAI.NumberTheory.Beal.Mordell.piece741_q852`, `OAI.NumberTheory.Beal.Mordell.piece742_q852`, `OAI.NumberTheory.Beal.Mordell.piece743_q852`, `OAI.NumberTheory.Beal.Mordell.piece744_q852`, `OAI.NumberTheory.Beal.Mordell.piece745_q852`, `OAI.NumberTheory.Beal.Mordell.piece746_q852`, `OAI.NumberTheory.Beal.Mordell.piece747_q852`, `OAI.NumberTheory.Beal.Mordell.piece748_q852`, `OAI.NumberTheory.Beal.Mordell.piece749_q852`, `OAI.NumberTheory.Beal.Mordell.piece750_q852`, `OAI.NumberTheory.Beal.Mordell.piece751_q852`, `OAI.NumberTheory.Beal.Mordell.piece752_q852`, `OAI.NumberTheory.Beal.Mordell.piece753_q852`, `OAI.NumberTheory.Beal.Mordell.piece754_q852`, `OAI.NumberTheory.Beal.Mordell.piece755_q852`, `OAI.NumberTheory.Beal.Mordell.piece756_q852`, `OAI.NumberTheory.Beal.Mordell.piece757_q852`, `OAI.NumberTheory.Beal.Mordell.piece758_q852`, `OAI.NumberTheory.Beal.Mordell.piece759_q852`, `OAI.NumberTheory.Beal.Mordell.piece760_q852`, `OAI.NumberTheory.Beal.Mordell.piece761_q852`, `OAI.NumberTheory.Beal.Mordell.piece762_q852`, `OAI.NumberTheory.Beal.Mordell.piece763_q852`, `OAI.NumberTheory.Beal.Mordell.piece764_q852`, `OAI.NumberTheory.Beal.Mordell.piece765_q852`, `OAI.NumberTheory.Beal.Mordell.piece766_q852`, `OAI.NumberTheory.Beal.Mordell.piece767_q852`, `OAI.NumberTheory.Beal.Mordell.piece768_q852`, `OAI.NumberTheory.Beal.Mordell.piece769_q852`, `OAI.NumberTheory.Beal.Mordell.piece76_q852`, `OAI.NumberTheory.Beal.Mordell.piece770_q852`, `OAI.NumberTheory.Beal.Mordell.piece771_q852`, `OAI.NumberTheory.Beal.Mordell.piece772_q852`, `OAI.NumberTheory.Beal.Mordell.piece773_q852`, `OAI.NumberTheory.Beal.Mordell.piece774_q852`, `OAI.NumberTheory.Beal.Mordell.piece775_q852`, `OAI.NumberTheory.Beal.Mordell.piece776_q852`, `OAI.NumberTheory.Beal.Mordell.piece777_q852`, `OAI.NumberTheory.Beal.Mordell.piece778_q852`, `OAI.NumberTheory.Beal.Mordell.piece779_q852`, `OAI.NumberTheory.Beal.Mordell.piece77_q852`, `OAI.NumberTheory.Beal.Mordell.piece780_q852`, `OAI.NumberTheory.Beal.Mordell.piece781_q852`, `OAI.NumberTheory.Beal.Mordell.piece782_q852`, `OAI.NumberTheory.Beal.Mordell.piece783_q852`, `OAI.NumberTheory.Beal.Mordell.piece784_q852`, `OAI.NumberTheory.Beal.Mordell.piece785_q852`, `OAI.NumberTheory.Beal.Mordell.piece786_q852`, `OAI.NumberTheory.Beal.Mordell.piece787_q852`, `OAI.NumberTheory.Beal.Mordell.piece788_q852`, `OAI.NumberTheory.Beal.Mordell.piece789_q852`, `OAI.NumberTheory.Beal.Mordell.piece78_q852`, `OAI.NumberTheory.Beal.Mordell.piece790_q852`, `OAI.NumberTheory.Beal.Mordell.piece791_q852`, `OAI.NumberTheory.Beal.Mordell.piece792_q852`, `OAI.NumberTheory.Beal.Mordell.piece793_q852`, `OAI.NumberTheory.Beal.Mordell.piece794_q852`, `OAI.NumberTheory.Beal.Mordell.piece795_q852`, `OAI.NumberTheory.Beal.Mordell.piece796_q852`, `OAI.NumberTheory.Beal.Mordell.piece797_q852`, `OAI.NumberTheory.Beal.Mordell.piece798_q852`, `OAI.NumberTheory.Beal.Mordell.piece799_q852`, `OAI.NumberTheory.Beal.Mordell.piece79_q852`, `OAI.NumberTheory.Beal.Mordell.piece800_q852`, `OAI.NumberTheory.Beal.Mordell.piece801_q852`, `OAI.NumberTheory.Beal.Mordell.piece802_q852`, `OAI.NumberTheory.Beal.Mordell.piece803_q852`, `OAI.NumberTheory.Beal.Mordell.piece804_q852`, `OAI.NumberTheory.Beal.Mordell.piece805_q852`, `OAI.NumberTheory.Beal.Mordell.piece806_q852`, `OAI.NumberTheory.Beal.Mordell.piece808_q852`, `OAI.NumberTheory.Beal.Mordell.piece809_q852`, `OAI.NumberTheory.Beal.Mordell.piece810_q852`, `OAI.NumberTheory.Beal.Mordell.piece811_q852`, `OAI.NumberTheory.Beal.Mordell.piece812_q852`, `OAI.NumberTheory.Beal.Mordell.piece813_q852`, `OAI.NumberTheory.Beal.Mordell.piece814_q852`, `OAI.NumberTheory.Beal.Mordell.piece815_q852`, `OAI.NumberTheory.Beal.Mordell.piece816_q852`, `OAI.NumberTheory.Beal.Mordell.piece817_q852`, `OAI.NumberTheory.Beal.Mordell.piece818_q852`, `OAI.NumberTheory.Beal.Mordell.piece819_q852`, `OAI.NumberTheory.Beal.Mordell.piece820_q852`, `OAI.NumberTheory.Beal.Mordell.piece821_q852`, `OAI.NumberTheory.Beal.Mordell.piece822_q852`, `OAI.NumberTheory.Beal.Mordell.piece823_q852`, `OAI.NumberTheory.Beal.Mordell.piece824_q852`, `OAI.NumberTheory.Beal.Mordell.piece825_q852`, `OAI.NumberTheory.Beal.Mordell.piece826_q852`, `OAI.NumberTheory.Beal.Mordell.piece827_q852`, `OAI.NumberTheory.Beal.Mordell.piece828_q852`, `OAI.NumberTheory.Beal.Mordell.piece829_q852`, `OAI.NumberTheory.Beal.Mordell.piece830_q852`, `OAI.NumberTheory.Beal.Mordell.piece831_q852`, `OAI.NumberTheory.Beal.Mordell.piece832_q852`, `OAI.NumberTheory.Beal.Mordell.piece833_q852`, `OAI.NumberTheory.Beal.Mordell.piece834_q852`, `OAI.NumberTheory.Beal.Mordell.piece835_q852`, `OAI.NumberTheory.Beal.Mordell.piece836_q852`, `OAI.NumberTheory.Beal.Mordell.piece837_q852`, `OAI.NumberTheory.Beal.Mordell.piece838_q852`, `OAI.NumberTheory.Beal.Mordell.piece839_q852`, `OAI.NumberTheory.Beal.Mordell.piece83_q852`, `OAI.NumberTheory.Beal.Mordell.piece840_q852`, `OAI.NumberTheory.Beal.Mordell.piece842_q852`, `OAI.NumberTheory.Beal.Mordell.piece843_q852`, `OAI.NumberTheory.Beal.Mordell.piece844_q852`, `OAI.NumberTheory.Beal.Mordell.piece846_q852`, `OAI.NumberTheory.Beal.Mordell.piece847_q852`, `OAI.NumberTheory.Beal.Mordell.piece848_q852`, `OAI.NumberTheory.Beal.Mordell.piece849_q852`, `OAI.NumberTheory.Beal.Mordell.piece850_q852`, `OAI.NumberTheory.Beal.Mordell.piece851_q852`, `OAI.NumberTheory.Beal.Mordell.piece852_q852`, `OAI.NumberTheory.Beal.Mordell.piece853_q852`, `OAI.NumberTheory.Beal.Mordell.piece854_q852`, `OAI.NumberTheory.Beal.Mordell.piece855_q852`, `OAI.NumberTheory.Beal.Mordell.piece856_q852`, `OAI.NumberTheory.Beal.Mordell.piece857_q852`, `OAI.NumberTheory.Beal.Mordell.piece858_q852`, `OAI.NumberTheory.Beal.Mordell.piece859_q852`, `OAI.NumberTheory.Beal.Mordell.piece860_q852`, `OAI.NumberTheory.Beal.Mordell.piece861_q852`, `OAI.NumberTheory.Beal.Mordell.piece862_q852`, `OAI.NumberTheory.Beal.Mordell.piece863_q852`, `OAI.NumberTheory.Beal.Mordell.piece864_q852`, `OAI.NumberTheory.Beal.Mordell.piece870_q852`, `OAI.NumberTheory.Beal.Mordell.piece871_q852`, `OAI.NumberTheory.Beal.Mordell.piece872_q852`, `OAI.NumberTheory.Beal.Mordell.piece873_q852`, `OAI.NumberTheory.Beal.Mordell.piece874_q852`, `OAI.NumberTheory.Beal.Mordell.piece875_q852`, `OAI.NumberTheory.Beal.Mordell.piece877_q852`, `OAI.NumberTheory.Beal.Mordell.piece878_q852`, `OAI.NumberTheory.Beal.Mordell.piece879_q852`, `OAI.NumberTheory.Beal.Mordell.piece87_q852`, `OAI.NumberTheory.Beal.Mordell.piece880_q852`, `OAI.NumberTheory.Beal.Mordell.piece881_q852`, `OAI.NumberTheory.Beal.Mordell.piece882_q852`, `OAI.NumberTheory.Beal.Mordell.piece883_q852`, `OAI.NumberTheory.Beal.Mordell.piece884_q852`, `OAI.NumberTheory.Beal.Mordell.piece885_q852`, `OAI.NumberTheory.Beal.Mordell.piece886_q852`, `OAI.NumberTheory.Beal.Mordell.piece887_q852`, `OAI.NumberTheory.Beal.Mordell.piece888_q852`, `OAI.NumberTheory.Beal.Mordell.piece889_q852`, `OAI.NumberTheory.Beal.Mordell.piece890_q852`, `OAI.NumberTheory.Beal.Mordell.piece891_q852`, `OAI.NumberTheory.Beal.Mordell.piece892_q852`, `OAI.NumberTheory.Beal.Mordell.piece894_q852`, `OAI.NumberTheory.Beal.Mordell.piece896_q852`, `OAI.NumberTheory.Beal.Mordell.piece897_q852`, `OAI.NumberTheory.Beal.Mordell.piece898_q852`, `OAI.NumberTheory.Beal.Mordell.piece899_q852`, `OAI.NumberTheory.Beal.Mordell.piece900_q852`, `OAI.NumberTheory.Beal.Mordell.piece901_q852`, `OAI.NumberTheory.Beal.Mordell.piece902_q852`, `OAI.NumberTheory.Beal.Mordell.piece903_q852`, `OAI.NumberTheory.Beal.Mordell.piece905_q852`, `OAI.NumberTheory.Beal.Mordell.piece907_q852`, `OAI.NumberTheory.Beal.Mordell.piece908_q852`, `OAI.NumberTheory.Beal.Mordell.piece909_q852`, `OAI.NumberTheory.Beal.Mordell.piece90_q852`, `OAI.NumberTheory.Beal.Mordell.piece910_q852`, `OAI.NumberTheory.Beal.Mordell.piece912_q852`, `OAI.NumberTheory.Beal.Mordell.piece914_q852`, `OAI.NumberTheory.Beal.Mordell.piece91_q852`, `OAI.NumberTheory.Beal.Mordell.piece95_q852`, `OAI.NumberTheory.Beal.Mordell.piece96_q852`, `OAI.NumberTheory.Beal.Mordell.piece97_q852`, `OAI.NumberTheory.Beal.Mordell.piece98_q852`, `OAI.NumberTheory.Beal.Mordell.piece99_q852`, `OAI.NumberTheory.Beal.Mordell.piece9_q852`, `OAI_NumberTheory_Beal_NeutralSubstitution_selection_q852`, `OAI.NumberTheory.Beal.Pair.exclude_q852`, `OAI.NumberTheory.Beal.SpectralBound.bound_q852`, `OAI.NumberTheory.Beal.conjecture_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep_q852` and `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep_q852`.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory at commit d8a83e9

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Continuous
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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.MinMax
import Mathlib.Order.Northcott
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
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop
import Definitions.hex_c5.hex_bb.Def_OAIQ852BL000
import Definitions.hex_b1.hex_67.Def_OAIQ852BL001
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Definitions.hex_6a.hex_1f.Def_OAIQ852BL003
import Definitions.hex_85.hex_88.Def_OAIQ852BL004

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalPackPositive
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Pack

open Multiset

/-! ### Digit lemmas -/

/-! ### Unsigned polynomials -/

def P.terms : P → Multiset Mono
  | .zero => 0
  | .var i => {{i}}
  | .num k => replicate k 0
  | .add p q => p.terms + q.terms
  | .mul p q => p.terms.bind fun m => q.terms.map (m + ·)

/-! ### Packing steps -/

def Band.fits (b : Band) (ℓ : ℕ) (m : Mono) : Prop :=
  b.lower ℓ ≤ wt b.w m ∧ wt b.w m < b.lower ℓ + b.width

/-! ### Soundness of the comparison -/

end OAI.NumberTheory.Beal.Klein.Pack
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

/-- Congruence by X, with weight g. -/
def cong (X : Mat ℝ) (g : ℝ) (M : Mat ℝ) :=
  (X.transpose * M * X).scale g

def dual (X : Mat ℝ) (g : ℝ) (w : Vec ℝ) :=
  (X.transpose.mulVec w).scale g

/-! ### Quartic tensor under basis change -/

/-! ### Specializing to the Klein tensor -/

namespace Phys

@[reducible] noncomputable def ec5179_11427_1_12 :
    Real → OAI.NumberTheory.Beal.Klein.Vec Real → OAI.NumberTheory.Beal.Klein.Vec Real :=
  @OAI.NumberTheory.Beal.Klein.Vec.scale Real Real.instMul

end Phys
end OAI.NumberTheory.Beal.Klein
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalFrames
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frame formulas for the physical model

Polynomial identities by Kronecker packing.

-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Phys

open Pack

def mainPlan (d : ℕ) : Plan :=
  ⟨[deg d, skip [1], deg 44, deg 44, skip [3,0,1,1]], 2^80⟩

@[reducible] noncomputable def ec56534_1331_1_0 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 3888))

@[reducible] noncomputable def ec56534_1331_1_1 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 5))

@[reducible] noncomputable def ec56534_1331_1_2 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec56534_1331_1_3 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 36))

@[reducible] noncomputable def ec56534_1331_1_4 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec56534_1331_1_5 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 3))

@[reducible] noncomputable def ec56534_1331_1_6 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))

@[reducible] noncomputable def ec56534_1331_1_7 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 3))

@[reducible] noncomputable def ec56534_1331_1_8 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1))

@[reducible] noncomputable def ec56534_1331_1_9 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 324))

@[reducible] noncomputable def ec56534_1331_1_10 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 10))

@[reducible] noncomputable def ec56534_1331_1_11 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec56534_1331_1_12 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 2))

@[reducible] noncomputable def ec56534_1331_1_13 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4))

@[reducible] noncomputable def ec56534_1331_1_14 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4))

@[reducible] noncomputable def ec56534_1331_1_15 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 27))

@[reducible] noncomputable def ec56534_1331_1_16 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1944))

@[reducible] noncomputable def ec56534_1331_1_17 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 3))

@[reducible] noncomputable def ec56534_1331_1_18 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))

@[reducible] noncomputable def ec56534_1331_1_19 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 18))

@[reducible] noncomputable def ec56534_1331_1_20 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))

@[reducible] noncomputable def ec56534_1331_1_21 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))

@[reducible] noncomputable def ec56534_1331_1_22 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 18)))

@[reducible] noncomputable def ec56534_1331_1_23 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 7)))

@[reducible] noncomputable def ec56534_1331_1_24 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 2)))

@[reducible] noncomputable def ec56534_1331_1_26 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.divN (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1)) (nat_lit 1))

@[reducible] noncomputable def ec56534_1331_1_28 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.divN (OAI.NumberTheory.Beal.Klein.Pack.E.neg OAI.NumberTheory.Beal.Klein.Pack.E.radical) (nat_lit 35))

@[reducible] noncomputable def ec56534_1331_1_29 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.divN (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1))) (nat_lit 5)

@[reducible] noncomputable def ec56534_1331_1_30 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_17 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec56534_1331_1_32 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_13 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec56534_1331_1_34 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_2 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4))

@[reducible] noncomputable def ec56534_1331_1_35 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_12 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec56534_1331_1_38 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_35

@[reducible] noncomputable def ec56534_1331_1_39 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_7 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0)))

@[reducible] noncomputable def ec56534_1331_1_40 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_12 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0)))

@[reducible] noncomputable def ec56534_1331_1_41 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_2 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 3)))

@[reducible] noncomputable def ec56534_1331_1_42 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0)))

@[reducible] noncomputable def ec56534_1331_1_43 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_29

@[reducible] noncomputable def ec56534_1331_1_44 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_13 ec56534_1331_1_29

@[reducible] noncomputable def ec56534_1331_1_45 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_6 ec56534_1331_1_31

@[reducible] noncomputable def ec56534_1331_1_46 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_11 ec56534_1331_1_31

@[reducible] noncomputable def ec56534_1331_1_47 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_5 ec56534_1331_1_36

@[reducible] noncomputable def ec56534_1331_1_48 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_21 ec56534_1331_1_31

@[reducible] noncomputable def ec56534_1331_1_49 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_21 ec56534_1331_1_37

@[reducible] noncomputable def ec56534_1331_1_50 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_14 ec56534_1331_1_36

@[reducible] noncomputable def ec56534_1331_1_51 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_11 ec56534_1331_1_36

@[reducible] noncomputable def ec56534_1331_1_52 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_34 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4))

@[reducible] noncomputable def ec56534_1331_1_53 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_14 ec56534_1331_1_31

@[reducible] noncomputable def ec56534_1331_1_54 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_12 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 3))

@[reducible] noncomputable def ec56534_1331_1_55 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_6 ec56534_1331_1_37

@[reducible] noncomputable def ec56534_1331_1_56 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_12 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 3))) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4))

@[reducible] noncomputable def ec56534_1331_1_57 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_12 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4))) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec56534_1331_1_58 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_39 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4))

@[reducible] noncomputable def ec56534_1331_1_59 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_5 ec56534_1331_1_31

@[reducible] noncomputable def ec56534_1331_1_60 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_38 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4))

@[reducible] noncomputable def ec56534_1331_1_61 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_17 ec56534_1331_1_29

@[reducible] noncomputable def ec56534_1331_1_62 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_57

@[reducible] noncomputable def ec56534_1331_1_63 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_59

@[reducible] noncomputable def ec56534_1331_1_64 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_45

@[reducible] noncomputable def ec56534_1331_1_65 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_56

@[reducible] noncomputable def ec56534_1331_1_66 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_46

@[reducible] noncomputable def ec56534_1331_1_67 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_54

@[reducible] noncomputable def ec56534_1331_1_68 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_40 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1)))

@[reducible] noncomputable def ec56534_1331_1_69 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_53

@[reducible] noncomputable def ec56534_1331_1_70 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_12 ec56534_1331_1_29)

@[reducible] noncomputable def ec56534_1331_1_71 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_55

@[reducible] noncomputable def ec56534_1331_1_72 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_49

@[reducible] noncomputable def ec56534_1331_1_73 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_48

@[reducible] noncomputable def ec56534_1331_1_74 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_58 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4))

@[reducible] noncomputable def ec56534_1331_1_75 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_7 ec56534_1331_1_45)

@[reducible] noncomputable def ec56534_1331_1_76 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_42 ec56534_1331_1_30)

@[reducible] noncomputable def ec56534_1331_1_77 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 ec56534_1331_1_29) ec56534_1331_1_30)

@[reducible] noncomputable def ec56534_1331_1_78 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_7 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))) ec56534_1331_1_48)

@[reducible] noncomputable def ec56534_1331_1_79 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_75 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1)))

@[reducible] noncomputable def ec56534_1331_1_81 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_76 ec56534_1331_1_32

@[reducible] noncomputable def ec56534_1331_1_82 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_66 ec56534_1331_1_59)

@[reducible] noncomputable def ec56534_1331_1_83 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_63 ec56534_1331_1_53)

@[reducible] noncomputable def ec56534_1331_1_84 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_69 ec56534_1331_1_46)

@[reducible] noncomputable def ec56534_1331_1_85 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_13 ec56534_1331_1_81

@[reducible] noncomputable def ec56534_1331_1_86 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_42 ec56534_1331_1_61) ec56534_1331_1_32

@[reducible] noncomputable def ec56534_1331_1_87 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_77 ec56534_1331_1_32

@[reducible] noncomputable def ec56534_1331_1_88 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_17 ec56534_1331_1_81

@[reducible] noncomputable def ec56534_1331_1_89 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_76 ec56534_1331_1_44

@[reducible] noncomputable def ec56534_1331_1_90 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 ec56534_1331_1_81)

@[reducible] noncomputable def ec56534_1331_1_91 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_42 (ec56534_1331_1_17 ec56534_1331_1_35)) ec56534_1331_1_44

@[reducible] noncomputable def ec56534_1331_1_92 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_77 (ec56534_1331_1_13 ec56534_1331_1_35)

@[reducible] noncomputable def ec56534_1331_1_93 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 ec56534_1331_1_35) ec56534_1331_1_61) ec56534_1331_1_32

@[reducible] noncomputable def ec56534_1331_1_94 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 ec56534_1331_1_46) (ec56534_1331_1_17 ec56534_1331_1_56)) (ec56534_1331_1_13 ec56534_1331_1_59)

@[reducible] noncomputable def ec56534_1331_1_95 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 ec56534_1331_1_53) (ec56534_1331_1_17 ec56534_1331_1_59)) (ec56534_1331_1_13 ec56534_1331_1_57)

@[reducible] noncomputable def ec56534_1331_1_96 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 ec56534_1331_1_54) (ec56534_1331_1_17 ec56534_1331_1_46)) (ec56534_1331_1_13 ec56534_1331_1_53)

@[reducible] noncomputable def ec56534_1331_1_97 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_95

@[reducible] noncomputable def ec56534_1331_1_98 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_96

@[reducible] noncomputable def ec56534_1331_1_99 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_94

@[reducible] noncomputable def ec56534_1331_1_100 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.divN (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_11 ec56534_1331_1_37) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 3))) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_5 ec56534_1331_1_37) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4)))) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_14 ec56534_1331_1_37) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))))) (nat_lit 2)

@[reducible] noncomputable def ec56534_1331_1_101 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow ec56534_1331_1_100

@[reducible] noncomputable def ec56534_1331_1_102 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow ec56534_1331_1_95 ec56534_1331_1_31

@[reducible] noncomputable def ec56534_1331_1_103 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow ec56534_1331_1_96 ec56534_1331_1_31

@[reducible] noncomputable def ec56534_1331_1_104 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow ec56534_1331_1_94 ec56534_1331_1_31

@[reducible] noncomputable def ec56534_1331_1_105 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_101 ec56534_1331_1_33

@[reducible] noncomputable def ec56534_1331_1_106 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_101 ec56534_1331_1_25

@[reducible] noncomputable def ec56534_1331_1_107 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_101 ec56534_1331_1_37

@[reducible] noncomputable def ec56534_1331_1_108 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_101 ec56534_1331_1_27

@[reducible] noncomputable def ec56534_1331_1_109 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_101 ec56534_1331_1_36

@[reducible] noncomputable def ec56534_1331_1_110 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_101 (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))

@[reducible] noncomputable def ec56534_1331_1_111 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_101 ec56534_1331_1_31

@[reducible] noncomputable def ec56534_1331_1_112 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_10 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))) ec56534_1331_1_59) ec56534_1331_1_53) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_1 (ec56534_1331_1_11 ec56534_1331_1_27)) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4))) ec56534_1331_1_47)

@[reducible] noncomputable def ec56534_1331_1_113 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_10 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 3))) ec56534_1331_1_53) ec56534_1331_1_46) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_1 (ec56534_1331_1_5 ec56534_1331_1_27)) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))) ec56534_1331_1_50)

@[reducible] noncomputable def ec56534_1331_1_114 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_10 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4))) ec56534_1331_1_46) ec56534_1331_1_59) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_1 (ec56534_1331_1_14 ec56534_1331_1_27)) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 3))) ec56534_1331_1_51)

@[reducible] noncomputable def ec56534_1331_1_115 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_112

@[reducible] noncomputable def ec56534_1331_1_116 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_114

@[reducible] noncomputable def ec56534_1331_1_117 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_113

@[reducible] noncomputable def ec56534_1331_1_118 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 ec56534_1331_1_87) ec56534_1331_1_88) ec56534_1331_1_85

@[reducible] noncomputable def ec56534_1331_1_119 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_90 (ec56534_1331_1_17 ec56534_1331_1_86)) ec56534_1331_1_85

@[reducible] noncomputable def ec56534_1331_1_120 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_1 ec56534_1331_1_46) ec56534_1331_1_59) ec56534_1331_1_53) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_51 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 4))) (OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_47 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2)))) (OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_50 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 3))))

@[reducible] noncomputable def ec56534_1331_1_121 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_90 ec56534_1331_1_88) (ec56534_1331_1_13 ec56534_1331_1_89)

@[reducible] noncomputable def ec56534_1331_1_122 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow ec56534_1331_1_120

@[reducible] noncomputable def ec56534_1331_1_123 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_122 ec56534_1331_1_36

@[reducible] noncomputable def ec56534_1331_1_124 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 ec56534_1331_1_89) ec56534_1331_1_88) (ec56534_1331_1_13 ec56534_1331_1_92)

@[reducible] noncomputable def ec56534_1331_1_125 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_122 ec56534_1331_1_27

@[reducible] noncomputable def ec56534_1331_1_126 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_122 ec56534_1331_1_31

@[reducible] noncomputable def ec56534_1331_1_127 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_90 (ec56534_1331_1_17 ec56534_1331_1_91)) (ec56534_1331_1_13 ec56534_1331_1_86)

@[reducible] noncomputable def ec56534_1331_1_128 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_122 ec56534_1331_1_37

@[reducible] noncomputable def ec56534_1331_1_129 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 ec56534_1331_1_93) (ec56534_1331_1_17 ec56534_1331_1_87)) ec56534_1331_1_85

@[reducible] noncomputable def ec56534_1331_1_130 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_122 ec56534_1331_1_25

@[reducible] noncomputable def ec56534_1331_1_131 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 ec56534_1331_1_121) (ec56534_1331_1_17 ec56534_1331_1_119)) (ec56534_1331_1_13 ec56534_1331_1_124))

@[reducible] noncomputable def ec56534_1331_1_132 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 ec56534_1331_1_118) (ec56534_1331_1_17 ec56534_1331_1_127)) (ec56534_1331_1_13 ec56534_1331_1_119))

@[reducible] noncomputable def ec56534_1331_1_133 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 ec56534_1331_1_129) (ec56534_1331_1_17 ec56534_1331_1_118)) (ec56534_1331_1_13 ec56534_1331_1_121))

@[reducible] noncomputable def ec56534_1331_1_134 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_115 (ec56534_1331_1_82 (ec56534_1331_1_69 ec56534_1331_1_56))) (ec56534_1331_1_117 (ec56534_1331_1_84 (ec56534_1331_1_67 ec56534_1331_1_59)))) (ec56534_1331_1_116 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_67 ec56534_1331_1_56) (ec56534_1331_1_66 ec56534_1331_1_46)))

@[reducible] noncomputable def ec56534_1331_1_135 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_115 (ec56534_1331_1_83 (ec56534_1331_1_62 ec56534_1331_1_46))) (ec56534_1331_1_117 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_62 ec56534_1331_1_54) (ec56534_1331_1_69 ec56534_1331_1_53)))) (ec56534_1331_1_116 (ec56534_1331_1_84 (ec56534_1331_1_63 ec56534_1331_1_54)))

@[reducible] noncomputable def ec56534_1331_1_136 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_115 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_65 ec56534_1331_1_57) (ec56534_1331_1_63 ec56534_1331_1_59))) (ec56534_1331_1_117 (ec56534_1331_1_83 (ec56534_1331_1_66 ec56534_1331_1_57)))) (ec56534_1331_1_116 (ec56534_1331_1_82 (ec56534_1331_1_65 ec56534_1331_1_53)))

@[reducible] noncomputable def ec56534_1331_1_137 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_26 ec56534_1331_1_136

@[reducible] noncomputable def ec56534_1331_1_138 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_26 ec56534_1331_1_135

@[reducible] noncomputable def ec56534_1331_1_139 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_26 ec56534_1331_1_134

@[reducible] noncomputable def ec56534_1331_1_140 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_137

@[reducible] noncomputable def ec56534_1331_1_141 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_139

@[reducible] noncomputable def ec56534_1331_1_142 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_138

@[reducible] noncomputable def ec56534_1331_1_143 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_141 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec56534_1331_1_144 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_142 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec56534_1331_1_145 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_2 ec56534_1331_1_139

@[reducible] noncomputable def ec56534_1331_1_146 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_2 ec56534_1331_1_138)

@[reducible] noncomputable def ec56534_1331_1_147 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0)))

@[reducible] noncomputable def ec56534_1331_1_148 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_142 ec56534_1331_1_29

@[reducible] noncomputable def ec56534_1331_1_149 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_39 ec56534_1331_1_139

@[reducible] noncomputable def ec56534_1331_1_150 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_141 ec56534_1331_1_29

@[reducible] noncomputable def ec56534_1331_1_151 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_38 ec56534_1331_1_139

@[reducible] noncomputable def ec56534_1331_1_152 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_142 ec56534_1331_1_81

@[reducible] noncomputable def ec56534_1331_1_153 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_141 ec56534_1331_1_81

@[reducible] noncomputable def ec56534_1331_1_154 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_81)

@[reducible] noncomputable def ec56534_1331_1_155 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_26 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_115 ec56534_1331_1_103) (ec56534_1331_1_117 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_12 ec56534_1331_1_94) ec56534_1331_1_95))) (ec56534_1331_1_116 ec56534_1331_1_104))

@[reducible] noncomputable def ec56534_1331_1_156 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_26 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_115 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_12 ec56534_1331_1_96) ec56534_1331_1_94)) (ec56534_1331_1_117 ec56534_1331_1_103)) (ec56534_1331_1_116 ec56534_1331_1_102))

@[reducible] noncomputable def ec56534_1331_1_157 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_26 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_115 ec56534_1331_1_102) (ec56534_1331_1_117 ec56534_1331_1_104)) (ec56534_1331_1_116 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_12 ec56534_1331_1_95) ec56534_1331_1_96)))

@[reducible] noncomputable def ec56534_1331_1_158 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_18 (ec56534_1331_1_28 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_97 ec56534_1331_1_112) (ec56534_1331_1_98 ec56534_1331_1_114)))) (ec56534_1331_1_20 ec56534_1331_1_155)

@[reducible] noncomputable def ec56534_1331_1_159 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_18 (ec56534_1331_1_28 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_98 ec56534_1331_1_113) (ec56534_1331_1_99 ec56534_1331_1_112)))) (ec56534_1331_1_20 ec56534_1331_1_157)

@[reducible] noncomputable def ec56534_1331_1_160 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_18 (ec56534_1331_1_28 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_99 ec56534_1331_1_114) (ec56534_1331_1_97 ec56534_1331_1_113)))) (ec56534_1331_1_20 ec56534_1331_1_156)

@[reducible] noncomputable def ec56534_1331_1_161 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_160

@[reducible] noncomputable def ec56534_1331_1_162 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_159

@[reducible] noncomputable def ec56534_1331_1_163 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_158

@[reducible] noncomputable def ec56534_1331_1_164 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_2 ec56534_1331_1_159

@[reducible] noncomputable def ec56534_1331_1_165 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_2 ec56534_1331_1_158)

@[reducible] noncomputable def ec56534_1331_1_166 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_38 ec56534_1331_1_159

@[reducible] noncomputable def ec56534_1331_1_167 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_39 ec56534_1331_1_159

@[reducible] noncomputable def ec56534_1331_1_168 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_162 ec56534_1331_1_81

@[reducible] noncomputable def ec56534_1331_1_169 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_163 ec56534_1331_1_81

@[reducible] noncomputable def ec56534_1331_1_170 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_81)

@[reducible] noncomputable def ec56534_1331_1_171 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_145 ec56534_1331_1_139

@[reducible] noncomputable def ec56534_1331_1_172 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_149 ec56534_1331_1_139

@[reducible] noncomputable def ec56534_1331_1_173 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_147 ec56534_1331_1_144)

@[reducible] noncomputable def ec56534_1331_1_174 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_29) ec56534_1331_1_144)

@[reducible] noncomputable def ec56534_1331_1_175 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_173 ec56534_1331_1_143

@[reducible] noncomputable def ec56534_1331_1_176 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_173 ec56534_1331_1_150

@[reducible] noncomputable def ec56534_1331_1_177 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_174 ec56534_1331_1_143

@[reducible] noncomputable def ec56534_1331_1_178 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_147 ec56534_1331_1_148) ec56534_1331_1_143

@[reducible] noncomputable def ec56534_1331_1_179 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_147 (ec56534_1331_1_142 ec56534_1331_1_35)) ec56534_1331_1_150

@[reducible] noncomputable def ec56534_1331_1_180 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_35) ec56534_1331_1_148) ec56534_1331_1_143

@[reducible] noncomputable def ec56534_1331_1_181 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_174 (ec56534_1331_1_141 ec56534_1331_1_35)

@[reducible] noncomputable def ec56534_1331_1_182 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_87) ec56534_1331_1_152) ec56534_1331_1_153

@[reducible] noncomputable def ec56534_1331_1_183 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_154 (ec56534_1331_1_142 ec56534_1331_1_86)) ec56534_1331_1_153

@[reducible] noncomputable def ec56534_1331_1_184 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_154 ec56534_1331_1_152) (ec56534_1331_1_141 ec56534_1331_1_89)

@[reducible] noncomputable def ec56534_1331_1_185 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_93) (ec56534_1331_1_142 ec56534_1331_1_87)) ec56534_1331_1_153

@[reducible] noncomputable def ec56534_1331_1_186 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_89) ec56534_1331_1_152) (ec56534_1331_1_141 ec56534_1331_1_92)

@[reducible] noncomputable def ec56534_1331_1_187 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_154 (ec56534_1331_1_142 ec56534_1331_1_91)) (ec56534_1331_1_141 ec56534_1331_1_86)

@[reducible] noncomputable def ec56534_1331_1_188 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.divN (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_115 ec56534_1331_1_136) (ec56534_1331_1_117 ec56534_1331_1_135)) (ec56534_1331_1_116 ec56534_1331_1_134)) (nat_lit 11)

@[reducible] noncomputable def ec56534_1331_1_189 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow ec56534_1331_1_188

@[reducible] noncomputable def ec56534_1331_1_190 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_189 ec56534_1331_1_31

@[reducible] noncomputable def ec56534_1331_1_191 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_121) (ec56534_1331_1_142 ec56534_1331_1_119)) (ec56534_1331_1_141 ec56534_1331_1_124))

@[reducible] noncomputable def ec56534_1331_1_192 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_129) (ec56534_1331_1_142 ec56534_1331_1_118)) (ec56534_1331_1_141 ec56534_1331_1_121))

@[reducible] noncomputable def ec56534_1331_1_193 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_118) (ec56534_1331_1_142 ec56534_1331_1_127)) (ec56534_1331_1_141 ec56534_1331_1_119))

@[reducible] noncomputable def ec56534_1331_1_194 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_164 ec56534_1331_1_159

@[reducible] noncomputable def ec56534_1331_1_195 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_167 ec56534_1331_1_159

@[reducible] noncomputable def ec56534_1331_1_196 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 135)) ec56534_1331_1_120) ec56534_1331_1_100) ec56534_1331_1_190

@[reducible] noncomputable def ec56534_1331_1_197 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_141 ec56534_1331_1_175

@[reducible] noncomputable def ec56534_1331_1_198 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_142 ec56534_1331_1_175

@[reducible] noncomputable def ec56534_1331_1_199 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_175)

@[reducible] noncomputable def ec56534_1331_1_200 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_162 ec56534_1331_1_175

@[reducible] noncomputable def ec56534_1331_1_201 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_163 ec56534_1331_1_175

@[reducible] noncomputable def ec56534_1331_1_202 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_175)

@[reducible] noncomputable def ec56534_1331_1_203 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_170 (ec56534_1331_1_163 ec56534_1331_1_86)) ec56534_1331_1_168

@[reducible] noncomputable def ec56534_1331_1_204 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_87) ec56534_1331_1_169) ec56534_1331_1_168

@[reducible] noncomputable def ec56534_1331_1_205 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_170 ec56534_1331_1_169) (ec56534_1331_1_162 ec56534_1331_1_89)

@[reducible] noncomputable def ec56534_1331_1_206 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_199 ec56534_1331_1_198) (ec56534_1331_1_141 ec56534_1331_1_176)

@[reducible] noncomputable def ec56534_1331_1_207 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_177) ec56534_1331_1_198) ec56534_1331_1_197

@[reducible] noncomputable def ec56534_1331_1_208 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_199 (ec56534_1331_1_142 ec56534_1331_1_178)) ec56534_1331_1_197

@[reducible] noncomputable def ec56534_1331_1_209 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_176) ec56534_1331_1_198) (ec56534_1331_1_141 ec56534_1331_1_181)

@[reducible] noncomputable def ec56534_1331_1_210 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_199 (ec56534_1331_1_142 ec56534_1331_1_179)) (ec56534_1331_1_141 ec56534_1331_1_178)

@[reducible] noncomputable def ec56534_1331_1_211 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_180) (ec56534_1331_1_142 ec56534_1331_1_177)) ec56534_1331_1_197

@[reducible] noncomputable def ec56534_1331_1_212 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_182) (ec56534_1331_1_142 ec56534_1331_1_187)) (ec56534_1331_1_141 ec56534_1331_1_183))

@[reducible] noncomputable def ec56534_1331_1_213 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_185) (ec56534_1331_1_142 ec56534_1331_1_182)) (ec56534_1331_1_141 ec56534_1331_1_184))

@[reducible] noncomputable def ec56534_1331_1_214 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_184) (ec56534_1331_1_142 ec56534_1331_1_183)) (ec56534_1331_1_141 ec56534_1331_1_186))

@[reducible] noncomputable def ec56534_1331_1_215 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.divR (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_4 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_142 ec56534_1331_1_157) (ec56534_1331_1_141 ec56534_1331_1_155))) (ec56534_1331_1_17 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_141 ec56534_1331_1_156) (ec56534_1331_1_140 ec56534_1331_1_157)))) (ec56534_1331_1_13 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_140 ec56534_1331_1_155) (ec56534_1331_1_142 ec56534_1331_1_156))))

@[reducible] noncomputable def ec56534_1331_1_216 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_202 ec56534_1331_1_201) (ec56534_1331_1_162 ec56534_1331_1_176)

@[reducible] noncomputable def ec56534_1331_1_217 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_177) ec56534_1331_1_201) ec56534_1331_1_200

@[reducible] noncomputable def ec56534_1331_1_218 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_202 (ec56534_1331_1_163 ec56534_1331_1_178)) ec56534_1331_1_200

@[reducible] noncomputable def ec56534_1331_1_219 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_211) (ec56534_1331_1_142 ec56534_1331_1_207)) (ec56534_1331_1_141 ec56534_1331_1_206)

@[reducible] noncomputable def ec56534_1331_1_220 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_206) (ec56534_1331_1_142 ec56534_1331_1_208)) (ec56534_1331_1_141 ec56534_1331_1_209)

@[reducible] noncomputable def ec56534_1331_1_221 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_140 ec56534_1331_1_207) (ec56534_1331_1_142 ec56534_1331_1_210)) (ec56534_1331_1_141 ec56534_1331_1_208)

@[reducible] noncomputable def ec56534_1331_1_222 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_219

@[reducible] noncomputable def ec56534_1331_1_223 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_221

@[reducible] noncomputable def ec56534_1331_1_224 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_220

@[reducible] noncomputable def ec56534_1331_1_225 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_71 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_23 ec56534_1331_1_126) ec56534_1331_1_215) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_3 ec56534_1331_1_215) ec56534_1331_1_107))) (ec56534_1331_1_79 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1331_1_23 ec56534_1331_1_130) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 5988)) ec56534_1331_1_125) ec56534_1331_1_107)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 134)) ec56534_1331_1_128) ec56534_1331_1_100) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 29808)) ec56534_1331_1_126) ec56534_1331_1_106)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 2376)) ec56534_1331_1_120) ec56534_1331_1_108) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_3 ec56534_1331_1_111) ec56534_1331_1_190)))

@[reducible] noncomputable def ec56534_1331_1_226 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1331_1_225

@[reducible] noncomputable def ec56534_1331_1_227 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_213 ec56534_1331_1_137) (ec56534_1331_1_212 ec56534_1331_1_138)) (ec56534_1331_1_214 ec56534_1331_1_139)

@[reducible] noncomputable def ec56534_1331_1_228 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_8 ec56534_1331_1_227

@[reducible] noncomputable def ec56534_1331_1_230 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_223 ec56534_1331_1_158

@[reducible] noncomputable def ec56534_1331_1_231 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_224 ec56534_1331_1_159

@[reducible] noncomputable def ec56534_1331_1_232 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_222 ec56534_1331_1_160

@[reducible] noncomputable def ec56534_1331_1_233 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1331_1_232

@[reducible] noncomputable def ec56534_1331_1_234 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_207) (ec56534_1331_1_163 ec56534_1331_1_210)) (ec56534_1331_1_162 ec56534_1331_1_208)

@[reducible] noncomputable def ec56534_1331_1_235 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_211) (ec56534_1331_1_163 ec56534_1331_1_207)) (ec56534_1331_1_162 ec56534_1331_1_206)

@[reducible] noncomputable def ec56534_1331_1_236 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_206) (ec56534_1331_1_163 ec56534_1331_1_208)) (ec56534_1331_1_162 ec56534_1331_1_209)

@[reducible] noncomputable def ec56534_1331_1_237 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_235

@[reducible] noncomputable def ec56534_1331_1_238 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_236

@[reducible] noncomputable def ec56534_1331_1_239 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_234

@[reducible] noncomputable def ec56534_1331_1_240 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_6 ec56534_1331_1_27) (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 237)) ec56534_1331_1_125) ec56534_1331_1_111) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_7 ec56534_1331_1_128) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1908)) ec56534_1331_1_126) ec56534_1331_1_109)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 24)) ec56534_1331_1_120) ec56534_1331_1_107) ec56534_1331_1_188)) (ec56534_1331_1_0 ec56534_1331_1_110)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_7 ec56534_1331_1_100) ec56534_1331_1_190))) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_12 ec56534_1331_1_55) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))) (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 258)) ec56534_1331_1_120) ec56534_1331_1_215) ec56534_1331_1_111) (OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_215 ec56534_1331_1_188)))

@[reducible] noncomputable def ec56534_1331_1_241 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1331_1_240

@[reducible] noncomputable def ec56534_1331_1_242 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_18 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_22 ec56534_1331_1_120) ec56534_1331_1_215) ec56534_1331_1_111) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_7 ec56534_1331_1_215) ec56534_1331_1_188))) (ec56534_1331_1_20 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 3273))) ec56534_1331_1_123) ec56534_1331_1_111) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 29)) ec56534_1331_1_125) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 16848)) ec56534_1331_1_128) ec56534_1331_1_109)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1620)) ec56534_1331_1_126) ec56534_1331_1_107) ec56534_1331_1_188)) ec56534_1331_1_196))

@[reducible] noncomputable def ec56534_1331_1_243 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_64 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 73)) ec56534_1331_1_123) ec56534_1331_1_100) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1152)) ec56534_1331_1_128) ec56534_1331_1_108)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 96)) ec56534_1331_1_126) ec56534_1331_1_111) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_0 ec56534_1331_1_120) ec56534_1331_1_105)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_1 ec56534_1331_1_120) ec56534_1331_1_190)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 648)) ec56534_1331_1_109) ec56534_1331_1_188))) (ec56534_1331_1_68 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 147)) ec56534_1331_1_126) ec56534_1331_1_215) ec56534_1331_1_100))) (ec56534_1331_1_73 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 221)) ec56534_1331_1_130) ec56534_1331_1_100) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 45846)) ec56534_1331_1_125) ec56534_1331_1_108)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 3438)) ec56534_1331_1_128) ec56534_1331_1_111) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 250776)) ec56534_1331_1_126) ec56534_1331_1_105)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_15 ec56534_1331_1_126) ec56534_1331_1_190)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 34020)) ec56534_1331_1_120) ec56534_1331_1_109) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 162)) ec56534_1331_1_107) ec56534_1331_1_190)))

@[reducible] noncomputable def ec56534_1331_1_244 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_213 ec56534_1331_1_160) (ec56534_1331_1_212 ec56534_1331_1_158)) (ec56534_1331_1_214 ec56534_1331_1_159)

@[reducible] noncomputable def ec56534_1331_1_245 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_8 ec56534_1331_1_244

@[reducible] noncomputable def ec56534_1331_1_247 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_239 ec56534_1331_1_158

@[reducible] noncomputable def ec56534_1331_1_248 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_237 ec56534_1331_1_160

@[reducible] noncomputable def ec56534_1331_1_249 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_238 ec56534_1331_1_159

@[reducible] noncomputable def ec56534_1331_1_250 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1331_1_248

@[reducible] noncomputable def ec56534_1331_1_251 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_23 ec56534_1331_1_128) ec56534_1331_1_215) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 2322)) ec56534_1331_1_120) ec56534_1331_1_215) ec56534_1331_1_107)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_15 ec56534_1331_1_215) ec56534_1331_1_100) ec56534_1331_1_188)

@[reducible] noncomputable def ec56534_1331_1_252 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 3933)) ec56534_1331_1_126) ec56534_1331_1_215) ec56534_1331_1_111) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 15)) ec56534_1331_1_120) ec56534_1331_1_215) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 4860)) ec56534_1331_1_215) ec56534_1331_1_109)

@[reducible] noncomputable def ec56534_1331_1_253 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_78 ec56534_1331_1_251

@[reducible] noncomputable def ec56534_1331_1_254 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_40 ec56534_1331_1_49) ec56534_1331_1_252

@[reducible] noncomputable def ec56534_1331_1_259 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_71 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 4))) ec56534_1331_1_215) ec56534_1331_1_100)) (ec56534_1331_1_79 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 41))) ec56534_1331_1_125) ec56534_1331_1_100) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 828)) ec56534_1331_1_126) ec56534_1331_1_108)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 12)) ec56534_1331_1_120) ec56534_1331_1_111) ec56534_1331_1_188)) (ec56534_1331_1_0 ec56534_1331_1_105)) ec56534_1331_1_190))) (ec56534_1331_1_78 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 78))) ec56534_1331_1_120) ec56534_1331_1_215) ec56534_1331_1_100))) (ec56534_1331_1_72 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 115))) ec56534_1331_1_123) ec56534_1331_1_100) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 428976)) ec56534_1331_1_128) ec56534_1331_1_108)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 6570)) ec56534_1331_1_126) ec56534_1331_1_111) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 326592)) ec56534_1331_1_120) ec56534_1331_1_105)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_7 ec56534_1331_1_120) ec56534_1331_1_190)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_16 ec56534_1331_1_109) ec56534_1331_1_188)))

@[reducible] noncomputable def ec56534_1331_1_262 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_180) (ec56534_1331_1_163 ec56534_1331_1_177)) ec56534_1331_1_200)) (ec56534_1331_1_163 ec56534_1331_1_217)) (ec56534_1331_1_162 ec56534_1331_1_216)

@[reducible] noncomputable def ec56534_1331_1_263 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_217) (ec56534_1331_1_163 (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_202 (ec56534_1331_1_163 ec56534_1331_1_179)) (ec56534_1331_1_162 ec56534_1331_1_178)))) (ec56534_1331_1_162 ec56534_1331_1_218)

@[reducible] noncomputable def ec56534_1331_1_264 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_216) (ec56534_1331_1_163 ec56534_1331_1_218)) (ec56534_1331_1_162 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_176) ec56534_1331_1_201) (ec56534_1331_1_162 ec56534_1331_1_181)))

@[reducible] noncomputable def ec56534_1331_1_265 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_262

@[reducible] noncomputable def ec56534_1331_1_266 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_264

@[reducible] noncomputable def ec56534_1331_1_267 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_263

@[reducible] noncomputable def ec56534_1331_1_268 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_93) (ec56534_1331_1_163 ec56534_1331_1_87)) ec56534_1331_1_168)) (ec56534_1331_1_163 ec56534_1331_1_204)) (ec56534_1331_1_162 ec56534_1331_1_205)) ec56534_1331_1_160) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_204) (ec56534_1331_1_163 (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_170 (ec56534_1331_1_163 ec56534_1331_1_91)) (ec56534_1331_1_162 ec56534_1331_1_86)))) (ec56534_1331_1_162 ec56534_1331_1_203)) ec56534_1331_1_158)

@[reducible] noncomputable def ec56534_1331_1_269 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1331_1_268

@[reducible] noncomputable def ec56534_1331_1_270 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_185) (ec56534_1331_1_163 ec56534_1331_1_182)) (ec56534_1331_1_162 ec56534_1331_1_184)) ec56534_1331_1_160) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_182) (ec56534_1331_1_163 ec56534_1331_1_187)) (ec56534_1331_1_162 ec56534_1331_1_183)) ec56534_1331_1_158)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_184) (ec56534_1331_1_163 ec56534_1331_1_183)) (ec56534_1331_1_162 ec56534_1331_1_186)) ec56534_1331_1_159)

@[reducible] noncomputable def ec56534_1331_1_271 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_8 ec56534_1331_1_270

@[reducible] noncomputable def ec56534_1331_1_273 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_265 ec56534_1331_1_160

@[reducible] noncomputable def ec56534_1331_1_274 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_267 ec56534_1331_1_158

@[reducible] noncomputable def ec56534_1331_1_275 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_266 ec56534_1331_1_159

@[reducible] noncomputable def ec56534_1331_1_276 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1331_1_273

@[reducible] noncomputable def ec56534_1331_1_278 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_241 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_75 ec56534_1331_1_48) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1411)) ec56534_1331_1_123) ec56534_1331_1_111) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 8)) ec56534_1331_1_125) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 105948)) ec56534_1331_1_128) ec56534_1331_1_109)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 5688)) ec56534_1331_1_126) ec56534_1331_1_107) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 501552)) ec56534_1331_1_120) ec56534_1331_1_110)) ec56534_1331_1_196) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_0 ec56534_1331_1_106) ec56534_1331_1_188)))

@[reducible] noncomputable def ec56534_1331_1_279 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1331_1_278

@[reducible] noncomputable def ec56534_1331_1_280 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_2 ec56534_1331_1_160) (ec56534_1331_1_12 (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_43 ec56534_1331_1_158) ec56534_1331_1_164))) ec56534_1331_1_160) (ec56534_1331_1_7 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_165 ec56534_1331_1_166) ec56534_1331_1_158) ec56534_1331_1_194))) ec56534_1331_1_160) (ec56534_1331_1_12 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_165 ec56534_1331_1_167) ec56534_1331_1_158) ec56534_1331_1_195) ec56534_1331_1_158) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_43 ec56534_1331_1_159) ec56534_1331_1_159) ec56534_1331_1_159)))) ec56534_1331_1_160) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_165 (ec56534_1331_1_70 ec56534_1331_1_159)) ec56534_1331_1_158) ec56534_1331_1_195) ec56534_1331_1_158) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_166 ec56534_1331_1_159) ec56534_1331_1_159)) ec56534_1331_1_158) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1331_1_194 ec56534_1331_1_159) ec56534_1331_1_159))

@[reducible] noncomputable def ec56534_1331_1_281 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_8 ec56534_1331_1_280

@[reducible] noncomputable def ec56534_1331_1_285 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_269 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_205) (ec56534_1331_1_163 ec56534_1331_1_203)) (ec56534_1331_1_162 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_161 ec56534_1331_1_89) ec56534_1331_1_169) (ec56534_1331_1_162 ec56534_1331_1_92)))) ec56534_1331_1_159)

@[reducible] noncomputable def ec56534_1331_1_286 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_8 ec56534_1331_1_285

@[reducible] noncomputable def ec56534_1331_1_288 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_233 ec56534_1331_1_230

@[reducible] noncomputable def ec56534_1331_1_289 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1331_1_288

@[reducible] noncomputable def ec56534_1331_1_290 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_226 ec56534_1331_1_253

@[reducible] noncomputable def ec56534_1331_1_291 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1331_1_290

@[reducible] noncomputable def ec56534_1331_1_294 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_250 ec56534_1331_1_247

@[reducible] noncomputable def ec56534_1331_1_295 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1331_1_294

@[reducible] noncomputable def ec56534_1331_1_297 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_276 ec56534_1331_1_274

@[reducible] noncomputable def ec56534_1331_1_298 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1331_1_297

@[reducible] noncomputable def ec56534_1331_1_299 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_279 ec56534_1331_1_254

@[reducible] noncomputable def ec56534_1331_1_300 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1331_1_299

@[reducible] noncomputable def ec56534_1331_1_301 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_291 (ec56534_1331_1_72 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1331_1_23 (ec56534_1331_1_122 ec56534_1331_1_33)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 62415)) ec56534_1331_1_123) ec56534_1331_1_107)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 189)) ec56534_1331_1_125) ec56534_1331_1_100) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 731916)) ec56534_1331_1_128) ec56534_1331_1_106)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 101412)) ec56534_1331_1_126) ec56534_1331_1_108) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 524880)) ec56534_1331_1_120) (ec56534_1331_1_101 (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9)))))) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 2781)) ec56534_1331_1_120) ec56534_1331_1_111) ec56534_1331_1_190)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 34992)) ec56534_1331_1_105) ec56534_1331_1_188)) (ec56534_1331_1_19 (ec56534_1331_1_189 ec56534_1331_1_37))))

@[reducible] noncomputable def ec56534_1331_1_302 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_289 ec56534_1331_1_231

@[reducible] noncomputable def ec56534_1331_1_303 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_8 ec56534_1331_1_302

@[reducible] noncomputable def ec56534_1331_1_307 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_300 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1331_1_21 ec56534_1331_1_27) (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 3912)) ec56534_1331_1_130) ec56534_1331_1_111) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 11)) ec56534_1331_1_123) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 11398887)) ec56534_1331_1_125) ec56534_1331_1_109)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 191349)) ec56534_1331_1_128) ec56534_1331_1_107) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 20951460)) ec56534_1331_1_126) ec56534_1331_1_110)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 72)) ec56534_1331_1_126) ec56534_1331_1_100) ec56534_1331_1_190)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 367416)) ec56534_1331_1_120) ec56534_1331_1_106) ec56534_1331_1_188)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 6613488)) (ec56534_1331_1_101 (@OfNat.ofNat.{0} Nat (nat_lit 11) (instOfNatNat (nat_lit 11)))))) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 2673)) ec56534_1331_1_108) ec56534_1331_1_190)))

@[reducible] noncomputable def ec56534_1331_1_308 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_295 ec56534_1331_1_249

@[reducible] noncomputable def ec56534_1331_1_309 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_8 ec56534_1331_1_308

@[reducible] noncomputable def ec56534_1331_1_312 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_298 ec56534_1331_1_275

@[reducible] noncomputable def ec56534_1331_1_313 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1331_1_8 ec56534_1331_1_312

@[reducible] noncomputable def ec56534_1469_1_0 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 5))

@[reducible] noncomputable def ec56534_1469_1_1 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec56534_1469_1_2 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec56534_1469_1_3 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))

@[reducible] noncomputable def ec56534_1469_1_4 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 3))

@[reducible] noncomputable def ec56534_1469_1_5 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1))

@[reducible] noncomputable def ec56534_1469_1_6 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 10))

@[reducible] noncomputable def ec56534_1469_1_7 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec56534_1469_1_8 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 2))

@[reducible] noncomputable def ec56534_1469_1_9 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 3888))

@[reducible] noncomputable def ec56534_1469_1_10 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1944))

@[reducible] noncomputable def ec56534_1469_1_11 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))

@[reducible] noncomputable def ec56534_1469_1_12 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))

@[reducible] noncomputable def ec56534_1469_1_13 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))

@[reducible] noncomputable def ec56534_1469_1_14 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.divN (OAI.NumberTheory.Beal.Klein.Pack.E.neg OAI.NumberTheory.Beal.Klein.Pack.E.radical) (nat_lit 35))

@[reducible] noncomputable def ec56534_1469_1_15 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.divN (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1)) (nat_lit 1))

@[reducible] noncomputable def ec56534_1469_1_18 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.divN (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 1))) (nat_lit 5)

@[reducible] noncomputable def ec56534_1469_1_19 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_11 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec56534_1469_1_20 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_1 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec56534_1469_1_21 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_8 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec56534_1469_1_25 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_2 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec56534_1469_1_26 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_1 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1)))

@[reducible] noncomputable def ec56534_1469_1_27 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_18

@[reducible] noncomputable def ec56534_1469_1_28 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0)))

@[reducible] noncomputable def ec56534_1469_1_29 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_4 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0)))

@[reducible] noncomputable def ec56534_1469_1_30 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_21

@[reducible] noncomputable def ec56534_1469_1_31 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_7 ec56534_1469_1_17

@[reducible] noncomputable def ec56534_1469_1_32 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_13 ec56534_1469_1_17

@[reducible] noncomputable def ec56534_1469_1_33 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_8 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))

@[reducible] noncomputable def ec56534_1469_1_34 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_2 ec56534_1469_1_18

@[reducible] noncomputable def ec56534_1469_1_35 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_8 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec56534_1469_1_36 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_20 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec56534_1469_1_37 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_29 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec56534_1469_1_38 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_3 ec56534_1469_1_17

@[reducible] noncomputable def ec56534_1469_1_39 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_8 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))

@[reducible] noncomputable def ec56534_1469_1_40 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_13 ec56534_1469_1_24

@[reducible] noncomputable def ec56534_1469_1_41 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_3 ec56534_1469_1_24

@[reducible] noncomputable def ec56534_1469_1_42 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_30 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec56534_1469_1_43 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_7 ec56534_1469_1_24

@[reducible] noncomputable def ec56534_1469_1_44 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_11 ec56534_1469_1_18

@[reducible] noncomputable def ec56534_1469_1_45 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_33

@[reducible] noncomputable def ec56534_1469_1_46 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_32

@[reducible] noncomputable def ec56534_1469_1_47 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_38

@[reducible] noncomputable def ec56534_1469_1_48 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_35

@[reducible] noncomputable def ec56534_1469_1_49 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_8 ec56534_1469_1_18)

@[reducible] noncomputable def ec56534_1469_1_50 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_39

@[reducible] noncomputable def ec56534_1469_1_51 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_31

@[reducible] noncomputable def ec56534_1469_1_52 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_37 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))

@[reducible] noncomputable def ec56534_1469_1_53 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_28 ec56534_1469_1_19)

@[reducible] noncomputable def ec56534_1469_1_55 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 ec56534_1469_1_18) ec56534_1469_1_19)

@[reducible] noncomputable def ec56534_1469_1_56 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_53 ec56534_1469_1_25

@[reducible] noncomputable def ec56534_1469_1_57 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1469_1_47 ec56534_1469_1_32)

@[reducible] noncomputable def ec56534_1469_1_58 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1469_1_51 ec56534_1469_1_38)

@[reducible] noncomputable def ec56534_1469_1_59 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1469_1_46 ec56534_1469_1_31)

@[reducible] noncomputable def ec56534_1469_1_60 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_53 ec56534_1469_1_34

@[reducible] noncomputable def ec56534_1469_1_61 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_55 ec56534_1469_1_25

@[reducible] noncomputable def ec56534_1469_1_62 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_11 ec56534_1469_1_56

@[reducible] noncomputable def ec56534_1469_1_63 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_28 ec56534_1469_1_44) ec56534_1469_1_25

@[reducible] noncomputable def ec56534_1469_1_64 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_2 ec56534_1469_1_56

@[reducible] noncomputable def ec56534_1469_1_65 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 ec56534_1469_1_56)

@[reducible] noncomputable def ec56534_1469_1_66 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 ec56534_1469_1_21) ec56534_1469_1_44) ec56534_1469_1_25

@[reducible] noncomputable def ec56534_1469_1_67 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_55 (ec56534_1469_1_2 ec56534_1469_1_21)

@[reducible] noncomputable def ec56534_1469_1_68 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_28 (ec56534_1469_1_11 ec56534_1469_1_21)) ec56534_1469_1_34

@[reducible] noncomputable def ec56534_1469_1_69 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 ec56534_1469_1_39) (ec56534_1469_1_11 ec56534_1469_1_38)) (ec56534_1469_1_2 ec56534_1469_1_31)

@[reducible] noncomputable def ec56534_1469_1_70 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 ec56534_1469_1_31) (ec56534_1469_1_11 ec56534_1469_1_32)) (ec56534_1469_1_2 ec56534_1469_1_33)

@[reducible] noncomputable def ec56534_1469_1_71 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 ec56534_1469_1_38) (ec56534_1469_1_11 ec56534_1469_1_35)) (ec56534_1469_1_2 ec56534_1469_1_32)

@[reducible] noncomputable def ec56534_1469_1_72 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_70

@[reducible] noncomputable def ec56534_1469_1_73 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_69

@[reducible] noncomputable def ec56534_1469_1_74 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_71

@[reducible] noncomputable def ec56534_1469_1_75 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.divN (OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_3 ec56534_1469_1_23) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_13 ec56534_1469_1_23) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2)))) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_7 ec56534_1469_1_23) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))))) (nat_lit 2)

@[reducible] noncomputable def ec56534_1469_1_76 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow ec56534_1469_1_75

@[reducible] noncomputable def ec56534_1469_1_77 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow ec56534_1469_1_71 ec56534_1469_1_17

@[reducible] noncomputable def ec56534_1469_1_78 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow ec56534_1469_1_69 ec56534_1469_1_17

@[reducible] noncomputable def ec56534_1469_1_79 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow ec56534_1469_1_70 ec56534_1469_1_17

@[reducible] noncomputable def ec56534_1469_1_80 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_76 ec56534_1469_1_16

@[reducible] noncomputable def ec56534_1469_1_81 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_76 (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))

@[reducible] noncomputable def ec56534_1469_1_82 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_76 ec56534_1469_1_17

@[reducible] noncomputable def ec56534_1469_1_83 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_76 ec56534_1469_1_24

@[reducible] noncomputable def ec56534_1469_1_84 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_76 (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))

@[reducible] noncomputable def ec56534_1469_1_85 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_76 ec56534_1469_1_22

@[reducible] noncomputable def ec56534_1469_1_86 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_76 ec56534_1469_1_23

@[reducible] noncomputable def ec56534_1469_1_87 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_6 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))) ec56534_1469_1_31) ec56534_1469_1_38) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_0 (ec56534_1469_1_13 ec56534_1469_1_22)) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))) ec56534_1469_1_43)

@[reducible] noncomputable def ec56534_1469_1_88 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_6 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))) ec56534_1469_1_38) ec56534_1469_1_32) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_0 (ec56534_1469_1_7 ec56534_1469_1_22)) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))) ec56534_1469_1_41)

@[reducible] noncomputable def ec56534_1469_1_89 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_6 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0))) ec56534_1469_1_32) ec56534_1469_1_31) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_0 (ec56534_1469_1_3 ec56534_1469_1_22)) (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))) ec56534_1469_1_40)

@[reducible] noncomputable def ec56534_1469_1_90 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_88

@[reducible] noncomputable def ec56534_1469_1_91 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_87

@[reducible] noncomputable def ec56534_1469_1_92 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_89

@[reducible] noncomputable def ec56534_1469_1_93 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_65 ec56534_1469_1_62) (ec56534_1469_1_2 ec56534_1469_1_60)

@[reducible] noncomputable def ec56534_1469_1_94 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_65 (ec56534_1469_1_11 ec56534_1469_1_63)) ec56534_1469_1_64

@[reducible] noncomputable def ec56534_1469_1_95 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_0 ec56534_1469_1_38) ec56534_1469_1_32) ec56534_1469_1_31) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_41 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2))) (OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_40 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0)))) (OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_43 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1))))

@[reducible] noncomputable def ec56534_1469_1_96 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 ec56534_1469_1_61) ec56534_1469_1_62) ec56534_1469_1_64

@[reducible] noncomputable def ec56534_1469_1_97 :
    Nat → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow ec56534_1469_1_95

@[reducible] noncomputable def ec56534_1469_1_98 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_97 ec56534_1469_1_24

@[reducible] noncomputable def ec56534_1469_1_99 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_97 ec56534_1469_1_23

@[reducible] noncomputable def ec56534_1469_1_100 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 ec56534_1469_1_66) (ec56534_1469_1_11 ec56534_1469_1_61)) ec56534_1469_1_64

@[reducible] noncomputable def ec56534_1469_1_101 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_97 ec56534_1469_1_22

@[reducible] noncomputable def ec56534_1469_1_102 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_97 ec56534_1469_1_17

@[reducible] noncomputable def ec56534_1469_1_103 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 ec56534_1469_1_60) ec56534_1469_1_62) (ec56534_1469_1_2 ec56534_1469_1_67)

@[reducible] noncomputable def ec56534_1469_1_104 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_65 (ec56534_1469_1_11 ec56534_1469_1_68)) (ec56534_1469_1_2 ec56534_1469_1_63)

@[reducible] noncomputable def ec56534_1469_1_105 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_14 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1469_1_73 ec56534_1469_1_87) (ec56534_1469_1_74 ec56534_1469_1_89))

@[reducible] noncomputable def ec56534_1469_1_106 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_14 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1469_1_72 ec56534_1469_1_89) (ec56534_1469_1_73 ec56534_1469_1_88))

@[reducible] noncomputable def ec56534_1469_1_107 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_14 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1469_1_74 ec56534_1469_1_88) (ec56534_1469_1_72 ec56534_1469_1_87))

@[reducible] noncomputable def ec56534_1469_1_108 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_107

@[reducible] noncomputable def ec56534_1469_1_109 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_106

@[reducible] noncomputable def ec56534_1469_1_110 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_105

@[reducible] noncomputable def ec56534_1469_1_111 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_109 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec56534_1469_1_112 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_1 ec56534_1469_1_105

@[reducible] noncomputable def ec56534_1469_1_113 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_110 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0))

@[reducible] noncomputable def ec56534_1469_1_114 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_1 ec56534_1469_1_106)

@[reducible] noncomputable def ec56534_1469_1_115 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 0)))

@[reducible] noncomputable def ec56534_1469_1_116 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_30 ec56534_1469_1_105

@[reducible] noncomputable def ec56534_1469_1_117 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_109 ec56534_1469_1_18

@[reducible] noncomputable def ec56534_1469_1_118 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_29 ec56534_1469_1_105

@[reducible] noncomputable def ec56534_1469_1_119 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_110 ec56534_1469_1_18

@[reducible] noncomputable def ec56534_1469_1_120 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_110 ec56534_1469_1_56

@[reducible] noncomputable def ec56534_1469_1_121 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_109 ec56534_1469_1_56

@[reducible] noncomputable def ec56534_1469_1_122 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_56)

@[reducible] noncomputable def ec56534_1469_1_123 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 ec56534_1469_1_96) (ec56534_1469_1_11 ec56534_1469_1_104)) (ec56534_1469_1_2 ec56534_1469_1_94))

@[reducible] noncomputable def ec56534_1469_1_124 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 ec56534_1469_1_100) (ec56534_1469_1_11 ec56534_1469_1_96)) (ec56534_1469_1_2 ec56534_1469_1_93))

@[reducible] noncomputable def ec56534_1469_1_125 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 ec56534_1469_1_93) (ec56534_1469_1_11 ec56534_1469_1_94)) (ec56534_1469_1_2 ec56534_1469_1_103))

@[reducible] noncomputable def ec56534_1469_1_126 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_92 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1469_1_48 ec56534_1469_1_33) (ec56534_1469_1_46 ec56534_1469_1_32))) (ec56534_1469_1_91 (ec56534_1469_1_59 (ec56534_1469_1_47 ec56534_1469_1_33)))) (ec56534_1469_1_90 (ec56534_1469_1_57 (ec56534_1469_1_48 ec56534_1469_1_31)))

@[reducible] noncomputable def ec56534_1469_1_127 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_92 (ec56534_1469_1_59 (ec56534_1469_1_45 ec56534_1469_1_38))) (ec56534_1469_1_91 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1469_1_45 ec56534_1469_1_39) (ec56534_1469_1_51 ec56534_1469_1_31)))) (ec56534_1469_1_90 (ec56534_1469_1_58 (ec56534_1469_1_46 ec56534_1469_1_39)))

@[reducible] noncomputable def ec56534_1469_1_128 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_92 (ec56534_1469_1_57 (ec56534_1469_1_51 ec56534_1469_1_35))) (ec56534_1469_1_91 (ec56534_1469_1_58 (ec56534_1469_1_50 ec56534_1469_1_32)))) (ec56534_1469_1_90 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1469_1_50 ec56534_1469_1_35) (ec56534_1469_1_47 ec56534_1469_1_38)))

@[reducible] noncomputable def ec56534_1469_1_129 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_15 ec56534_1469_1_127)

@[reducible] noncomputable def ec56534_1469_1_130 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_15 ec56534_1469_1_126)

@[reducible] noncomputable def ec56534_1469_1_131 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_15 ec56534_1469_1_128)

@[reducible] noncomputable def ec56534_1469_1_132 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_15 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_92 ec56534_1469_1_78) (ec56534_1469_1_91 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_8 ec56534_1469_1_71) ec56534_1469_1_70))) (ec56534_1469_1_90 ec56534_1469_1_77))

@[reducible] noncomputable def ec56534_1469_1_133 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_15 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_92 ec56534_1469_1_79) (ec56534_1469_1_91 ec56534_1469_1_77)) (ec56534_1469_1_90 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_8 ec56534_1469_1_70) ec56534_1469_1_69)))

@[reducible] noncomputable def ec56534_1469_1_134 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_15 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_92 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_8 ec56534_1469_1_69) ec56534_1469_1_71)) (ec56534_1469_1_91 ec56534_1469_1_78)) (ec56534_1469_1_90 ec56534_1469_1_79))

@[reducible] noncomputable def ec56534_1469_1_135 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_132

@[reducible] noncomputable def ec56534_1469_1_136 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_133

@[reducible] noncomputable def ec56534_1469_1_137 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_134

@[reducible] noncomputable def ec56534_1469_1_138 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_1 ec56534_1469_1_133

@[reducible] noncomputable def ec56534_1469_1_139 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_1 ec56534_1469_1_132)

@[reducible] noncomputable def ec56534_1469_1_140 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_29 ec56534_1469_1_133

@[reducible] noncomputable def ec56534_1469_1_141 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_30 ec56534_1469_1_133

@[reducible] noncomputable def ec56534_1469_1_142 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_136 ec56534_1469_1_56

@[reducible] noncomputable def ec56534_1469_1_143 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_135 ec56534_1469_1_56

@[reducible] noncomputable def ec56534_1469_1_144 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_56)

@[reducible] noncomputable def ec56534_1469_1_145 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_112 ec56534_1469_1_105

@[reducible] noncomputable def ec56534_1469_1_146 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_118 ec56534_1469_1_105

@[reducible] noncomputable def ec56534_1469_1_147 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_115 ec56534_1469_1_111)

@[reducible] noncomputable def ec56534_1469_1_148 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_18) ec56534_1469_1_111)

@[reducible] noncomputable def ec56534_1469_1_149 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_147 ec56534_1469_1_113

@[reducible] noncomputable def ec56534_1469_1_150 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_148 ec56534_1469_1_113

@[reducible] noncomputable def ec56534_1469_1_151 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_115 ec56534_1469_1_117) ec56534_1469_1_113

@[reducible] noncomputable def ec56534_1469_1_152 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_147 ec56534_1469_1_119

@[reducible] noncomputable def ec56534_1469_1_153 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_21) ec56534_1469_1_117) ec56534_1469_1_113

@[reducible] noncomputable def ec56534_1469_1_154 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_115 (ec56534_1469_1_109 ec56534_1469_1_21)) ec56534_1469_1_119

@[reducible] noncomputable def ec56534_1469_1_155 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_148 (ec56534_1469_1_110 ec56534_1469_1_21)

@[reducible] noncomputable def ec56534_1469_1_156 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_61) ec56534_1469_1_121) ec56534_1469_1_120

@[reducible] noncomputable def ec56534_1469_1_157 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_122 (ec56534_1469_1_109 ec56534_1469_1_63)) ec56534_1469_1_120

@[reducible] noncomputable def ec56534_1469_1_158 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_122 ec56534_1469_1_121) (ec56534_1469_1_110 ec56534_1469_1_60)

@[reducible] noncomputable def ec56534_1469_1_159 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_60) ec56534_1469_1_121) (ec56534_1469_1_110 ec56534_1469_1_67)

@[reducible] noncomputable def ec56534_1469_1_160 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_122 (ec56534_1469_1_109 ec56534_1469_1_68)) (ec56534_1469_1_110 ec56534_1469_1_63)

@[reducible] noncomputable def ec56534_1469_1_161 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_66) (ec56534_1469_1_109 ec56534_1469_1_61)) ec56534_1469_1_120

@[reducible] noncomputable def ec56534_1469_1_162 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_138 ec56534_1469_1_133

@[reducible] noncomputable def ec56534_1469_1_163 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_140 ec56534_1469_1_133

@[reducible] noncomputable def ec56534_1469_1_164 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_109 ec56534_1469_1_149

@[reducible] noncomputable def ec56534_1469_1_165 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_110 ec56534_1469_1_149

@[reducible] noncomputable def ec56534_1469_1_166 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_149)

@[reducible] noncomputable def ec56534_1469_1_167 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_100) (ec56534_1469_1_109 ec56534_1469_1_96)) (ec56534_1469_1_110 ec56534_1469_1_93))

@[reducible] noncomputable def ec56534_1469_1_168 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_93) (ec56534_1469_1_109 ec56534_1469_1_94)) (ec56534_1469_1_110 ec56534_1469_1_103))

@[reducible] noncomputable def ec56534_1469_1_169 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_96) (ec56534_1469_1_109 ec56534_1469_1_104)) (ec56534_1469_1_110 ec56534_1469_1_94))

@[reducible] noncomputable def ec56534_1469_1_170 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_135 ec56534_1469_1_149

@[reducible] noncomputable def ec56534_1469_1_171 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_136 ec56534_1469_1_149

@[reducible] noncomputable def ec56534_1469_1_172 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_149)

@[reducible] noncomputable def ec56534_1469_1_173 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.divN (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_92 ec56534_1469_1_126) (ec56534_1469_1_91 ec56534_1469_1_127)) (ec56534_1469_1_90 ec56534_1469_1_128)) (nat_lit 11)

@[reducible] noncomputable def ec56534_1469_1_174 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.pow ec56534_1469_1_173 ec56534_1469_1_17

@[reducible] noncomputable def ec56534_1469_1_175 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_144 (ec56534_1469_1_135 ec56534_1469_1_63)) ec56534_1469_1_142

@[reducible] noncomputable def ec56534_1469_1_176 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_61) ec56534_1469_1_143) ec56534_1469_1_142

@[reducible] noncomputable def ec56534_1469_1_177 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_144 ec56534_1469_1_143) (ec56534_1469_1_136 ec56534_1469_1_60)

@[reducible] noncomputable def ec56534_1469_1_178 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_166 (ec56534_1469_1_109 ec56534_1469_1_151)) ec56534_1469_1_165

@[reducible] noncomputable def ec56534_1469_1_179 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_150) ec56534_1469_1_164) ec56534_1469_1_165

@[reducible] noncomputable def ec56534_1469_1_180 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_166 ec56534_1469_1_164) (ec56534_1469_1_110 ec56534_1469_1_152)

@[reducible] noncomputable def ec56534_1469_1_181 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_166 (ec56534_1469_1_109 ec56534_1469_1_154)) (ec56534_1469_1_110 ec56534_1469_1_151)

@[reducible] noncomputable def ec56534_1469_1_182 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_153) (ec56534_1469_1_109 ec56534_1469_1_150)) ec56534_1469_1_165

@[reducible] noncomputable def ec56534_1469_1_183 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_152) ec56534_1469_1_164) (ec56534_1469_1_110 ec56534_1469_1_155)

@[reducible] noncomputable def ec56534_1469_1_184 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_161) (ec56534_1469_1_109 ec56534_1469_1_156)) (ec56534_1469_1_110 ec56534_1469_1_158))

@[reducible] noncomputable def ec56534_1469_1_185 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_156) (ec56534_1469_1_109 ec56534_1469_1_160)) (ec56534_1469_1_110 ec56534_1469_1_157))

@[reducible] noncomputable def ec56534_1469_1_186 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_158) (ec56534_1469_1_109 ec56534_1469_1_157)) (ec56534_1469_1_110 ec56534_1469_1_159))

@[reducible] noncomputable def ec56534_1469_1_187 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_172 ec56534_1469_1_170) (ec56534_1469_1_136 ec56534_1469_1_152)

@[reducible] noncomputable def ec56534_1469_1_188 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_150) ec56534_1469_1_170) ec56534_1469_1_171

@[reducible] noncomputable def ec56534_1469_1_189 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_172 (ec56534_1469_1_135 ec56534_1469_1_151)) ec56534_1469_1_171

@[reducible] noncomputable def ec56534_1469_1_190 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.divR (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_12 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1469_1_129 ec56534_1469_1_133) (ec56534_1469_1_131 ec56534_1469_1_132))) (ec56534_1469_1_11 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1469_1_131 ec56534_1469_1_134) (ec56534_1469_1_130 ec56534_1469_1_133)))) (ec56534_1469_1_2 (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec56534_1469_1_130 ec56534_1469_1_132) (ec56534_1469_1_129 ec56534_1469_1_134))))

@[reducible] noncomputable def ec56534_1469_1_191 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_1 ec56534_1469_1_134) (ec56534_1469_1_8 (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_27 ec56534_1469_1_132) ec56534_1469_1_138))) ec56534_1469_1_134) (ec56534_1469_1_4 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_139 ec56534_1469_1_141) ec56534_1469_1_132) ec56534_1469_1_162))) ec56534_1469_1_134) (ec56534_1469_1_8 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_139 ec56534_1469_1_140) ec56534_1469_1_132) ec56534_1469_1_163) ec56534_1469_1_132) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_27 ec56534_1469_1_133) ec56534_1469_1_133) ec56534_1469_1_133)))) ec56534_1469_1_134) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec56534_1469_1_139 (ec56534_1469_1_49 ec56534_1469_1_133)) ec56534_1469_1_132) ec56534_1469_1_163) ec56534_1469_1_132) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_141 ec56534_1469_1_133) ec56534_1469_1_133)) ec56534_1469_1_132) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul ec56534_1469_1_162 ec56534_1469_1_133) ec56534_1469_1_133))

@[reducible] noncomputable def ec56534_1469_1_192 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_5 ec56534_1469_1_191

@[reducible] noncomputable def ec56534_1469_1_196 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.sub (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 3933)) ec56534_1469_1_102) ec56534_1469_1_190) ec56534_1469_1_82) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 15)) ec56534_1469_1_95) ec56534_1469_1_190) ec56534_1469_1_173)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.num (nat_lit 4860)) ec56534_1469_1_190) ec56534_1469_1_83)

@[reducible] noncomputable def ec56534_1469_1_199 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_66) (ec56534_1469_1_135 ec56534_1469_1_61)) ec56534_1469_1_142)) (ec56534_1469_1_135 ec56534_1469_1_176)) (ec56534_1469_1_136 ec56534_1469_1_177)) ec56534_1469_1_134) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_176) (ec56534_1469_1_135 (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_144 (ec56534_1469_1_135 ec56534_1469_1_68)) (ec56534_1469_1_136 ec56534_1469_1_63)))) (ec56534_1469_1_136 ec56534_1469_1_175)) ec56534_1469_1_132)) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_177) (ec56534_1469_1_135 ec56534_1469_1_175)) (ec56534_1469_1_136 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_60) ec56534_1469_1_143) (ec56534_1469_1_136 ec56534_1469_1_67)))) ec56534_1469_1_133)

@[reducible] noncomputable def ec56534_1469_1_200 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_5 ec56534_1469_1_199

@[reducible] noncomputable def ec56534_1469_1_203 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_182) (ec56534_1469_1_109 ec56534_1469_1_179)) (ec56534_1469_1_110 ec56534_1469_1_180)) ec56534_1469_1_134) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_179) (ec56534_1469_1_109 ec56534_1469_1_181)) (ec56534_1469_1_110 ec56534_1469_1_178)) ec56534_1469_1_132)

@[reducible] noncomputable def ec56534_1469_1_204 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1469_1_203

@[reducible] noncomputable def ec56534_1469_1_205 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_182) (ec56534_1469_1_135 ec56534_1469_1_179)) (ec56534_1469_1_136 ec56534_1469_1_180)) ec56534_1469_1_134) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_179) (ec56534_1469_1_135 ec56534_1469_1_181)) (ec56534_1469_1_136 ec56534_1469_1_178)) ec56534_1469_1_132)

@[reducible] noncomputable def ec56534_1469_1_206 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1469_1_205

@[reducible] noncomputable def ec56534_1469_1_211 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_153) (ec56534_1469_1_135 ec56534_1469_1_150)) ec56534_1469_1_171)) (ec56534_1469_1_135 ec56534_1469_1_188)) (ec56534_1469_1_136 ec56534_1469_1_187)) ec56534_1469_1_134) (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_188) (ec56534_1469_1_135 (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_172 (ec56534_1469_1_135 ec56534_1469_1_154)) (ec56534_1469_1_136 ec56534_1469_1_151)))) (ec56534_1469_1_136 ec56534_1469_1_189)) ec56534_1469_1_132)

@[reducible] noncomputable def ec56534_1469_1_212 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec56534_1469_1_211

@[reducible] noncomputable def ec56534_1469_1_214 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_204 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_108 ec56534_1469_1_180) (ec56534_1469_1_109 ec56534_1469_1_178)) (ec56534_1469_1_110 ec56534_1469_1_183)) ec56534_1469_1_133)

@[reducible] noncomputable def ec56534_1469_1_215 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_5 ec56534_1469_1_214

@[reducible] noncomputable def ec56534_1469_1_217 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_206 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_180) (ec56534_1469_1_135 ec56534_1469_1_178)) (ec56534_1469_1_136 ec56534_1469_1_183)) ec56534_1469_1_133)

@[reducible] noncomputable def ec56534_1469_1_218 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_5 ec56534_1469_1_217

@[reducible] noncomputable def ec56534_1469_1_220 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_212 (OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_187) (ec56534_1469_1_135 ec56534_1469_1_189)) (ec56534_1469_1_136 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec56534_1469_1_137 ec56534_1469_1_152) ec56534_1469_1_170) (ec56534_1469_1_136 ec56534_1469_1_155)))) ec56534_1469_1_133)

@[reducible] noncomputable def ec56534_1469_1_221 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec56534_1469_1_5 ec56534_1469_1_220

end OAI.NumberTheory.Beal.Klein.Phys
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_RealGeometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## The Euclidean lattice step

Part of the finite exclusion of (3,4,7).
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
set_option autoImplicit false
open scoped Classical

open Vec Mat

def phys (A : Mat ℝ) (v : Vec ℤ) : Vec ℝ := A.mulVec v.cast

end OAI.NumberTheory.Beal.Klein
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Sound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Soundness of the checker.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell.Check

/-! ## Arithmetic -/

def Vec.val (p : Vec) : ℤ × ℤ := (p.x, p.y.val)

def Form.val (f : Form) : Cubic ℤ :=
  ⟨f.a, f.b, f.c.val, f.d.val, f.B.val⟩

variable (f : Form) (p q : Vec)

@[local simp] theorem val_det : (p.det q).val = det p.val q.val := by
  simp [Vec.det, Vec.val, det, mul_comm]

@[local simp] theorem val_A : f.A.val = f.val.A := by
  simp [Form.A, Form.val, Cubic.A]

@[local simp] theorem val_B : f.B.val = f.val.B := rfl

@[local simp] theorem val_C : f.C.val = f.val.C := by
  simp [Form.C, Form.val, Cubic.C, -val_B]

@[local simp] theorem val_disc : f.disc.val = f.val.disc := by
  simp [Form.disc, Cubic.disc]

@[local simp] theorem val_D : (f.D : ℤ) = |f.val.disc| := by
  simp [Form.D]

@[local simp] theorem val_weight :
    (f.weight : ℤ) = f.val.disc + |f.val.disc| := by
  simp only [Form.weight, Z.toNat_val, val_disc]
  rcases le_total f.val.disc 0 with h|h
  · rw [abs_of_nonpos h]; omega
  · rw [abs_of_nonneg h]; omega

@[local simp] theorem val_F : (f.F p).val = f.val.F p.val := by
  simp [Form.F, Cubic.F, Vec.val]
  dsimp only [Form.val]
  grobner

@[local simp] theorem val_H : (f.H p).val = f.val.H p.val := by
  simp [Form.H, Cubic.H, Cubic.h, Vec.val]
  grobner

@[local simp] theorem val_dot : (f.dot p q).val = f.val.h p.val q.val := by
  simp [Form.dot, Cubic.h, Vec.val]
  grobner

variable {f p q} {m : ℕ} {t : ℤ × ℤ}

/-! ## Witnesses -/

def Aligned (f : Form) (t : ℤ × ℤ) (r : Vec) :=
  f.D % 3 = 0 → Line t r.val

/-! ## Sieve -/

/-! ## Per form -/

/-! ## Enumeration -/

end OAI.NumberTheory.Beal.Mordell.Check
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Coercive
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
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral
open scoped Topology

variable {φ : FinPlace K → Gal(K/ℚ)}
  {S : Finset (FinPlace K)}
  {d : ℝ}
  {D : Band}
  {x : Row K}

def signed (F : Flag) (x : Row K) : ℝ :=
  if F.cross x = 0 then -F.w/2 else F.w/2

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Tile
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

variable {v : FinPlace K}
  {κ : ℝ}

variable {ι : Type} [Fintype ι]

variable {I : Sector} {t : ℝ} {D : ι → Band} {n : ℕ} [NeZero n]

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_48 :
    (K : Type) → (ec_h0 : Field.{0} K) → AddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_40 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_68 :
    (K : Type) → (ec_h0 : Field.{0} K) → AddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_49 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_70 :
    (K : Type) → (ec_h0 : Field.{0} K) → @Module.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@AddCommGroup.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_48 K ec_h0)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_2286_1_48 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_112 :
    Real → Real :=
  fun (t : Real) ↦ ec76338_2286_1_57 (ec76338_2286_1_97 t) ec76338_2286_1_52

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_123 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_57 (ec76338_2286_1_114 K ec_h0 ec_h1) ec76338_2286_1_52

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_161 :
    (ι : Type) → Fintype.{0} ι → Finset.{0} ι :=
  fun (ι : Type) (ec_h2 : Fintype.{0} ι) ↦ ec76338_2286_1_19 ι ec_h2

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_173 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_2286_1_162 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_180 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_2286_1_83 K ec_h0

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_FifthSplit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local obstruction: split primes

Let `q ≡ 1 mod 15`. In the residue field, we have a choice of
four primitive fifth roots; for each root `r`, the condition `twist`
restricts `x + r*y` by its cubic character computed using
exponent `(q-1)/3`.

One can simultaneously scale `b` by a nonzero scalar and `x, y` by
its cube. Thus, using `sum`, only a one-dimensional search is needed,
over `y` with `b = 0` or `1`. In the applications, there is either no
point (this is for `u = 2`), or `x*y` must vanish (`d = u = 0`), or
`b` must vanish (cases `d+u = 1`).

See `FifthBase.lean` for background and interface.
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Pair.Fifth

def test {q : ℕ} (d u : ℕ) (x y r : ZMod q) : Bool :=
  phi r != 0 || x+r*y == 0 ||
  char (x+r*y) == char ((r-1)^d * (1+r)^u)

def check (d u q root : ℕ) : Bool :=
  decide (q.Prime) && (3 * ((q-1)/3) == q-1) &&
    ([0,1] : List (ZMod q)).all fun b =>
      allResidues q fun y =>
        let x := 25^d * b^3 - y
        let r : ZMod q := root
        target d u x y b == 0 ||
        (x == 0 && y == 0) ||
        !([r, r^2, r^3, r^4].all (test d u x y))

def bundle (d u : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q,r)::l =>
    check d u q r && decide (q.Coprime (l.map Prod.fst).prod) && bundle d u l

end OAI.NumberTheory.Beal.Pair.Fifth
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_WheelProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair.Wheel

variable {Z : ℕ} {y : ℤ}

/-! ## Wheel digits from CRT -/

/-! ## The block invariant -/

/-- Block represents base value `v`, for the purpose of sieving a
hypothetical solution with coordinate y. Not just the bit for v: also
the preceding bits in the same progression (the padding margin `pad`)
must be set whenever the solution requires it mod q. -/
def Holds (b : Block) (y v : ℤ) (pad : ℕ) : Prop :=
  ∃ t, t < b.span ∧ b.read t = v ∧ pad ≤ t ∧
    ∀ q ∈ sieves, ∀ s ≤ pad,
      (y : ZMod q) = v - (M : ZMod q)*s →
      (b.mask q).testBit (t-s)

/-! ## End of verification -/

end OAI.NumberTheory.Beal.Pair.Wheel
end
end

section
-- module Solutions.OAIQ852BL.Beal_PowerPrice_Torus
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

def signed (z : Var X ι → ℂ) (d : Var X ι → Bool) (j : Var X ι) :=
  if d j then -z j else z j

def radius (ρ : ∀ s, ι s → ℝ) (m : S → ℝ) (α b : ℝ) : Var X ι → ℝ :=
  extend X (fun s i => α + ρ s i) (charges m α b (-b))

end OAI.NumberTheory.Beal.PowerPrice
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Inversion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable {σ : ℝ}

def u (σ : ℝ) : ℝ → ℂ :=
  weight error σ ⋆[ContinuousLinearMap.mul ℂ ℂ] weight (fun _ => 1) σ

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Roof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open Profile Filter MeasureTheory Set
open scoped Topology

variable {J : Type*} [Fintype J] [Nonempty J]
variable (h s : J → ℝ)

section exposure
variable [DecidableEq J]

def rest (j : J) := roof (Function.update h j 0) (Function.update s j 0)

end exposure

end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Grid
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Real Set Filter
open scoped Topology

namespace Mesh

structure Small (g : Angle) (D : Band) (d : ℝ) : Prop where
  pos : 0 < d
  dlo : 8*d < D.lo
  width : D.lo/2 + 4*d < D.hi/2 - 4*d
  low : 12*d < D.lo * (g.left.lo + g.right.lo - 2*g.wide.lo)
  high : 12*d < D.lo * (2*g.wide.hi - (g.left.hi + g.right.hi))

variable {g : Angle} {D : Band} {d t : ℝ}

structure Grid (g : Angle) (D : Band) (d t : ℝ) where
  small : Small g D d
  ht : 0 ≤ t
  C : ℝ
  pos : 0 < C
  large : t * D.hi ≤ C * d^2
  net : Finset ℝ
  subset : (net : Set ℝ) ⊆ Icc (D.lo/2) (D.hi/2)
  dense : ∀ r ∈ Icc (D.lo/2) (D.hi/2), ∃ j : net, |r-j.val| ≤ d

namespace Grid
variable (G : Grid g D d t)

abbrev paid (j : G.net) : Prop :=
  D.lo/2 ≤ j.val - 3*d ∧ j.val + 3*d ≤ D.hi/2

lemma positive (j : G.net) : 0 < j.val :=
  (half_pos D.pos).trans_le (G.subset j.prop).1

def bonus (j : G.net) : ℝ :=
  if G.paid j then t * (j.val - 3*d) else 0

lemma bonus_le (j : G.net) : G.bonus j ≤ t * D.hi := by
  unfold bonus
  split
  next h => exact mul_le_mul_of_nonneg_left (by linarith [h.2, G.small.pos, D.hi_pos]) G.ht
  exact mul_nonneg G.ht D.hi_pos.le

abbrev mesh : Mesh where
  J := G.net
  ne := by
    obtain ⟨j,_⟩ := G.dense _ (left_mem_Icc.mpr (by linarith [D.lt]))
    exact ⟨j⟩
  h j := 2 * G.C * j.val
  s j := G.C * j.val^2
  e := G.bonus
  inj := fun _ _ he => Subtype.ext (mul_left_cancel₀ (mul_pos two_pos G.pos).ne' he)
  hpos j := mul_pos (mul_pos two_pos G.pos) (G.positive j)
  spos j := mul_pos G.pos (sq_pos_of_pos (G.positive j))
  enonneg j := by
    unfold bonus
    split
    next h => exact mul_nonneg G.ht ((half_pos D.pos).le.trans h.1)
    exact le_rfl
  ele j := by
    refine (G.bonus_le j).trans (G.large.trans (mul_le_mul_of_nonneg_left ?_ G.pos.le))
    exact pow_le_pow_left₀ G.small.pos.le
      ((show d ≤ D.lo/2 by linarith [G.small.dlo, G.small.pos]).trans (G.subset j.prop).1) _

end Grid

end Mesh
end OAI.NumberTheory.Beal.Segre
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_GlobalEstimate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Spectral Calibration Weighted
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type}
  [Field K]
  [NumberField K]

/-- Logarithmic resonance range. -/
def rangeOf (g : Rate) :=
  Echo.primes (g.r 48000) (g.r 71000)

end OAI.NumberTheory.Beal.SpectralBound
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Tactic_PackedRingCore
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed polynomial identity check: soundness

Our packed-ring tactic verifies a commutative-ring identity by Kronecker substitution.
We reduce it to a single kernel integer equality test: substitute widely-separated
powers into LHS - RHS. To pack more tightly for (multi)homogeneous inputs the checker
accepts linear relations on exponents; it verifies them by weighted degree bounds.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Tactic.PackedRing
variable {n : ℕ}

open MvPolynomial

noncomputable abbrev poly (e : Expr n) : MvPolynomial (Fin n) ℤ := e.eval X

end OAI.NumberTheory.Beal.Tactic.PackedRing
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Reduction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open Real Filter NumberField Module

variable {g : Rate}

/-- We can absorb the two losses by deducting this absolute amount from
the output height in all price lower bounds. -/
def ρ (g : Rate) := g.r (-2000000)

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowProtocol_RMS
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
variable {A : Env X}
  {N : ℕ}
  [Finite X]

def partsBound (c : Cut) : ℝ := if c.J = c.I then 1 else 3

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_Batcher
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

section Correct

def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

end Correct

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

/-! ## Explicit-layer API -/

end OAI.NumberTheory.Transcendence.Batcher
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_SpectralBooks_Fermion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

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

def tag {H : ℕ} (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le ((card_le_weight j.val).trans (label_weight_le j))⟩,
   ⟨weight j.val, Nat.lt_succ_of_le (label_weight_le j)⟩)

def split (Y : ModeMatrix) (H E : ℕ) (s : ℤ) :
    Factors (Label H) ↥(states (E : ℤ))
      (Channel H (PlusStates H E s)) (Channel H (MinusStates H E s)) where
  plusLeft i α k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      multiplier L k.2.1 * Y i.val (-s-1-L+k.2.1) α.val k.2.2.val else 0
  plusRight j β k :=
    if k.1 = tag j then Y j.val (s-k.2.1) k.2.2.val β.val else 0
  minusLeft i β k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      -multiplier L k.2.1 * (-1)^(i.val.card*k.1.1.val) *
        Y i.val (-s-1-L+k.2.1) k.2.2.val β.val else 0
  minusRight j α k :=
    if k.1 = tag j then Y j.val (s-k.2.1) α.val k.2.2.val else 0

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_SpectralBooks_Energy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic state counts and dimensions

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/FermionScales

/-! # Logarithmic dimensions of the shifted fermionic crossing

At quadratic cutoffs the state-count asymptotic gives linear logarithmic
dimensions. Rounding the cutoffs and shifting the two intermediate energies
gives the two different square-root rates.
-/

noncomputable section

namespace Fermion

open Filter Real
open scoped Topology

abbrev countCoefficient : ℝ := 2 * √fermionFreeEnergy / log 2

def scaledCutoff (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋₊

def scaledShift (δ : ℝ) (n : ℕ) : ℤ :=
  ⌊(δ / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_SpectralBooks_Kernel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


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

def approxPoly (k : ℕ) (c : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range n, Polynomial.monomial t (c*forwardKernel k t)

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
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

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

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

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {I : Type}

structure RowOk (c : I → Fin 3) (l : List I) {n : ℕ}
    (r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)) : Prop where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map (r t)).sum.1 = (l.map (r t)).sum.2
  area_sq t : area (l.map (r t)) = ∑ k, t k ^ 2


open Finset

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
end
end
end


