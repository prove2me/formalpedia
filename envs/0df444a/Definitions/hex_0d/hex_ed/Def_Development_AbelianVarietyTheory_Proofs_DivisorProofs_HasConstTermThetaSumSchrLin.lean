-- Prove2me | Definitions.hex_0d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermThetaSumSchrLin
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermThetaSumSchrLin
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:20:42.221775+00:00
-- url     : https://prove2.me/theorems/0deda8ed-1edc-5f09-9190-e59f0c4fa326
-- title:
--   Has Const Term Theta Sum Schr Lin
-- statement:
--   Definitions and structural lemmas for Has Const Term Theta Sum Schr Lin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasConstTermThetaSumSchrLin.lean

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_82.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermConst
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
namespace GlobalTheory.ThK.RankRed
end GlobalTheory.ThK.RankRed


