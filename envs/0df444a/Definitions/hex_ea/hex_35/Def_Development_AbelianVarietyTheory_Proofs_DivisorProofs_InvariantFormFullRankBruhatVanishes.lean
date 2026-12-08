-- Prove2me | Definitions.hex_ea.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormFullRankBruhatVanishes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormFullRankBruhatVanishes
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T01:23:42.281521+00:00
-- url     : https://prove2.me/theorems/ea350af5-95cf-578a-9ea7-326d7a3fced0
-- title:
--   Invariant Form Full Rank Bruhat Vanishes
-- statement:
--   Definitions and structural lemmas for Invariant Form Full Rank Bruhat Vanishes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFormFullRankBruhatVanishes.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroMinorOfRankStatement
import Definitions.hex_53.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartitionOfUnityStatement
import Definitions.hex_69.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatReindexRowsStatement
import Definitions.hex_b0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormFullRankBoxVanishesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv
noncomputable section
namespace GlobalTheory.RankStrata
end GlobalTheory.RankStrata


