-- Prove2me | Definitions.hex_a3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomPairNormNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomPairNormNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:54:30.057719+00:00
-- url     : https://prove2.me/theorems/a3c2b0e0-df08-5907-8644-23bc5b9ddd0d
-- title:
--   Bottom Pair Norm Ne Zero
-- statement:
--   Definitions and structural lemmas for Bottom Pair Norm Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomPairNormNeZero.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_96.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLFunctionBottomPair
import Definitions.hex_da.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomHalfRankSumLeHalfRank
import Definitions.hex_71.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdMassNeZero
import Definitions.hex_18.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockIpSelfRePos
import Definitions.hex_3a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacNormNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory.SqTop
namespace GlobalTheory.NormBigNe
end GlobalTheory.NormBigNe


