-- Prove2me | Definitions.hex_74.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormBigOfNonvanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormBigOfNonvanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:26:52.132115+00:00
-- url     : https://prove2.me/theorems/74013e7e-fc3a-59dd-b8c8-b62caf6b9bed
-- title:
--   Norm Big Of Nonvanishing
-- statement:
--   Definitions and structural lemmas for Norm Big Of Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormBigOfNonvanishing.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLFunctionBottomPairStatement
import Definitions.hex_4c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomPairNormNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory.SqTop GlobalTheory.FunObj.SqNum
open GlobalTheory.NormSum (Pair)
open GlobalTheory.CMVal (IsHeckeL)
namespace GlobalTheory.NormBigProof
end GlobalTheory.NormBigProof


