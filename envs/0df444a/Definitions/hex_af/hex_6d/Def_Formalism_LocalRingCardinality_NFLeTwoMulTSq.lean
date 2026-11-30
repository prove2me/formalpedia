-- Prove2me | Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
-- name    : Formalism_LocalRingCardinality_NFLeTwoMulTSq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T20:46:16.800231+00:00
-- url     : https://prove2.me/theorems/af6d41e7-f094-5040-8294-5b33beedcca5
-- title:
--   NFLe Two Mul TSq
-- statement:
--   Definitions and structural lemmas for NFLe Two Mul TSq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/NFLeTwoMulTSq.lean

import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.BasicNotions
def Ranks.NF (R : Ranks) : ℕ := R.k + R.m * (R.t + (R.r + 6) + 1)
end Formalism.BasicNotions


