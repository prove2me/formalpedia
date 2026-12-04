-- Prove2me | Definitions.hex_63.hex_c3.Def_OAI_Source_BoxScale_ImportTest
-- name    : OAI_Source_BoxScale_ImportTest
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-04T01:07:24.16527+00:00
-- url     : https://prove2.me/theorems/63c3c324-9fd4-5ee0-bc91-b3e3430c41d2
-- title:
--   Test: import a published source definition by platform path
-- statement:
--   Feasibility test: verifies that a ported OpenAI source definition can import another ported definition by its platform import path and reuse its definitions and theorems. Confirms the import-rewrite strategy for full-tree porting.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, OpenAI Math Release preprint, November 24, 2026, Theorem 1.1; Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NearSquareRootMultiplication.lean, Apache 2.0

import Definitions.hex_3c.hex_08.Def_OAI_Source_BoxScale

namespace OAI.Computability.NearSquareRoot.BoxScale

theorem width_pos_test {k : ℕ} (hk : 1 < k) : 0 < width k := width_pos hk

end OAI.Computability.NearSquareRoot.BoxScale


