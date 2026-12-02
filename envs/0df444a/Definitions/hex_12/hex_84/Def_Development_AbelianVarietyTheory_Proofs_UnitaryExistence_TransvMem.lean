-- Prove2me | Definitions.hex_12.hex_84.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TransvMem
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TransvMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T12:32:39.66134+00:00
-- url     : https://prove2.me/theorems/1284984d-f213-5c87-b9f7-f9836147d7d3
-- title:
--   Transv Mem
-- statement:
--   Definitions and structural lemmas for Transv Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/TransvMem.lean

import Mathlib
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_73.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_TransvectionPeriodicity
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SmulMemOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
namespace GlobalTheory.TransvLevel
end GlobalTheory.TransvLevel


