-- Prove2me | Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPosLowerBoundNearMax
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPosLowerBoundNearMax
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:36:22.986472+00:00
-- url     : https://prove2.me/theorems/1e97b79f-4cd1-5518-afde-f2a2a98e3962
-- title:
--   Exists Pos Lower Bound Near Max
-- statement:
--   Definitions and structural lemmas for Exists Pos Lower Bound Near Max, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPosLowerBoundNearMax.lean

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_60.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodicSchwarzLemma
import Definitions.hex_76.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaximumBoundField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex Filter ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Topology Real
namespace GlobalTheory
namespace HalfMax
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end HalfMax
end GlobalTheory


