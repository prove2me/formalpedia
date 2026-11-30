-- Prove2me | Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
-- name    : Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:02:14.705723+00:00
-- url     : https://prove2.me/theorems/aed9e060-ef8e-4575-a31b-fd6516eb9371
-- title:
--   Trace Mul Re Nonneg
-- statement:
--   Definitions and structural lemmas for Trace Mul Re Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace AnalyticReference.An
open Matrix
open scoped ComplexOrder MatrixOrder
variable {r k : ℕ}
end AnalyticReference.An


