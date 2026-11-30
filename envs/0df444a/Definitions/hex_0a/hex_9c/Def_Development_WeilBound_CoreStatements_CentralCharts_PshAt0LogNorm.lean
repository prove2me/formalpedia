-- Prove2me | Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
-- name    : Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:29:56.923258+00:00
-- url     : https://prove2.me/theorems/0a9cb16a-5cc0-5919-8a13-3e2c2f3b12bb
-- title:
--   Psh At0 Log Norm
-- statement:
--   Definitions and structural lemmas for Psh At0 Log Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PshAt0LogNorm.lean

import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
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
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
end AnalyticReference.An


