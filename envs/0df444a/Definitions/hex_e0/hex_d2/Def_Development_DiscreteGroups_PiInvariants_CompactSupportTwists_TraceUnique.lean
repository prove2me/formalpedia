-- Prove2me | Definitions.hex_e0.hex_d2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUnique
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUnique
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:33.312978+00:00
-- url     : https://prove2.me/theorems/e0d22356-7c03-4137-aee0-a2ac585aaddd
-- title:
--   Trace Unique
-- statement:
--   Definitions and structural lemmas for Trace Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TraceUnique.lean

import Mathlib
import Definitions.hex_7f.hex_e6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUniqueMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace DiscreteGroups.T1.Desc.Swap3
open DiscreteGroups.T1.Desc.TraceUniqueU3
section Schur
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
end Schur
end DiscreteGroups.T1.Desc.Swap3
end


