-- Prove2me | Definitions.hex_05.hex_f2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenB
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:20:46.594642+00:00
-- url     : https://prove2.me/theorems/05f2d99b-f78a-502d-9962-7a57c0e91a5e
-- title:
--   Pi Seen B
-- statement:
--   Definitions and structural lemmas for Pi Seen B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenB.lean

import Definitions.hex_6e.hex_bb.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenA
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
namespace DiscreteGroups.T1.G.Dcy
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end DiscreteGroups.T1.G.Dcy
end


