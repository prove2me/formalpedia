-- Prove2me | Definitions.hex_cb.hex_b3.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenC
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:00:53.315931+00:00
-- url     : https://prove2.me/theorems/cbb3dc9d-f6fd-5622-8f23-1f0a47b140b8
-- title:
--   Pi Seen C
-- statement:
--   Definitions and structural lemmas for Pi Seen C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenC.lean

import Definitions.hex_05.hex_f2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenB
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
open scoped ENNReal Pointwise
namespace DiscreteGroups.T1.G.Dcy
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end DiscreteGroups.T1.G.Dcy
end


