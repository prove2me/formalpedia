-- Prove2me | Definitions.hex_7d.hex_0b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiVecExHolds
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiVecExHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T21:24:53.943147+00:00
-- url     : https://prove2.me/theorems/7d0bb3e8-629f-535e-a736-7cabe8498f3a
-- title:
--   Pi Vec Ex Holds
-- statement:
--   Definitions and structural lemmas for Pi Vec Ex Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiVecExHolds.lean

import Definitions.hex_17.hex_6b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_SplitCentreMulTor
import Definitions.hex_f0.hex_f7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairD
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
end DiscreteGroups.T1.G.Dcy
end


