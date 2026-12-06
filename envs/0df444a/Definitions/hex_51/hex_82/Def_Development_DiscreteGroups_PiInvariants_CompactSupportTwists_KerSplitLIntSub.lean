-- Prove2me | Definitions.hex_51.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_KerSplitLIntSub
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_KerSplitLIntSub
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:20:30.889189+00:00
-- url     : https://prove2.me/theorems/518296be-a89d-56da-adaf-cc5a7bd5ca53
-- title:
--   Ker Split LInt Sub
-- statement:
--   Definitions and structural lemmas for Ker Split LInt Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/KerSplitLIntSub.lean

import Definitions.hex_a8.hex_2b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UncutHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.E1
open scoped Classical
namespace DiscreteGroups.T1.G
attribute [local instance] borelH
end DiscreteGroups.T1.G
end


