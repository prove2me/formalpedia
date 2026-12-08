-- Prove2me | Definitions.hex_a3.hex_ce.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPair
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T05:56:27.724718+00:00
-- url     : https://prove2.me/theorems/a3ce48ec-86a5-5d4f-b111-9e43e35a8051
-- title:
--   Cusp Pair
-- statement:
--   Definitions and structural lemmas for Cusp Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/CuspPair.lean

import Definitions.hex_a8.hex_23.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairA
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
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic
  GroundTheory.Automorphic.Reduction
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Rs.JInitBnd
open scoped Pointwise
namespace DiscreteGroups.T1.G.CP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end DiscreteGroups.T1.G.CP
end


