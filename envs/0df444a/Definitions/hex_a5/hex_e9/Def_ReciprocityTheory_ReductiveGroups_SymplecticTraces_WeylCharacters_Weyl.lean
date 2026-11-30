-- Prove2me | Definitions.hex_a5.hex_e9.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Weyl
-- name    : ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Weyl
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:09:10.159994+00:00
-- url     : https://prove2.me/theorems/a5e972a1-726c-5dd0-b814-be424d4efb5f
-- title:
--   Weyl
-- statement:
--   Definitions and structural lemmas for Weyl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/Weyl.lean

import Definitions.hex_3c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SqChar
import Definitions.hex_1e.hex_f9.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_UCharOf
import Definitions.hex_a6.hex_d2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SpBlkSurj
import Definitions.hex_cf.hex_80.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS.S7
end ReciprocityTheory.ChartRestriction.TR.Weyl


