-- Prove2me | Definitions.hex_a6.hex_d2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SpBlkSurj
-- name    : ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SpBlkSurj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:59:23.237137+00:00
-- url     : https://prove2.me/theorems/a6d2e9f3-8937-581b-811c-fa31f262dbb4
-- title:
--   Sp Blk Surj
-- statement:
--   Definitions and structural lemmas for Sp Blk Surj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SpBlkSurj.lean

import Definitions.hex_81.hex_66.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Statement
import Definitions.hex_b0.hex_7e.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitD
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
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
open Matrix TensorProduct ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ} {ε : Fin n → Bool}
end ReciprocityTheory.ChartRestriction.TR.Weyl


