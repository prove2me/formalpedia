-- Prove2me | solution 1 for Scott1980.Neighborhood.splitV_mask_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:50:20.19253+00:00
-- url     : https://prove2.me/submissions/d6e24917-01f5-446f-a811-2107c28ea6d6

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
import Theorems.hex_d4.hex_db.Thm_Scott1980_Neighborhood_levelSet_splitVMin
import Theorems.hex_2a.hex_e3.Thm_Scott1980_Neighborhood_levelSet_nonempty_iff


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) :
    ∃ ℓ < 2 ^ (splitVMinLevel n + 1), (splitVUpsampled n).testBit ℓ = true := by
  have hne : (levelSet (splitVMinLevel n) (splitVMinMask n)).Nonempty := by
    rw [levelSet_splitVMin]; exact VX_nonempty n
  apply levelSet_nonempty_iff.mp
  show (levelSet (splitVMinLevel n + 1) (splitVUpsampled n)).Nonempty
  unfold splitVUpsampled
  rwa [levelSet_myUpsample (Nat.le_succ _)]
end Scott1980.Neighborhood
