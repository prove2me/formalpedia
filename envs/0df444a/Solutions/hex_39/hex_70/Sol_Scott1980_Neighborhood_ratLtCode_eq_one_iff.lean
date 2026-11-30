-- Prove2me | solution 1 for Scott1980.Neighborhood.ratLtCode_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:09:23.240958+00:00
-- url     : https://prove2.me/submissions/bf9e98c4-f9a4-4f6e-b5ff-d82cccfa502b

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Theorems.hex_ee.hex_a8.Thm_Scott1980_Neighborhood_ratLeCode_eq_one_iff
import Theorems.hex_1c.hex_e6.Thm_Scott1980_Neighborhood_ratLeCode_le_one

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (c1 c2 : ℕ) :
    ratLtCode (Nat.pair c1 c2) = 1 ↔ decodeRat c1 < decodeRat c2 := by
  unfold ratLtCode
  rw [unpair_pair_fst, unpair_pair_snd]
  have h1 := ratLeCode_le_one (Nat.pair c2 c1)
  rw [show (1 : ℕ) - ratLeCode (Nat.pair c2 c1) = 1 ↔ ratLeCode (Nat.pair c2 c1) = 0 from by omega,
    show ratLeCode (Nat.pair c2 c1) = 0 ↔ ¬ ratLeCode (Nat.pair c2 c1) = 1 from by omega,
    ratLeCode_eq_one_iff, not_le]
end Scott1980.Neighborhood
