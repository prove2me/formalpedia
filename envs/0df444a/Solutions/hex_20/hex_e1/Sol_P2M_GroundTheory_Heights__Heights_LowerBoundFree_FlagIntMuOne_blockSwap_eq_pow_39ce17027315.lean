-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_eq_pow_39ce17027315
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:34:14.474237+00:00
-- url     : https://prove2.me/submissions/3c431b07-371e-41f1-b70a-ed3c4cd2920f

import Mathlib
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
import Theorems.hex_7b.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_castAdd_b150664b6fd4
import Theorems.hex_d5.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_natAdd_b59ed4958f78
import Theorems.hex_10.hex_20.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_finRotate_pow_val_c4d9908c652d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
open Matrix Finset
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
theorem _root_.solution (j m : ℕ) : blockSwap j m = (finRotate (j + m)) ^ m := by
  ext x
  rw [finRotate_pow_val]
  induction x using Fin.addCases with
  | left i =>
    rw [blockSwap_castAdd, Fin.val_castAdd, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  | right r =>
    rw [blockSwap_natAdd, Fin.val_natAdd, show j + (r : ℕ) + m = r + (j + m) by ring, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
