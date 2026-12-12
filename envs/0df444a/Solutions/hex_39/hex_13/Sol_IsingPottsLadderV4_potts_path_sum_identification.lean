-- Prove2me | solution 1 for IsingPottsLadderV4.potts_path_sum_identification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:46:23.416779+00:00
-- url     : https://prove2.me/submissions/5cd2f4b3-28ba-4d40-a5e2-79c0d7598219

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_84.hex_eb.Thm_IsingPottsLadderV4_listSum_natStates
import Theorems.hex_44.hex_79.Thm_IsingPottsLadderV4_listSum_scale
import Theorems.hex_d8.hex_73.Thm_IsingPottsLadderV4_microscopic_tail_sum_eq_transferPow
import Theorems.hex_06.hex_88.Thm_IsingPottsLadderV4_potts_transferPow_eq_pottsApplyPow
import Theorems.hex_8b.hex_68.Thm_IsingPottsLadderV4_sumFin_congr

open IsingPottsLadderV4

theorem solution (q : Nat) (a b : Int) (f g : Nat → Int) (n : Nat) :
    microscopicOpenPathSum (natStates q) (pottsMat a b) f g n =
    sumFin (fun s => f s * pottsApplyPow q a b g n s) q := by
  unfold microscopicOpenPathSum
  rw [listSum_natStates]
  apply sumFin_congr
  intro s0 _
  have heq : (fun tail => f s0 * g (finalSpin s0 tail) * edgeWeightProd (pottsMat a b) s0 tail) =
      (fun tail => f s0 * (g (finalSpin s0 tail) * edgeWeightProd (pottsMat a b) s0 tail)) :=
    funext (fun _ => by grind)
  rw [heq, listSum_scale, microscopic_tail_sum_eq_transferPow, potts_transferPow_eq_pottsApplyPow]
