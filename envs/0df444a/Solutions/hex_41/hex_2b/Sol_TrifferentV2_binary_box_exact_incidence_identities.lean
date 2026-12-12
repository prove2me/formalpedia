-- Prove2me | solution 1 for TrifferentV2.binary_box_exact_incidence_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:31:19.151913+00:00
-- url     : https://prove2.me/submissions/5dca99a2-dc01-4e49-aa03-d02749d2531d

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_7f.hex_c9.Thm_TrifferentV2_allWords_length
import Theorems.hex_a8.hex_48.Thm_TrifferentV2_binary_box_occupancy_at_most_two
import Theorems.hex_67.hex_60.Thm_TrifferentV2_countP_inBox_allWords
import Theorems.hex_02.hex_31.Thm_TrifferentV2_partition_le_two
import Theorems.hex_fe.hex_5d.Thm_TrifferentV2_sumNat_congr
import Theorems.hex_75.hex_34.Thm_TrifferentV2_sumNat_const
import Theorems.hex_8b.hex_89.Thm_TrifferentV2_sumNat_countP
import Theorems.hex_29.hex_88.Thm_TrifferentV2_sumNat_swap

open TrifferentV2 TrifferentV2.F9

theorem solution (n : Nat) (C : List Word)
    (hC : IsTrifferentCode n C) :
    countZeroBoxes n C + countSingleBoxes n C + countDoubleBoxes n C = 3 ^ n ∧
    countSingleBoxes n C + 2 * countDoubleBoxes n C = C.length * 2 ^ n := by
  have hpart := partition_le_two (allWords n) (boxOcc C)
    (fun b _ => binary_box_occupancy_at_most_two n C hC b)
  rcases hpart with ⟨h1, h2⟩
  constructor
  · unfold countZeroBoxes countSingleBoxes countDoubleBoxes
    rw [h1, allWords_length n]
  · unfold countSingleBoxes countDoubleBoxes
    rw [h2]
    have hsum1 : sumNat (allWords n) (boxOcc C) =
                 sumNat (allWords n) (fun b => sumNat C (fun x => if inBox x b then 1 else 0)) := by
      apply sumNat_congr
      intro b _
      unfold boxOcc
      exact (sumNat_countP C (fun x => inBox x b)).symm
    rw [hsum1, sumNat_swap]
    have hsum2 : sumNat C (fun x => sumNat (allWords n) (fun b => if inBox x b then 1 else 0)) =
                 sumNat C (fun _ => 2 ^ n) := by
      apply sumNat_congr
      intro x hx
      rw [sumNat_countP (allWords n) (fun b => inBox x b)]
      exact countP_inBox_allWords n x (hC.2.1 x hx)
    rw [hsum2, sumNat_const]
