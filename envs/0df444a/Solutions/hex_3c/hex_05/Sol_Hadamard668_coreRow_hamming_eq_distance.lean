-- Prove2me | solution 1 for Hadamard668.coreRow_hamming_eq_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:21:19.355653+00:00
-- url     : https://prove2.me/submissions/3d87c1fb-5f68-4239-bd9e-a60ec4972790

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_cd.hex_e3.Thm_Hadamard668_leftRowList_length
import Theorems.hex_79.hex_f3.Thm_Hadamard668_baseBlockList_length
import Theorems.hex_f5.hex_87.Thm_Hadamard668_base_shift_distance_eq_lookup
import Theorems.hex_04.hex_fd.Thm_Hadamard668_hammingInt_append


set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {a b i j : Nat}
    (ha : a < 4) (hb : b < 4)
    (hi : i < 166) :
    hammingInt (coreRowList a i) (coreRowList b j) =
      coreDistanceReducedList a i b j := by
  have hlefta := leftRowList_length ha
  have hleftb := leftRowList_length hb
  have hleft : (leftRowList a).length = (leftRowList b).length := by omega
  have hs0a := baseBlockList_length ha (by omega : 0 < 4)
  have hs1a := baseBlockList_length ha (by omega : 1 < 4)
  have hs2a := baseBlockList_length ha (by omega : 2 < 4)
  have hs3a := baseBlockList_length ha (by omega : 3 < 4)
  have hs0b := baseBlockList_length hb (by omega : 0 < 4)
  have hs1b := baseBlockList_length hb (by omega : 1 < 4)
  have hs2b := baseBlockList_length hb (by omega : 2 < 4)
  have hs3b := baseBlockList_length hb (by omega : 3 < 4)
  have hsha0 :
      (shiftList (directionBit a 0) i (baseBlockList a 0)).length = 166 := by
    unfold shiftList
    split <;> simp [List.length_rotate, hs0a]
  have hsha1 :
      (shiftList (directionBit a 1) i (baseBlockList a 1)).length = 166 := by
    unfold shiftList
    split <;> simp [List.length_rotate, hs1a]
  have hsha2 :
      (shiftList (directionBit a 2) i (baseBlockList a 2)).length = 166 := by
    unfold shiftList
    split <;> simp [List.length_rotate, hs2a]
  have hsha3 :
      (shiftList (directionBit a 3) i (baseBlockList a 3)).length = 166 := by
    unfold shiftList
    split <;> simp [List.length_rotate, hs3a]
  have hshb0 :
      (shiftList (directionBit b 0) j (baseBlockList b 0)).length = 166 := by
    unfold shiftList
    split <;> simp [List.length_rotate, hs0b]
  have hshb1 :
      (shiftList (directionBit b 1) j (baseBlockList b 1)).length = 166 := by
    unfold shiftList
    split <;> simp [List.length_rotate, hs1b]
  have hshb2 :
      (shiftList (directionBit b 2) j (baseBlockList b 2)).length = 166 := by
    unfold shiftList
    split <;> simp [List.length_rotate, hs2b]
  have hshb3 :
      (shiftList (directionBit b 3) j (baseBlockList b 3)).length = 166 := by
    unfold shiftList
    split <;> simp [List.length_rotate, hs3b]
  have hsh0 :
      (shiftList (directionBit a 0) i (baseBlockList a 0)).length =
        (shiftList (directionBit b 0) j (baseBlockList b 0)).length := by omega
  have hsh1 :
      (shiftList (directionBit a 1) i (baseBlockList a 1)).length =
        (shiftList (directionBit b 1) j (baseBlockList b 1)).length := by omega
  have hsh2 :
      (shiftList (directionBit a 2) i (baseBlockList a 2)).length =
        (shiftList (directionBit b 2) j (baseBlockList b 2)).length := by omega
  have hsh3 :
      (shiftList (directionBit a 3) i (baseBlockList a 3)).length =
        (shiftList (directionBit b 3) j (baseBlockList b 3)).length := by omega
  rw [coreRowList, coreRowList]
  simp only [List.append_assoc]
  rw [hammingInt_append hleft]
  rw [hammingInt_append hsh0]
  rw [hammingInt_append hsh1]
  rw [hammingInt_append hsh2]
  rw [base_shift_distance_eq_lookup ha hb (by omega) hi]
  rw [base_shift_distance_eq_lookup ha hb (by omega) hi]
  rw [base_shift_distance_eq_lookup ha hb (by omega) hi]
  rw [base_shift_distance_eq_lookup ha hb (by omega) hi]
  simp [coreDistanceReducedList, leftDistanceList]
  omega
end Hadamard668
