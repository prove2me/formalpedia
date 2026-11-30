-- Prove2me | solution 1 for Hadamard668.topCore_hamming_eq_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:24:13.380067+00:00
-- url     : https://prove2.me/submissions/870ad928-6733-4a54-ae9c-adcb182c80e0

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_43.hex_81.Thm_Hadamard668_topPrefixList_length
import Theorems.hex_14.hex_d3.Thm_Hadamard668_topChunkList_length
import Theorems.hex_cd.hex_e3.Thm_Hadamard668_leftRowList_length
import Theorems.hex_79.hex_f3.Thm_Hadamard668_baseBlockList_length
import Theorems.hex_35.hex_64.Thm_Hadamard668_top_shift_distance_eq_lookup
import Theorems.hex_04.hex_fd.Thm_Hadamard668_hammingInt_append


set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {t a i : Nat}
    (ht : t < 4) (ha : a < 4) (hi : i < 166) :
    hammingInt (topRowList t) (coreRowList a i) =
      topCoreDistanceList t a i := by
  have hpt := topPrefixList_length ht
  have hla := leftRowList_length ha
  have hp : (topPrefixList t).length = (leftRowList a).length := by omega
  have h0t := topChunkList_length ht (by omega : 0 < 4)
  have h1t := topChunkList_length ht (by omega : 1 < 4)
  have h2t := topChunkList_length ht (by omega : 2 < 4)
  have h3t := topChunkList_length ht (by omega : 3 < 4)
  have hs0 := baseBlockList_length ha (by omega : 0 < 4)
  have hs1 := baseBlockList_length ha (by omega : 1 < 4)
  have hs2 := baseBlockList_length ha (by omega : 2 < 4)
  have hs3 := baseBlockList_length ha (by omega : 3 < 4)
  have h0 : (topChunkList t 0).length =
      (shiftList (directionBit a 0) i (baseBlockList a 0)).length := by
    unfold shiftList
    split <;> simp [List.length_rotate, h0t, hs0]
  have h1 : (topChunkList t 1).length =
      (shiftList (directionBit a 1) i (baseBlockList a 1)).length := by
    unfold shiftList
    split <;> simp [List.length_rotate, h1t, hs1]
  have h2 : (topChunkList t 2).length =
      (shiftList (directionBit a 2) i (baseBlockList a 2)).length := by
    unfold shiftList
    split <;> simp [List.length_rotate, h2t, hs2]
  have h3 : (topChunkList t 3).length =
      (shiftList (directionBit a 3) i (baseBlockList a 3)).length := by
    unfold shiftList
    split <;> simp [List.length_rotate, h3t, hs3]
  rw [topRowList, coreRowList]
  simp only [List.append_assoc]
  rw [hammingInt_append hp]
  rw [hammingInt_append h0]
  rw [hammingInt_append h1]
  rw [hammingInt_append h2]
  rw [top_shift_distance_eq_lookup ht ha (by omega) hi]
  rw [top_shift_distance_eq_lookup ht ha (by omega) hi]
  rw [top_shift_distance_eq_lookup ht ha (by omega) hi]
  rw [top_shift_distance_eq_lookup ht ha (by omega) hi]
  simp [topCoreDistanceList]
  omega
end Hadamard668
