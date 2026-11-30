-- Prove2me | solution 1 for Hadamard668.rowOfIndex_hamming_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:31:19.726508+00:00
-- url     : https://prove2.me/submissions/f8f113be-8365-4361-b1bb-1b01c9449c03

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_d5.hex_89.Thm_Hadamard668_coreDistance_reduced_334
import Theorems.hex_3c.hex_05.Thm_Hadamard668_coreRow_hamming_eq_distance
import Theorems.hex_5b.hex_43.Thm_Hadamard668_topRow_hamming_eq_distance
import Theorems.hex_0c.hex_ee.Thm_Hadamard668_topCore_hamming_eq_distance
import Theorems.hex_29.hex_51.Thm_Hadamard668_topCoreDistance_334
import Theorems.hex_d6.hex_27.Thm_Hadamard668_topTopDistance_334
import Theorems.hex_9f.hex_02.Thm_Hadamard668_hammingInt_comm
import Theorems.hex_9c.hex_0c.Thm_Hadamard668_row_core_bounds
import Theorems.hex_e7.hex_e2.Thm_Hadamard668_div_mod_lex_order

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {r s : Nat}
    (hr : r < 668) (hs : s < 668) (hne : r ≠ s) :
    hammingInt (rowOfIndex r) (rowOfIndex s) = 334 := by
  by_cases hrt : r < 4
  · by_cases hst : s < 4
    · have horder : r < s ∨ s < r := by omega
      rcases horder with hrs | hsr
      · calc
          hammingInt (rowOfIndex r) (rowOfIndex s) =
              hammingInt (topRowList r) (topRowList s) := by
                simp [rowOfIndex, hrt, hst]
          _ = topTopDistanceList r s := topRow_hamming_eq_distance hrt hst
          _ = 334 := topTopDistance_334 hrt hst hrs
      · rw [hammingInt_comm]
        calc
          hammingInt (rowOfIndex s) (rowOfIndex r) =
              hammingInt (topRowList s) (topRowList r) := by
                simp [rowOfIndex, hrt, hst]
          _ = topTopDistanceList s r := topRow_hamming_eq_distance hst hrt
          _ = 334 := topTopDistance_334 hst hrt hsr
    · have hb := row_core_bounds (by omega) hs
      calc
        hammingInt (rowOfIndex r) (rowOfIndex s) =
            hammingInt (topRowList r)
              (coreRowList ((s - 4) / 166) ((s - 4) % 166)) := by
                simp [rowOfIndex, hrt, hst]
        _ = topCoreDistanceList r ((s - 4) / 166) ((s - 4) % 166) :=
          topCore_hamming_eq_distance hrt hb.1 hb.2
        _ = 334 := topCoreDistance_334 hrt hb.1 hb.2
  · by_cases hst : s < 4
    · have hb := row_core_bounds (by omega) hr
      rw [hammingInt_comm]
      calc
        hammingInt (rowOfIndex s) (rowOfIndex r) =
            hammingInt (topRowList s)
              (coreRowList ((r - 4) / 166) ((r - 4) % 166)) := by
                simp [rowOfIndex, hrt, hst]
        _ = topCoreDistanceList s ((r - 4) / 166) ((r - 4) % 166) :=
          topCore_hamming_eq_distance hst hb.1 hb.2
        _ = 334 := topCoreDistance_334 hst hb.1 hb.2
    · have hbr := row_core_bounds (by omega) hr
      have hbs := row_core_bounds (by omega) hs
      by_cases hrs : r < s
      · have horder := div_mod_lex_order (by omega : r - 4 < s - 4)
        have hforward :
            hammingInt
                (coreRowList ((r - 4) / 166) ((r - 4) % 166))
                (coreRowList ((s - 4) / 166) ((s - 4) % 166)) = 334 := by
          exact (coreRow_hamming_eq_distance hbr.1 hbs.1 hbr.2).trans
            (coreDistance_reduced_334 hbr.1 hbs.1 hbr.2 hbs.2 horder)
        simpa [rowOfIndex, hrt, hst] using hforward
      · have hsr : s < r := by omega
        rw [hammingInt_comm]
        have horder' := div_mod_lex_order (by omega : s - 4 < r - 4)
        have hreverse :
            hammingInt
                (coreRowList ((s - 4) / 166) ((s - 4) % 166))
                (coreRowList ((r - 4) / 166) ((r - 4) % 166)) = 334 := by
          exact (coreRow_hamming_eq_distance hbs.1 hbr.1 hbs.2).trans
            (coreDistance_reduced_334 hbs.1 hbr.1 hbs.2 hbr.2 horder')
        simpa [rowOfIndex, hrt, hst] using hreverse
end Hadamard668
