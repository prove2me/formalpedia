-- Prove2me | solution 1 for Hadamard668.matrix668_row_dot_eq_hamming
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:40:33.982386+00:00
-- url     : https://prove2.me/submissions/5e429b4a-4b2a-4b8b-a267-8839cc2bfbc9

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_e1.hex_29.Thm_Hadamard668_intDot_hamming_signs
import Theorems.hex_fe.hex_98.Thm_Hadamard668_rowOfIndex_length
import Theorems.hex_29.hex_50.Thm_Hadamard668_source_signs_rowOfIndex
import Theorems.hex_f2.hex_b9.Thm_Hadamard668_matrix668_row_dot

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {r s : Fin 668} :
    (∑ c : Fin 668, matrix668 r c * matrix668 s c) =
      (668 : ℤ) - 2 * hammingInt (rowOfIndex r.1) (rowOfIndex s.1) := by
  rw [matrix668_row_dot]
  have hrl := rowOfIndex_length r.isLt
  have hsl := rowOfIndex_length s.isLt
  have hdot := intDot_hamming_signs
    (source_signs_rowOfIndex r.isLt)
    (source_signs_rowOfIndex s.isLt) (by omega)
  simpa [hrl, hsl] using hdot
end Hadamard668
