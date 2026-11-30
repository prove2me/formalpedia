-- Prove2me | solution 1 for N4Code.pairwiseMin_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:23.869747+00:00
-- url     : https://prove2.me/submissions/0a883074-09f2-46d2-8f8c-2b668a322c0e

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) :
    ∃ i j : Fin 4, i ≠ j ∧ pairwiseMin C = hammingDist (row C i) (row C j) := by
  have hcases : pairwiseMin C = hammingDist (row C ⟨0, by decide⟩) (row C ⟨1, by decide⟩) ∨
      pairwiseMin C = hammingDist (row C ⟨0, by decide⟩) (row C ⟨2, by decide⟩) ∨
      pairwiseMin C = hammingDist (row C ⟨0, by decide⟩) (row C ⟨3, by decide⟩) ∨
      pairwiseMin C = hammingDist (row C ⟨1, by decide⟩) (row C ⟨2, by decide⟩) ∨
      pairwiseMin C = hammingDist (row C ⟨1, by decide⟩) (row C ⟨3, by decide⟩) ∨
      pairwiseMin C = hammingDist (row C ⟨2, by decide⟩) (row C ⟨3, by decide⟩) := by
    unfold pairwiseMin
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, h1⟩
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, h2⟩
  · exact ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by decide, h3⟩
  · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, h4⟩
  · exact ⟨⟨1, by decide⟩, ⟨3, by decide⟩, by decide, h5⟩
  · exact ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide, h6⟩
end N4Code
