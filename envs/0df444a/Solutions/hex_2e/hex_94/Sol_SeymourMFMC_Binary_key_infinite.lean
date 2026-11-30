-- Prove2me | solution 1 for SeymourMFMC.Binary.key_infinite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:35:42.450414+00:00
-- url     : https://prove2.me/submissions/2e292ef6-511d-40b7-bb3d-1e187d79df52

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Theorems.hex_ec.hex_1c.Thm_SeymourMFMC_Binary_exists_minCE
import Theorems.hex_d1.hex_1e.Thm_SeymourMFMC_Binary_minCE_false

namespace SeymourMFMC.Binary

theorem solution_inner {β : Type*} [DecidableEq β] [Infinite β] (L : Finset (Finset β))
    (hL : IsClutter L) (hbin : IsBinary L) (hQ6 : ¬ HasQ6Minor L) : IsMengerian L := by
  by_contra hM
  obtain ⟨L', hL'⟩ := exists_minCE L hL hbin hQ6 hM
  exact minCE_false L' hL'

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {β : Type*} [DecidableEq β] [Infinite β] (L : Finset (Finset β))
    (hL : IsClutter L) (hbin : IsBinary L) (hQ6 : ¬ HasQ6Minor L) : IsMengerian L := by
  exact SeymourMFMC.Binary.solution_inner L hL hbin hQ6
