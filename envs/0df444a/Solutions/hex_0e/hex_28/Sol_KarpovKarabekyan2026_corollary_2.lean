-- Prove2me | solution 1 for KarpovKarabekyan2026.corollary_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T09:17:32.577309+00:00
-- url     : https://prove2.me/submissions/14ce577f-6b6b-48c3-8808-bdf3cc52d094
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ae.hex_9d.Thm_KarpovKarabekyan2026_corollary_1
import Theorems.hex_2d.hex_e3.Thm_KarpovKarabekyan2026_gcd_dvd_of_even
import Theorems.hex_3b.hex_e3.Thm_KarpovKarabekyan2026_gcd_dvd_iff_of_odd
import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

set_option autoImplicit false

open KarpovKarabekyan2026 in
theorem solution (n n' : ℕ) (hn : 2 ≤ n) (hn' : 2 ≤ n') (hpar : n % 2 = n' % 2) (L : List ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hm : 2 ≤ L.sum) : Attainable n L ↔ Attainable n' L := by
  rw [corollary_1 n hn L hpos hm, corollary_1 n' hn' L hpos hm]
  rcases Nat.even_or_odd n with he | ho
  · have he' : Even n' := by rw [Nat.even_iff] at he ⊢; omega
    exact iff_of_true (gcd_dvd_of_even n he L) (gcd_dvd_of_even n' he' L)
  · have ho' : Odd n' := by rw [Nat.odd_iff] at ho ⊢; omega
    rw [gcd_dvd_iff_of_odd n ho L hpos, gcd_dvd_iff_of_odd n' ho' L hpos]
