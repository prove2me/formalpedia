-- Prove2me | solution 1 for NoAdjString.noAdjacentStringsCard_image
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-09-25T17:30:13.608975+00:00
-- url     : https://prove2.me/submissions/9b7daca1-3610-4269-ac76-035907065c31

import Theorems.hex_70.hex_c2.Thm_NoAdjString_noAdjacentOnes_iff_noAdjacent
import Theorems.hex_0b.hex_fa.Thm_NoAdjString_mem_noAdjacentStringsCard
import Theorems.hex_01.hex_5c.Thm_NoAdjString_mem_noAdjacentFinsetCard
import Definitions.hex_e5.hex_a7.Def_NoAdjacentBinaryStrings

open Finset Function NoAdjString

theorem solution (n k : ℕ) :
    (noAdjacentStringsCard n k).image (boolFinsetEquiv n) = noAdjacentFinsetCard n k := by
  ext s
  simp only [Finset.mem_image, mem_noAdjacentStringsCard, mem_noAdjacentFinsetCard]
  constructor
  · rintro ⟨f, ⟨hna, hk⟩, rfl⟩
    have h : (supportFinset f).noAdjacent := (noAdjacentOnes_iff_noAdjacent f).mp hna
    exact ⟨h, hk⟩
  · rintro ⟨hna, hk⟩
    let f : Fin n → Bool := (boolFinsetEquiv n).symm s
    have he : (boolFinsetEquiv n) f = s := (boolFinsetEquiv n).apply_symm_apply s
    have hfs : supportFinset f = s := by
      change (boolFinsetEquiv n) f = s; exact he
    have hn : NoAdjacentOnes f := by
      rw [noAdjacentOnes_iff_noAdjacent f, hfs]; exact hna
    have hk' : (supportFinset f).card = k := by rw [hfs]; exact hk
    exact ⟨f, ⟨hn, hk'⟩, he⟩
