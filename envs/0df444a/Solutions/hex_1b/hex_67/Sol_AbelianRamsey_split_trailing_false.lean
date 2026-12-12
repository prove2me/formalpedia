-- Prove2me | solution 1 for AbelianRamsey.split_trailing_false
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:23:01.039653+00:00
-- url     : https://prove2.me/submissions/35a4dac6-a80f-4dee-9a3f-81b23158b5e8

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E
import Theorems.hex_82.hex_01.Thm_AbelianRamsey_split_leading_false

open AbelianRamsey

theorem solution (u : List Bool) (hmem : true ∈ u) :
    ∃ pre s, u = pre ++ [true] ++ List.replicate s false := by
  have hrev : true ∈ u.reverse := List.mem_reverse.mpr hmem
  rcases split_leading_false u.reverse hrev with ⟨s, rest, heq⟩
  have h2 : u = (List.replicate s false ++ [true] ++ rest).reverse := by
    rw [← heq, List.reverse_reverse]
  rw [List.reverse_append, List.reverse_append, List.reverse_replicate] at h2
  exact ⟨rest.reverse, s, by simpa [List.append_assoc] using h2⟩
