-- Prove2me | solution 1 for N4Code.w5Arg_mem_Icc_of_W5mem
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T01:07:55.100841+00:00
-- url     : https://prove2.me/submissions/dc4d0bae-d173-4987-b1fb-8fbedf219b90

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

open N4Code

theorem solution {n : ℕ} (C : Code n) (d w3 w6 : ℕ)
    (hpar35 : Even (count C 5) ↔ Even (count C 6)) (h35 : count C 3 ≤ count C 5)
    (hw3 : w3 ≤ count C 3) (hW5 : W5mem C d w3 w6) :
    w5Arg C w6 ∈ Finset.Icc 0 (count C 5) := by
  rcases hW5 with ⟨hsum, hdiff, _, _, _⟩
  refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
  unfold w5Arg
  split
  · rename_i hc
    obtain ⟨u, hu⟩ := (Nat.even_sub hc).2 hpar35.symm
    omega
  · rename_i hc
    obtain ⟨u, hu⟩ := (Nat.even_sub (le_of_not_ge hc)).2 hpar35
    omega
