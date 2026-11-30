-- Prove2me | solution 1 for N4Code.W3mem_reflect_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:15:45.152711+00:00
-- url     : https://prove2.me/submissions/0aefe997-c766-4003-8402-2b2a449c0105

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_9b.hex_f7.Thm_N4Code_Even_add_of_iff

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (d w3 w6 : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6)) (h36 : count C 3 ≤ count C 6) :
    W3mem C d w3 w6 ↔
      W3primeMem C d (w6 - (count C 6 - count C 3) / 2) (w3 + (count C 6 - count C 3) / 2) := by
  unfold W3mem W3primeMem
  have hsub_even : Even (count C 6 - count C 3) := (Nat.even_sub h36).2 hpar36.symm
  rcases hsub_even with ⟨r, hr⟩
  have hr2 : count C 6 - count C 3 = 2 * r := by omega
  have hdiv : (count C 6 - count C 3) / 2 = r := by
    rw [hr2, Nat.mul_div_right r (by decide : 0 < 2)]
  rw [hdiv]
  have hpar_sum : Even (count C 3 + count C 6) := Even_add_of_iff hpar36
  rcases hpar_sum with ⟨k, hk⟩
  constructor
  · intro h
    rcases h with ⟨hsum, hdiff, hth, hw3, hw6⟩
    have hrle : r ≤ w6 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · intro h
    rcases h with ⟨hsum, hdiff, hth, _hw3', _hw6'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · omega
end N4Code
