-- Prove2me | solution 1 for N4Code.w5_eq_w5ArgY3_of_Y3WeightCondB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:45:56.484836+00:00
-- url     : https://prove2.me/submissions/f212457a-28e3-40a6-8f71-af88993d0461

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (w3 w5 w6 : ℕ)
    (hpar53 : Even (count C 5) ↔ Even (count C 3)) (h35 : count C 3 ≤ count C 5)
    (h : Y3WeightCondB C w3 w5 w6) :
    w5 = w5ArgY3 C w3 := by
  have heq : count C 3 + 2 * w5 = count C 5 + 2 * w3 := h.2.1
  unfold w5ArgY3
  have hsub_even : Even (count C 5 - count C 3) := (Nat.even_sub h35).2 hpar53
  rcases hsub_even with ⟨k, hk⟩
  have hk2 : count C 5 - count C 3 = 2 * k := by omega
  have hdiv : (count C 5 - count C 3) / 2 = k := by
    rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
  rw [hdiv]
  omega
end N4Code
