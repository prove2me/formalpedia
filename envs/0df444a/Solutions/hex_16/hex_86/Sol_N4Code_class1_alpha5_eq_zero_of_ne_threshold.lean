-- Prove2me | solution 1 for N4Code.class1_alpha5_eq_zero_of_ne_threshold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:14.621934+00:00
-- url     : https://prove2.me/submissions/88e86068-785e-4c69-87d5-e11d310352ea

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_8c.hex_22.Thm_N4Code_class1_alpha5_dist_eq_threshold

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hd : d ≠ (n - 1) / 2) :
    alpha5 C t d = 0 := by
  unfold alpha5
  by_contra h
  have hpos : 0 < (Finset.univ.filter fun y : Word n => Y5 C t y ∧ dCode C y = d).card := by
    exact Nat.pos_of_ne_zero h
  rcases Finset.card_pos.mp hpos with ⟨y, hmem⟩
  have hy5 : Y5 C t y := (Finset.mem_filter.mp hmem).2.1
  have hdc : dCode C y = (n - 1) / 2 :=
    class1_alpha5_dist_eq_threshold C t htypes hcol h3 htotal y hy5
  have hd' : dCode C y = d := (Finset.mem_filter.mp hmem).2.2
  exact hd (by omega)
end N4Code
