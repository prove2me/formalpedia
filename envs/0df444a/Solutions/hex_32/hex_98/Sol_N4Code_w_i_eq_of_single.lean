-- Prove2me | solution 1 for N4Code.w_i_eq_of_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:19:40.811692+00:00
-- url     : https://prove2.me/submissions/2c94337a-1d5c-48a9-9efb-45a546d3e7b1

import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Theorems.hex_d3.hex_44.Thm_N4Code_fiber_card_eq_count
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (i : ℕ) (t : Fin n) (y : Word n)
    (hcount : count C i = 1) (ht : colVal (C t) = i) (hyt : y t = true) :
    w_i C i y = 1 := by
  have ht' : t ∈ fiber C i := by simp [fiber, ht]
  have hcard : (fiber C i).card = 1 := by
    rw [fiber_card_eq_count, hcount]
  have hfib : fiber C i = {t} := by
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    have hat : a = t := by
      have ht'a : t ∈ ({a} : Finset (Fin n)) := by
        rw [← ha]
        exact ht'
      exact (Finset.mem_singleton.mp ht'a).symm
    rw [ha, hat]
  rw [w_i_eq_card_onesOn]
  rw [hfib]
  have hone : onesOn {t} y = {t} := by
    ext u
    by_cases hu : u = t <;> simp [onesOn, hu, hyt]
  rw [hone]
  simp
end N4Code
