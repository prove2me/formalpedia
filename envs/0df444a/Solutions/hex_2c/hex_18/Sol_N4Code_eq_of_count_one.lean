-- Prove2me | solution 1 for N4Code.eq_of_count_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:30.993408+00:00
-- url     : https://prove2.me/submissions/42a54c57-f243-4b05-8f45-e825606fe8fe

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C : Code n} {u v : Fin n} {i : ℕ}
    (hcnt : count C i = 1) (hu : colVal (C u) = i) (hv : colVal (C v) = i) : u = v := by
  have hcard : (Finset.univ.filter fun t : Fin n => colVal (C t) = i).card = 1 := by
    rw [count_eq_card C i] at hcnt
    exact hcnt
  have hmemu : u ∈ Finset.univ.filter fun t : Fin n => colVal (C t) = i := by simp [hu]
  have hmemv : v ∈ Finset.univ.filter fun t : Fin n => colVal (C t) = i := by simp [hv]
  rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
  have hux : u = x := by
    have : u ∈ ({x} : Finset (Fin n)) := by simpa [hx] using hmemu
    simpa using this
  have hvx : v = x := by
    have : v ∈ ({x} : Finset (Fin n)) := by simpa [hx] using hmemv
    simpa using this
  exact hux.trans hvx.symm
end N4Code
