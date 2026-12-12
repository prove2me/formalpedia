-- Prove2me | solution 1 for NonlinearChoiDegreeD.walsh_hadamard_odd_multiplicity_forces_perm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:15:13.950502+00:00
-- url     : https://prove2.me/submissions/0742e923-106a-4622-b95b-e3671292aba9

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H
import Theorems.hex_b4.hex_de.Thm_NonlinearChoiDegreeD_allOdd_sum_ge_len
import Theorems.hex_8d.hex_62.Thm_NonlinearChoiDegreeD_allOdd_sum_le_len_succ_forces_allOne

open NonlinearChoiDegreeD

theorem solution (m1 : Nat) (tail : List Nat)
    (hsum : m1 + sumNat tail = 1 + tail.length)
    (hodd : allOdd tail) :
    m1 = 1 ∧ allOne tail := by
  have hge := allOdd_sum_ge_len tail hodd
  have htail_le : sumNat tail ≤ tail.length + 1 := by omega
  have hone := allOdd_sum_le_len_succ_forces_allOne tail hodd htail_le
  have hsum_eq : sumNat tail = tail.length := by
    clear hsum hge htail_le hodd
    induction tail with
    | nil => rfl
    | cons x tl ih =>
      rcases hone with ⟨hx, htl⟩
      simp [sumNat, hx, ih htl]
      omega
  exact ⟨by omega, hone⟩
