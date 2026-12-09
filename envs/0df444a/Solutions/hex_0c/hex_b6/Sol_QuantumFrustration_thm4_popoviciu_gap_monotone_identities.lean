-- Prove2me | solution 1 for QuantumFrustration.thm4_popoviciu_gap_monotone_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:36:10.089116+00:00
-- url     : https://prove2.me/submissions/7ef22441-7153-4a19-98f1-79539f4e660d

import Definitions.hex_4a.hex_fc.Def_QuantumFrustrationCore_9S9R8C

open QuantumFrustration QuantumFrustration.ZEis QuantumFrustration.ZCyc8

theorem solution (r delta : Int)
    (hr : r ≥ 3) :
    (r * r * delta ≥ r * (r - 1) → r * delta ≥ r - 1) ∧
    (r * r * delta ≥ 2 * r * (r - 2) → r * delta ≥ 2 * (r - 2)) := by
  constructor
  · intro h
    have hdiff : r * (r * delta - (r - 1)) ≥ 0 := by
      rw [Int.mul_sub, ← Int.mul_assoc]
      omega
    have hsplit : r * delta ≥ r - 1 ∨ r * delta < r - 1 := by omega
    rcases hsplit with hge | hlt
    · exact hge
    · have ha : 0 < r := by omega
      have hb : 0 < -(r * delta - (r - 1)) := by omega
      have hp := Int.mul_pos ha hb
      rw [Int.mul_neg] at hp
      omega
  · intro h
    have hdiff : r * (r * delta - 2 * (r - 2)) ≥ 0 := by
      rw [Int.mul_sub, ← Int.mul_assoc]
      have c1 : r * (2 * (r - 2)) = 2 * r * (r - 2) := by
        rw [← Int.mul_assoc, Int.mul_comm r 2]
      omega
    have hsplit : r * delta ≥ 2 * (r - 2) ∨ r * delta < 2 * (r - 2) := by omega
    rcases hsplit with hge | hlt
    · exact hge
    · have ha : 0 < r := by omega
      have hb : 0 < -(r * delta - 2 * (r - 2)) := by omega
      have hp := Int.mul_pos ha hb
      rw [Int.mul_neg] at hp
      omega
