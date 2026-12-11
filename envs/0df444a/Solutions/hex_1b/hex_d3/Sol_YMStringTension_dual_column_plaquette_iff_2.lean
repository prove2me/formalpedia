-- Prove2me | solution 2 for YMStringTension.dual_column_plaquette_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:53:23.525738+00:00
-- url     : https://prove2.me/submissions/9b155716-ff6b-4448-bee7-ce8989252363

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (i j x1 x2 : Nat) :
    ((x1 = i ∧ x2 <= j) ↔ ¬ (x1 = i ∧ x2 + 1 <= j)) ↔ (x1 = i ∧ x2 = j) := by
  constructor
  · intro h
    by_cases hx1 : x1 = i
    · constructor
      · exact hx1
      · by_cases hle : x2 <= j
        · have hnot : ¬ (x1 = i ∧ x2 + 1 <= j) := h.mp ⟨hx1, hle⟩
          have hgt : ¬ (x2 + 1 <= j) := fun hc => hnot ⟨hx1, hc⟩
          omega
        · have hnot : ¬ (x1 = i ∧ x2 + 1 <= j) := fun hc => hle (Nat.le_of_succ_le hc.2)
          have hmem : x1 = i ∧ x2 <= j := h.mpr hnot
          exact absurd hmem.2 hle
    · have hnot : ¬ (x1 = i ∧ x2 + 1 <= j) := fun hc => hx1 hc.1
      have hmem : x1 = i ∧ x2 <= j := h.mpr hnot
      exact absurd hmem.1 hx1
  · intro ⟨hx1, hx2⟩
    constructor
    · intro _ hc; omega
    · intro _; exact ⟨hx1, by omega⟩
