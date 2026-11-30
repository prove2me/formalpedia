-- Prove2me | solution 1 for SensitivityUnaryGainNumeric.afterGuard_iff_guardCut
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:57:56.169364+00:00
-- url     : https://prove2.me/submissions/5bdd5cdd-e147-4d92-9466-e8e36fe6a8a3

import Definitions.hex_75.hex_9f.Def_Sensitivity214439_Phase0_Solutions_UnaryGainFast
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityUnaryGainNumeric
end SensitivityUnaryGainNumeric


/-!
The accepted new guard heights form an initial interval.  Computing its two
threshold endpoints avoids enumerating all thirteen heights inside every
numeric C certificate.  The equality with the exhaustive definition is proved.
-/
open SensitivityUnaryGainNumeric


theorem agc (r : Recipe) (j : Fin 12) (s : State) (old fresh : ℕ)
    (hmono : GuardMonotone r j) (hfresh : fresh ≤ 12) :
    afterGuard r j s old fresh ↔ guardBase r j s old ∧ fresh ≤ guardCut r j s old := by
  obtain ⟨hsh, hm⟩ := hmono
  have hnb : guardNext r j s old → guardBase r j s old := by
    unfold guardNext guardBase accepts legal
    rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨by omega, h2⟩, ?_⟩
    have := hm _ h1
    exact lt_of_le_of_lt (Fin.le_def.1 this) h3
  have hcut : fresh ≤ guardCut r j s old ↔ fresh ≤ r.hard j ∧ (fresh ≤ r.soft j ∨ guardNext r j s old) := by
    unfold guardCut
    split_ifs with h
    · simp only [le_min_iff, h, or_true, and_true]; omega
    · simp only [le_min_iff, h, or_false]; omega
  rw [hcut]
  by_cases hs : r.soft j < fresh
  · by_cases hh : r.hard j < fresh
    · have h1 : ¬ afterGuard r j s old fresh := by
        unfold afterGuard accepts legal
        have : occupied (r.hard j) fresh = 1 := if_pos hh
        omega
      exact iff_of_false h1 (fun c => by omega)
    · have h1 : occupied (r.hard j) fresh = 0 := if_neg hh
      have h2 : occupied (r.soft j) fresh = 1 := if_pos hs
      have h3 : afterGuard r j s old fresh ↔ guardNext r j s old := by
        unfold afterGuard guardNext
        simp only [h1, h2, Nat.add_zero]
      rw [h3]
      constructor
      · intro h; exact ⟨hnb h, by omega, Or.inr h⟩
      · rintro ⟨_, _, h | h⟩
        · omega
        · exact h
  · have h1 : occupied (r.hard j) fresh = 0 := if_neg (by omega)
    have h2 : occupied (r.soft j) fresh = 0 := if_neg hs
    have h3 : afterGuard r j s old fresh ↔ guardBase r j s old := by
      unfold afterGuard guardBase
      simp only [h1, h2, Nat.add_zero]
    rw [h3]
    constructor
    · intro h; exact ⟨h, by omega, Or.inl (by omega)⟩
    · intro h; exact h.1

theorem _root_.solution (r : Recipe) (j : Fin 12) (s : State) (old fresh : ℕ)
    (hmono : GuardMonotone r j) (hfresh : fresh ≤ 12) :
    afterGuard r j s old fresh ↔ guardBase r j s old ∧ fresh ≤ guardCut r j s old  := by
  exact agc r j s old fresh hmono hfresh


