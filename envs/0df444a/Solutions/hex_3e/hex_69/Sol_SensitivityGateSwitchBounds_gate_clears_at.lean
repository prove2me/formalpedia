-- Prove2me | solution 1 for SensitivityGateSwitchBounds.gate_clears_at
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:03:40.791397+00:00
-- url     : https://prove2.me/submissions/8888ee07-9ba4-4bd4-97f6-11cb65bbb0b3

import Definitions.hex_f8.hex_ff.Def_Sensitivity214439_Phase0_Solutions_GateSwitchBounds
import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Definitions.hex_85.hex_85.Def_Sensitivity214439_Phase0_Solutions_SocketGateConstruction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SensitivityGateSwitchBounds
end SensitivityGateSwitchBounds
namespace SensitivityGuardEvents
end SensitivityGuardEvents
namespace SensitivityProfile456
end SensitivityProfile456
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction
namespace SensitivitySocketEventSupport
end SensitivitySocketEventSupport
namespace SensitivityStrictGateStates
end SensitivityStrictGateStates


/-!
Strict identity switches between different parent rows are supported on one
child socket selected by a separating guard. In the lowering orientation the
child B profile pays for the event. In the raising orientation the unary A
profile suffices, while an unchanged paired mate fixes the child color and
permits the sharper C profile.
-/
open SensitivityGateSwitchBounds
open scoped Classical
open SensitivityRankedConstruction SensitivityProfile456 SensitivityGuardEvents
open SensitivityStrictGateStates SensitivitySocketEventSupport
variable {V S I Color : Type} {L core : ℕ}


theorem passes_mono {I Color : Type} {L : ℕ} {row : RowFamily I Color L} (hnested : Nested row)
    {a b : ℕ} (hab : a ≤ b) {x : I → Bool} (h : passes row b x) : passes row a x := by
  obtain ⟨j, hj, c, hc⟩ := h
  have ha : a < L := lt_of_le_of_lt hab (hj ▸ j.isLt)
  refine ⟨⟨a, ha⟩, rfl, c, hnested c ⟨a, ha⟩ j x (Fin.le_def.2 (by simp; omega)) hc⟩

theorem active_mono {V S I Color : Type} {L : ℕ} {row : RowFamily I Color L} (hnested : Nested row)
    {a b : ℕ} (hab : a ≤ b) {x : ((V × S) × I) → Bool} {chk : Finset (V × S)}
    (h : guardActive row b x chk) : guardActive row a x chk := by
  obtain ⟨s, hs, hp⟩ := h
  exact ⟨s, hs, passes_mono hnested hab hp⟩

theorem count_mono {V S I Color : Type} {L : ℕ} {row : RowFamily I Color L} (hnested : Nested row)
    (guards : GuardFamily V S) (v : V) {a b : ℕ} (hab : a ≤ b) (x : ((V × S) × I) → Bool) :
    guardCount row guards v b x ≤ guardCount row guards v a x := by
  apply Finset.card_le_card
  intro c hc
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, active_mono hnested hab hc.2⟩

theorem count_zero_of {V S I Color : Type} {L : ℕ} {row : RowFamily I Color L}
    (guards : GuardFamily V S) (v : V) (a : ℕ) (x : ((V × S) × I) → Bool)
    (h : ∀ c ∈ guards v, ¬ guardActive row a x c) : guardCount row guards v a x = 0 := by
  unfold guardCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact h

theorem _root_.solution {row : RowFamily I Color L} (hnested : Nested row)
    (guards : GuardFamily V S) (recipe : GateRecipe S L)
    (v : V) (j cutoff : Fin L) (hforbid : ForbidsAt recipe j cutoff)
    (x : ((V × S) × I) → Bool) (hrow : gateRow row guards recipe v j x) :
    ∀ check ∈ guards v, ¬ guardActive row cutoff.val x check  := by
  intro check hc ha
  obtain ⟨hs, hh, _⟩ := hrow
  rcases hforbid with ⟨h0, hle⟩ | hle
  · rw [h0] at hs
    have ha' := active_mono hnested hle ha
    have : check ∈ (guards v).filter (guardActive row (recipe.soft j) x) := Finset.mem_filter.2 ⟨hc, ha'⟩
    unfold guardCount at hs
    have := Finset.card_pos.2 ⟨check, this⟩
    omega
  · exact hh check hc (active_mono hnested hle ha)


