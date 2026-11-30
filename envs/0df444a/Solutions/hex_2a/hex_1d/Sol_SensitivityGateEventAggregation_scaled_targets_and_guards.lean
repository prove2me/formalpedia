-- Prove2me | solution 1 for SensitivityGateEventAggregation.scaled_targets_and_guards
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:08:17.781351+00:00
-- url     : https://prove2.me/submissions/0cb26dbc-ba35-4a26-b9b9-fee4c78d8bde

import Definitions.hex_85.hex_85.Def_Sensitivity214439_Phase0_Solutions_SocketGateConstruction
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Range
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SensitivityFiniteRanks
end SensitivityFiniteRanks
namespace SensitivityGateEventAggregation
end SensitivityGateEventAggregation
namespace SensitivityGuardEvents
end SensitivityGuardEvents
namespace SensitivityGuardFeeAggregation
end SensitivityGuardFeeAggregation
namespace SensitivityJointEvents
end SensitivityJointEvents
namespace SensitivityLocalNumericSemantics
end SensitivityLocalNumericSemantics
namespace SensitivityPairedGuardNumericSlices
end SensitivityPairedGuardNumericSlices
namespace SensitivityProfile456
end SensitivityProfile456
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction
namespace SensitivitySocketEventSupport
end SensitivitySocketEventSupport


/-! Summing exact own-socket and guard slices, with physical guard slots. -/
open SensitivityGateEventAggregation
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityProfile456 SensitivityJointEvents
open SensitivityFiniteRanks SensitivityGuardEvents SensitivitySocketEventSupport
open SensitivityLocalNumericSemantics SensitivityPairedGuardNumericSlices
open SensitivityGuardFeeAggregation
set_option autoImplicit false


theorem _root_.solution {V S I : Type} [Fintype V] [Fintype S] [Fintype I]
    (E : Finset ((V × S) × I)) (guards : GuardFamily V S) (v : V)
    (hsupport : ∀ bit ∈ E, bit.1.1 = v ∨ ∃ check ∈ guards v, bit.1 ∈ check)
    (scale : ℝ) (ownFee : S → ℕ) (guardFee : Finset (V × S) → ℕ)
    (hown : ∀ s, (((Finset.univ : Finset I).filter fun i => ((v,s),i) ∈ E).card : ℝ) ≤ scale * ownFee s)
    (hguard : ∀ check ∈ guards v, ((E.filter fun bit => bit.1 ∈ check).card : ℝ) ≤ scale * guardFee check) :
    (E.card : ℝ) ≤ scale * ((∑ s : S, ownFee s) + ∑ check ∈ guards v, guardFee check : ℕ)  := by
  set own : Finset ((V × S) × I) := (Finset.univ : Finset S).biUnion (fun s =>
    (((Finset.univ : Finset I).filter fun i => ((v,s),i) ∈ E)).image (fun i => ((v,s),i))) with hown'
  set gu : Finset ((V × S) × I) := (guards v).biUnion (fun check => E.filter fun bit => bit.1 ∈ check) with hgu
  have hsub : E ⊆ own ∪ gu := by
    intro bit hb
    rw [Finset.mem_union]
    rcases hsupport bit hb with h | ⟨c, hc, hm⟩
    · left
      obtain ⟨⟨a, s⟩, i⟩ := bit
      simp only at h; subst h
      simp only [hown', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
      exact ⟨s, i, hb, rfl⟩
    · right
      simp only [hgu, Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨c, hc, hb, hm⟩
  have hcard : E.card ≤ (∑ s : S, ((Finset.univ : Finset I).filter fun i => ((v,s),i) ∈ E).card)
      + ∑ check ∈ guards v, (E.filter fun bit => bit.1 ∈ check).card := by
    refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ ?_))
    · exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun s _ => Finset.card_image_le))
    · exact Finset.card_biUnion_le
  have : (E.card : ℝ) ≤ (∑ s : S, ((((Finset.univ : Finset I).filter fun i => ((v,s),i) ∈ E).card : ℕ) : ℝ))
      + ∑ check ∈ guards v, (((E.filter fun bit => bit.1 ∈ check).card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  refine le_trans this ?_
  rw [Nat.cast_add, mul_add, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum (fun s _ => hown s)) (Finset.sum_le_sum hguard)


