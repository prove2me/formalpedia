-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.completion_partialG_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:04:19.044985+00:00
-- url     : https://prove2.me/submissions/d28dad94-4231-4aeb-bb75-cde795d1079c

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_cb.hex_18.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionQ_at_used

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (data₁ data₂ : LowerCompletionData p d T) (hT : 1 ≤ T)
    (hdelta : data₁.delta = data₂.delta)
    (hsteps₁ : ∀ t < T,
      (∀ s < t, data₁.sigma s ≠ data₁.sigma t) ∧
      (data₁.xi t = 1 ∨ data₁.xi t = -1) ∧
      ResistingMaximumAt data₁ t)
    (hsteps₂ : ∀ t < T,
      (∀ s < t, data₂.sigma s ≠ data₂.sigma t) ∧
      (data₂.xi t = 1 ∨ data₂.xi t = -1) ∧
      ResistingMaximumAt data₂ t) (x : Point d) :
    data₂.partialG (T - 1)
      (completionQ data₁ data₂ (fun t ht => (hsteps₁ t ht).1)
        (fun t ht => (hsteps₂ t ht).1) x) =
      data₁.partialG (T - 1) x := by
  have hlast : T - 1 < T := by omega
  let Q := completionQ data₁ data₂ (fun t ht => (hsteps₁ t ht).1)
    (fun t ht => (hsteps₂ t ht).1)
  have hpiece : ∀ i < T,
      data₂.xi i * Q x (data₂.sigma i) - (i : ℝ) * data₂.delta =
        data₁.xi i * x (data₁.sigma i) - (i : ℝ) * data₁.delta := by
    intro i hi
    have hQ := completionQ_at_used data₁ data₂
      (fun t ht => (hsteps₁ t ht).1) (fun t ht => (hsteps₂ t ht).1)
      x ⟨i, hi⟩
    change Q x (data₂.sigma i) =
      (data₁.xi i * data₂.xi i) * x (data₁.sigma i) at hQ
    rw [hQ, ← hdelta]
    rcases (hsteps₁ i hi).2.1 with h1 | h1 <;>
      rcases (hsteps₂ i hi).2.1 with h2 | h2 <;> rw [h1, h2] <;> ring
  apply le_antisymm
  · obtain ⟨i, hi, hiEq⟩ := ((hsteps₂ (T - 1) hlast).2.2 (Q x)).2
    have hiT : i < T := lt_of_le_of_lt hi hlast
    rw [hiEq, hpiece i hiT]
    exact ((hsteps₁ (T - 1) hlast).2.2 x).1 i hi
  · obtain ⟨i, hi, hiEq⟩ := ((hsteps₁ (T - 1) hlast).2.2 x).2
    have hiT : i < T := lt_of_le_of_lt hi hlast
    rw [hiEq, ← hpiece i hiT]
    exact ((hsteps₂ (T - 1) hlast).2.2 (Q x)).1 i hi
end V7.Stage5AboveTwoLowerS5A2Envelope
