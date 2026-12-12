-- Prove2me | Definitions.hex_ca.hex_22.Def_MOAIProbabilityMatroidProphetPivotsCompleteness
-- name    : MOAIProbabilityMatroidProphetPivotsCompleteness
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:28:34.047936+00:00
-- url     : https://prove2.me/theorems/ca22faf5-88fd-57b8-bb39-948e038b96fe
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Pivots.Completeness
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Pivots.Completeness` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Pivots/Completeness.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_73.hex_51.Def_MOAIProbabilityMatroidProphetPivotsGuarantee
import Definitions.hex_a5.hex_c9.Def_MOAIProbabilityMatroidProphetPivotsExistence

namespace OAI

namespace MatroidProphet
namespace Pivots

open Set Finset

variable {α : Type*} [Fintype α] {r q n : ℕ}

lemma recordsPivots_exists
    {α : Type u_1} [Fintype α] {r : ℕ} {q : ℕ} {n : ℕ} (M : Matroid α) (label : Occurrence r q → α)
    (test : Fin n → α) (time : Occurrence r q → ℕ)
    (oldMark : Fin r → Bool) (movableMark : Fin q → Bool)
    (hnonloop : ∀ f, test f ∉ M.closure ∅)
    (hspan : ∀ f, test f ∈ M.closure (Set.range label)) :
    ∃ t, RecordsPivots M label test time oldMark movableMark t := by
  classical
  choose pivot hpivot using fun f => exists_pivot M label time (hnonloop f) (hspan f)
  refine ⟨Finset.univ.filter (fun f => occurrenceMark oldMark movableMark (pivot f) = true), ?_⟩
  intro f
  exact ⟨pivot f, hpivot f, by simp⟩

lemma recorded_pattern_exists_of_old_spanning (M : Matroid α) (b : ℕ → α) (a : Fin q → α)
    (test : Fin n → α) (oldMark : Fin r → Bool)
    (holdspan : M.closure (oldPrefix b r) = M.E)
    (htest : ∀ f, test f ∈ M.E ∧ test f ∉ M.closure ∅)
    (time : Occurrence r q → ℕ) (horder : OldOrdered time) (htime : Function.Injective time)
    (movableMark : Fin q → Bool) :
    ∃ t ∈ markedPivotPatterns M b a test oldMark,
      RecordsPivots M (occurrenceLabel b a) test time oldMark movableMark t := by
  classical
  have hspan : ∀ f, test f ∈ M.closure (Set.range (occurrenceLabel (r := r) b a)) := by
    intro f
    have htest' : test f ∈ M.closure (oldPrefix b r) := holdspan.symm ▸ (htest f).1
    apply M.closure_subset_closure ?_ htest'
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨Sum.inl ⟨k, hk⟩, rfl⟩
  obtain ⟨t, ht⟩ := recordsPivots_exists M (occurrenceLabel b a) test time oldMark movableMark
    (fun f => (htest f).2) hspan
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, time, horder, htime, movableMark, ht⟩, ht⟩

end Pivots
end MatroidProphet

end OAI


