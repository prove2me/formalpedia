-- Prove2me | Definitions.hex_89.hex_ef.Def_MOAIProbabilityMatroidProphetAlgorithmSelection
-- name    : MOAIProbabilityMatroidProphetAlgorithmSelection
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:12:53.805477+00:00
-- url     : https://prove2.me/theorems/89ef111f-2266-5759-ab89-5ac368e20140
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Algorithm.Selection
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Algorithm.Selection` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Algorithm/Selection.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_8f.hex_d0.Def_MOAIProbabilityMatroidProphetAlgorithmObserved

namespace OAI

namespace MatroidProphet.MainAlgorithm
open Set Finset
variable {n : ℕ}

noncomputable def selection (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (π : ArrivalOrder n) : Finset (Fin n) :=
  layerGreedy M (assignedEligible (assign M hE d w) w)
    (fun b => finalPath M hE d w (b-2)) (assignedLayer (assign M hE d w) w)
    (fun e => (π.symm e).val)

lemma selection_not_observed (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (π : ArrivalOrder n)
    (e : Fin n) (he : e ∈ selection M hE d w π) : e ∉ d.H ∪ d.D ∪ d.C := by
  have hel := layerGreedy_subset M _ _ _ _ he
  have ha := assigned_some_of_eligible (assign M hE d w) w e hel
  obtain ⟨i, _, hei, _⟩ := (assign_spec M hE d w e _ _).mp ha
  exact hei.1

theorem hiddenAccepted_eq_selection (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (r : Seed (mainSeedBits n)) (w : Weights n) (π : ArrivalOrder n) :
    hiddenAcceptedThrough (hidden M hE) r w π n =
      selection M hE (mainMasks r) (fun e => roundedLevel weightBase (w e)) π := by
  classical
  have hA : accepted (core M hE) r (observed (hidden M hE) r w) w π =
      selection M hE (mainMasks r) (fun e => roundedLevel weightBase (w e)) π := by
    unfold core
    rw [layerOnlineRule_accepted]
    obtain ⟨hf, _, ha⟩ := observed_preprocessing M hE r w
    rw [hf, ha]
    rfl
  change accepted (core M hE) r (observed (hidden M hE) r w) w π \ (hidden M hE).mask r = _
  rw [hA]
  ext e
  simp only [Finset.mem_sdiff]
  constructor
  · exact fun he => he.1
  · intro he
    exact ⟨he, selection_not_observed M hE (mainMasks r) _ π e he⟩

theorem hiddenReward_eq_selection (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (r : Seed (mainSeedBits n)) (w : Weights n) (π : ArrivalOrder n) :
    hiddenReward (hidden M hE) r w π =
      ∑ e ∈ selection M hE (mainMasks r) (fun e => roundedLevel weightBase (w e)) π, w e := by
  unfold hiddenReward
  rw [hiddenAccepted_eq_selection]

theorem rounded_selection_le_hiddenReward (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (r : Seed (mainSeedBits n)) (w : Weights n) (hw : ∀ e, 0 ≤ w e) (π : ArrivalOrder n) :
    (∑ e ∈ selection M hE (mainMasks r) (fun e => roundedLevel weightBase (w e)) π,
      roundedWeight weightBase (w e)) ≤ hiddenReward (hidden M hE) r w π := by
  rw [hiddenReward_eq_selection]
  apply Finset.sum_le_sum
  intro e he
  exact roundedWeight_le (by norm_num [weightBase]) (hw e)

end MatroidProphet.MainAlgorithm

end OAI


