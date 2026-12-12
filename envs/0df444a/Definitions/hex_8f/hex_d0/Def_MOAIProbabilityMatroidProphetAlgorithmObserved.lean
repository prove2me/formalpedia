-- Prove2me | Definitions.hex_8f.hex_d0.Def_MOAIProbabilityMatroidProphetAlgorithmObserved
-- name    : MOAIProbabilityMatroidProphetAlgorithmObserved
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:11:47.667203+00:00
-- url     : https://prove2.me/theorems/8fd091a8-6c97-5eb2-97fe-1917ee79f931
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Algorithm.Observed
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Algorithm.Observed` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Algorithm/Observed.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_74.hex_21.Def_MOAIProbabilityMatroidProphetAlgorithmFeasible

namespace OAI

namespace MatroidProphet.MainAlgorithm
open Set Finset
variable {n : ℕ}

lemma candidate_congr (M : Matroid (Fin n)) (d : MainMasks n)
    (s s' : Fin n → Option ℤ) (h : ∀ e ∈ d.H, s e = s' e) (e : Fin n) (w : Option ℤ) :
    candidate M d s e w ↔ candidate M d s' e w := by
  have heq : {f | f ∈ d.H ∧ higher f (s f) e w} = {f | f ∈ d.H ∧ higher f (s' f) e w} := by
    ext f
    by_cases hf : f ∈ d.H
    · simp only [Set.mem_ofPred_eq, hf, true_and, h f hf]
    · simp [hf]
  simp only [candidate, heq]

lemma listed_congr (M : Matroid (Fin n)) (d : MainMasks n)
    (s s' : Fin n → Option ℤ)
    (hH : ∀ e ∈ d.H, s e = s' e) (hD : ∀ e ∈ d.D, s e = s' e) :
    listed M d s = listed M d s' := by
  classical
  unfold listed
  apply Finset.biUnion_congr rfl
  intro e he
  have hc := candidate_congr M d s s' hH e (s e)
  rw [hD e he] at hc
  simp only [hD e he, hc]

lemma groups_congr (M : Matroid (Fin n)) (d : MainMasks n)
    (s s' : Fin n → Option ℤ)
    (hH : ∀ e ∈ d.H, s e = s' e) (hD : ∀ e ∈ d.D, s e = s' e) :
    groups M d s = groups M d s' := by
  rw [groups, groups, listed_congr M d s s' hH hD]

lemma groupMask_congr (M : Matroid (Fin n)) (d : MainMasks n)
    (s s' : Fin n → Option ℤ) (mask : Finset (Fin n))
    (hH : ∀ e ∈ d.H, s e = s' e) (hD : ∀ e ∈ d.D, s e = s' e)
    (hmask : ∀ e ∈ mask, s e = s' e) :
    groupMask M d s mask = groupMask M d s' mask := by
  funext j
  ext e
  by_cases he : e ∈ mask
  · have hc := candidate_congr M d s s' hH e (s e)
    rw [hmask e he] at hc
    simp only [groupMask, Set.mem_ofPred_eq, he, true_and,
      hmask e he, hc, groups_congr M d s s' hH hD]
  · simp [groupMask, he]

lemma preprocessing_congr (M : Matroid (Fin n)) (hE : M.E = Set.univ) (d : MainMasks n)
    (s s' : Fin n → Option ℤ) (h : ∀ e ∈ d.H ∪ d.D ∪ d.C, s e = s' e) :
    finalPath M hE d s = finalPath M hE d s' ∧
      birth M hE d s = birth M hE d s' ∧ assign M hE d s = assign M hE d s' := by
  classical
  have hH : ∀ e ∈ d.H, s e = s' e := fun e he => h e (mem_union_left _ (mem_union_left _ he))
  have hD : ∀ e ∈ d.D, s e = s' e := fun e he => h e (mem_union_left _ (mem_union_right _ he))
  have hC : ∀ e ∈ d.C, s e = s' e := fun e he => h e (mem_union_right _ he)
  have hgd := groupMask_congr M d s s' d.D hH hD hD
  have hgc := groupMask_congr M d s s' d.C hH hD hC
  have hgs := groups_congr M d s s' hH hD
  have hf : finalPath M hE d s = finalPath M hE d s' := by
    simp only [finalPath, hgd, hgc, hgs]
  have hb : birth M hE d s = birth M hE d s' := by
    funext e i
    simp only [birth, hgd, hgc, hgs]
  refine ⟨hf, hb, ?_⟩
  funext e w
  have hel (i : ℤ) : eligible M hE d s e i ↔ eligible M hE d s' e i := by
    simp only [eligible, hf, hb, hgs, candidate_congr M d s s' hH]
  cases w <;> simp only [assign, hel, hb]

lemma observed_preprocessing (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (r : Seed (mainSeedBits n)) (w : Weights n) :
    let s := fun e => roundedLevel weightBase (observed (hidden M hE) r w e)
    let s' := fun e => roundedLevel weightBase (w e)
    finalPath M hE (mainMasks r) s = finalPath M hE (mainMasks r) s' ∧
      birth M hE (mainMasks r) s = birth M hE (mainMasks r) s' ∧
      assign M hE (mainMasks r) s = assign M hE (mainMasks r) s' := by
  apply preprocessing_congr
  intro e he
  unfold observed
  have hm : e ∈ (hidden M hE).mask r := he
  rw [if_pos hm]

end MatroidProphet.MainAlgorithm

end OAI


