-- Prove2me | Definitions.hex_ae.hex_d3.Def_MOAIProbabilityMatroidProphetConditionalThinning
-- name    : MOAIProbabilityMatroidProphetConditionalThinning
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:48:31.471481+00:00
-- url     : https://prove2.me/theorems/aed3bc1b-55b3-5f3f-b520-19b8a5d2fae0
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.ConditionalThinning
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.ConditionalThinning` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/ConditionalThinning.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_21.hex_8c.Def_MOAIProbabilityMatroidProphetProductSplit
import Definitions.hex_38.hex_d1.Def_MOAIProbabilityMatroidProphetThinning

namespace OAI

namespace MatroidProphet
open Set Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem conditionally_independent_thinning_rank
    (M : Matroid α) (hE : M.E = Set.univ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (V G : Finset α) (hG : G ⊆ V) (S : Set α) (hS : S ⊆ (G : Set α))
    (P : Finset α → Set α)
    (hP : ∀ A B : Finset α, B ⊆ G → P (A ∪ B) = P A) :
    t * bitsExpectation (fun _ => t) V (fun T => (conditionalRank M S (P T) : ℝ)) ≤
      bitsExpectation (fun _ => t) V
        (fun T => (conditionalRank M (S ∩ (T : Set α)) (P T) : ℝ)) := by
  classical
  have heq : bitsExpectation (fun _ => t) V (fun T => (conditionalRank M S (P T) : ℝ)) =
      bitsExpectation (fun _ => t) (V \ G) (fun A => (conditionalRank M S (P A) : ℝ)) := by
    rw [bitsExpectation_split (fun _ => t) V G hG]
    apply bitsExpectation_congr
    intro A hA
    calc
      _ = bitsExpectation (fun _ => t) G (fun _ => (conditionalRank M S (P A) : ℝ)) := by
        apply bitsExpectation_congr
        intro B hB
        rw [hP A B hB]
      _ = _ := bitsExpectation_const _ _ _
  rw [heq, ← bitsExpectation_mul_left, bitsExpectation_split (fun _ => t) V G hG]
  apply bitsExpectation_mono _ (fun _ => ht0) (fun _ => ht1)
  intro A hA
  have hdis : S ∩ (A : Set α) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨heS, heA⟩
    exact (Finset.mem_sdiff.mp (hA heA)).2 (hS heS)
  have hb := independent_thinning_rank M hE G S.toFinset
    (fun e he => hS (by simpa only [Set.mem_toFinset] using he)) (P A) t ht0 ht1
  calc
    _ ≤ bitsExpectation (fun _ => t) G
        (fun B => (conditionalRank M (S ∩ (B : Set α)) (P A) : ℝ)) := by simpa only [Finset.coe_inter, Set.coe_toFinset] using hb
    _ = _ := by
      apply bitsExpectation_congr
      intro B hB
      rw [hP A B hB]
      have hset : S ∩ ((A ∪ B : Finset α) : Set α) = S ∩ (B : Set α) := by
        rw [Finset.coe_union, Set.inter_union_distrib_left, hdis, Set.empty_union]
      rw [hset]

end MatroidProphet

end OAI


