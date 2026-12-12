-- Prove2me | Definitions.hex_4e.hex_1a.Def_MTightCornerFloodDecay
-- name    : MTightCornerFloodDecay
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:34:56.8957+00:00
-- url     : https://prove2.me/theorems/4e1ab841-7671-512a-bd3d-06dc42c763ab
-- title:
--   Matroid prophet module Submission.TightCorner.FloodDecay
-- statement:
--   Module `Submission.TightCorner.FloodDecay` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/FloodDecay.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_35.hex_a1.Def_MTightCornerFloodBasic
import Definitions.hex_ee.hex_22.Def_MOAIProbabilityMatroidProphetCandidates
import Definitions.hex_38.hex_de.Def_MOAIProbabilityMatroidProphetAdaptiveResampling
import Definitions.hex_77.hex_56.Def_MOAIProbabilityMatroidProphetProductRestriction
import Mathlib.Tactic.Linarith

/-! Geometric decay for the overload of candidates. The filter V is fixed but
may be just one weight level; the greedy scan is still on all labels. -/
namespace TightCorner.Flood
open Finset OAI.MatroidProphet OAI.MatroidProphet.Candidates
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) (time : Fin n → ℕ)
variable (ht : Function.Injective time) (V : Finset (Fin n))

def bucket (H : Finset (Fin n)) := V.filter fun e => e ∉ H ∧ e ∉ M.closure (prior time H e)

private theorem prior_bucket (e : Fin n) (H : Finset (Fin n)) :
    earlier time (bucket M time V (insert e H)) e = earlier time (bucket M time V H) e := by
  ext a
  simp only [earlier,bucket,mem_filter]
  by_cases ha : time a < time e
  · have he : prior time (insert e H) a = prior time H a := by
      ext z; simp only [prior,Set.mem_ofPred_eq,mem_insert]; grind
    have hn : a ≠ e := fun h => ha.ne (congrArg time h)
    simp [he,hn]
  · simp [ha]

variable (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
include ht hr hr' in
private theorem load_cost (j : ℕ) :
    let E := bitsExpectation (fun _ : Fin n => r) univ
    let U := bucket M time V
    r * E (fun H => load M hE j (U H)) ≤
      (1-r) * E (fun H => (natRank M (pool M hE j (U H)) : ℝ)) := by
  intro E U
  let visible (e : Fin n) (H : Finset (Fin n)) := e ∈ V ∧ e ∉ M.closure (prior time H e) ∧
    e ∈ pool M hE j (earlier time (U H) e)
  have hp (e : Fin n) (H : Finset (Fin n)) : visible e (insert e H) ↔ visible e H := by
    simp only [visible,U,prior_insert_self,prior_bucket]
  let neg (e : Fin n) (H : Finset (Fin n)) : ℝ := if e ∈ H then 0 else if visible e H then 1 else 0
  let pos (e : Fin n) (H : Finset (Fin n)) : ℝ := if e ∈ H then (if visible e H then 1 else 0) else 0
  have hn (H : Finset (Fin n)) : load M hE j (U H) ≤ ∑ e, neg e H := by
    refine (scan M hE time ht j (U H)).trans_eq ?_
    have hz : ∑ e ∈ U H, neg e H = ∑ e, neg e H := by
      apply sum_subset (subset_univ _)
      intro e _ hn
      simp only [neg,visible,U,bucket,mem_filter] at hn ⊢
      split_ifs <;> grind
    rw [← hz]
    apply sum_congr rfl
    intro e he
    obtain ⟨hv,hh,hx⟩ := mem_filter.mp he
    simp [neg,visible,hv,hh,hx]
  have hy (H : Finset (Fin n)) : ∑ e, pos e H ≤ (natRank M (pool M hE j (U H)) : ℝ) := by
    let S := univ.filter fun e => e ∈ H ∧ visible e H
    have hsub : (S : Set (Fin n)) ⊆ greedy M time H := by
      intro e he
      obtain ⟨heH,_,hx,_⟩ := (mem_filter.mp he).2
      exact mem_filter.mpr ⟨heH,hx⟩
    have hs : (S : Set (Fin n)) ⊆ pool M hE j (U H) := by
      intro e he
      exact pool_mono M hE j (D := (earlier time (U H) e : Set (Fin n)))
        (Finset.coe_subset.mpr (filter_subset _ _)) (mem_filter.mp he).2.2.2.2
    have hi := (greedy_indep M time ht H (fun e _ => by simp [hE])).subset hsub
    have hh := natRank_mono M hs
    rw [natRank_eq_ncard_of_indep M hi,Set.ncard_coe_finset] at hh
    have he : ∑ e, pos e H = (S.card : ℝ) := by
      rw [show (S.card : ℝ) = ∑ _e ∈ S, (1 : ℝ) by simp]
      unfold S; rw [sum_filter]; apply sum_congr rfl; intro e _; simp [pos,ite_and]
    rw [he]; exact_mod_cast hh
  have he : r * E (fun H => ∑ e, neg e H) = (1-r) * E (fun H => ∑ e, pos e H) := by
    unfold E
    rw [bitsExpectation_sum _ _ univ neg,bitsExpectation_sum _ _ univ pos,mul_sum,mul_sum]
    exact sum_congr rfl (fun e _ => expectation_rate_balance r univ e (mem_univ _) (visible e) (hp e) 1)
  refine (mul_le_mul_of_nonneg_left (bitsExpectation_mono _ (fun _ => hr) (fun _ => hr') univ
    (fun H _ => hn H)) hr).trans (he.le.trans ?_)
  exact mul_le_mul_of_nonneg_left (bitsExpectation_mono _ (fun _ => hr) (fun _ => hr') univ
    (fun H _ => hy H)) (sub_nonneg.mpr hr')

include ht hr hr' in
theorem decay (j : ℕ) :
    let E := bitsExpectation (fun _ : Fin n => r) univ
    let U := bucket M time V
    E (fun H => load M hE j (U H)) ≤ (1-r)^j * E (fun H => ((U H).card : ℝ)) := by
  intro E U
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact bitsExpectation_mono _ (fun _ => hr) (fun _ => hr') univ (fun H _ => load_zero M hE (U H))
  | succ j ih =>
    have h1 : E (fun H => load M hE (j+1) (U H)) +
        E (fun H => (natRank M (pool M hE (j+1) (U H)) : ℝ)) ≤ E (fun H => load M hE j (U H)) := by
      unfold E; rw [← bitsExpectation_add]
      exact bitsExpectation_mono _ (fun _ => hr) (fun _ => hr') univ (fun H _ => load_next M hE j (U H))
    have h2 := load_cost M hE time ht V r hr hr' (j+1)
    dsimp only at h2
    rw [pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hr'))
    unfold U E at h1 ⊢
    linarith only [h2,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hr')]

end
end TightCorner.Flood


