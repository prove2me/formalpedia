-- Prove2me | Definitions.hex_43.hex_3e.Def_MTightCornerMixedReset
-- name    : MTightCornerMixedReset
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:21:50.85791+00:00
-- url     : https://prove2.me/theorems/433e7072-fb8a-5c2f-9542-eda3b5ea449e
-- title:
--   Matroid prophet module Submission.TightCorner.MixedReset
-- statement:
--   Module `Submission.TightCorner.MixedReset` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/MixedReset.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_38.hex_de.Def_MOAIProbabilityMatroidProphetAdaptiveResampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TightCorner
open OAI.MatroidProphet Finset
variable {α β : Type*} [DecidableEq α]

/-- Bilinear reset potential for nested events. The second event does not have
 to be decided by the reveal tree. Terms are (reset A, reset B, failure A, failure B). -/
private def phi (p s a b : ℝ) := p*s - s*a + (1-p)*b

private theorem phi_inc {p s a b p' s' : ℝ} (ha : a ≤ p) (hb : b ≤ s)
    (hp : p ≤ p') (hs : s ≤ s') : phi p s a b ≤ phi p' s' a b := by
  unfold phi
  linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (ha.trans hp))]

private theorem phi_mix {p s r a b c d u v : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h0 : phi p s a b ≤ u) (h1 : phi p s c d ≤ v) :
    phi p s ((1-r)*a+r*c) ((1-r)*b+r*d) ≤ (1-r)*u+r*v := by
  have h := add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hr'))
    (mul_le_mul_of_nonneg_left h1 hr)
  have heq : phi p s ((1-r)*a+r*c) ((1-r)*b+r*d) =
      (1-r)*(p*s - s*a + (1-p)*b) + r*(p*s - s*c + (1-p)*d) := by
    show p * s - s * ((1 - r) * a + r * c) + (1 - p) * ((1 - r) * b + r * d) = _
    ring
  rw [heq]
  exact h

private theorem sdiff_step (V Q : Finset α) (e : α) :
    V \ insert e Q = V.erase e \ Q := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_erase]
  tauto

variable (A B : Finset α → Prop) [DecidablePred A] [DecidablePred B]

private theorem reveal_phi (hA : Monotone A) (hB : Monotone B) (hab : ∀ x, A x → B x)
    (q : α → ℝ) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (ok : β → Prop) [DecidablePred ok] (tree : RevealTree α β) (V I : Finset α)
    (fresh : tree.Fresh V) (spec : ∀ S ⊆ V, ok (tree.run S) ↔ A (I ∪ S)) :
    phi (bitsFailure A q V ∅) (bitsFailure B q V ∅) (bitsFailure A q V I) (bitsFailure B q V I) ≤
      bitsExpectation q V (fun S => if ok (tree.run S) then
        bitsFailure A q (V \ tree.queried S) ∅ * bitsFailure B q (V \ tree.queried S) ∅ else 0) := by
  induction tree generalizing V I with
  | leaf a =>
    by_cases ha : ok a
    · have hI : A I := by
        simpa only [RevealTree.run, union_empty] using (spec ∅ (empty_subset V)).mp ha
      simp [phi, RevealTree.run, RevealTree.queried, ha, bitsExpectation_const,
        bitsFailure_certifies A hA q V I hI, bitsFailure_certifies B hB q V I (hab I hI)]
    · have hone : ∀ J ⊆ I, bitsFailure A q V J = 1 := by
        intro J hJ
        unfold bitsFailure
        rw [← bitsExpectation_one q V]
        apply bitsExpectation_congr
        intro S hS
        have hf : ¬ A (J ∪ S) := fun h => ha ((spec S hS).mpr (hA (union_subset_union hJ Subset.rfl) h))
        simp [hf]
      simp [phi, RevealTree.run, ha, bitsExpectation_const, hone I Subset.rfl, hone ∅ (empty_subset I)]
  | query e no yes ihn ihy =>
    obtain ⟨he, hn, hy⟩ := fresh
    let W := V.erase e
    have hno (S : Finset α) (hS : S ⊆ W) : ok (no.run S) ↔ A (I ∪ S) := by
      rw [← RevealTree.run_query_no e no yes S (fun hs => notMem_erase e V (hS hs))]
      exact spec S (hS.trans (erase_subset e V))
    have hyes (S : Finset α) (hS : S ⊆ W) : ok (yes.run S) ↔ A (insert e I ∪ S) := by
      rw [← RevealTree.run_query_yes e no yes S (fun hs => notMem_erase e V (hS hs))]
      simpa only [union_insert, insert_union] using
        spec (insert e S) (insert_subset he (hS.trans (erase_subset e V)))
    refine (phi_inc (bitsFailure_forced_antitone A hA q hq0 hq1 V (empty_subset I))
      (bitsFailure_forced_antitone B hB q hq0 hq1 V (empty_subset I))
      (bitsFailure_antitone A hA q hq0 hq1 ∅ (erase_subset e V))
      (bitsFailure_antitone B hB q hq0 hq1 ∅ (erase_subset e V))).trans ?_
    rw [bitsFailure_split A q V I e he, bitsFailure_split B q V I e he]
    refine (phi_mix (hq0 e) (hq1 e) (ihn W I hn hno) (ihy W (insert e I) hy hyes)).trans_eq ?_
    have heW : e ∉ W := notMem_erase e V
    have hs := bitsExpectation_insert q W e heW (fun S =>
      if ok ((RevealTree.query e no yes).run S) then
        bitsFailure A q (V \ (RevealTree.query e no yes).queried S) ∅ *
        bitsFailure B q (V \ (RevealTree.query e no yes).queried S) ∅ else 0)
    rw [show insert e W = V from insert_erase he] at hs
    rw [hs]
    congr 1
    · congr 1
      apply bitsExpectation_congr
      intro S hS
      have hnS : e ∉ S := fun h => heW (hS h)
      simp [RevealTree.run, RevealTree.queried, hnS, sdiff_step, W]
    · congr 1
      apply bitsExpectation_congr
      intro S hS
      have hnS : e ∉ S := fun h => heW (hS h)
      simp [RevealTree.run, RevealTree.queried, hnS, sdiff_step, W]

theorem reveal_mixed (hA : Monotone A) (hB : Monotone B) (hab : ∀ x, A x → B x)
    (q : α → ℝ) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (ok : β → Prop) [DecidablePred ok] (tree : RevealTree α β) (V : Finset α)
    (fresh : tree.Fresh V) (spec : ∀ S ⊆ V, ok (tree.run S) ↔ A S) :
    bitsFailure B q V ∅ * (1 - bitsFailure A q V ∅) ≤
      bitsExpectation q V (fun S => if ok (tree.run S) then
        bitsFailure A q (V \ tree.queried S) ∅ * bitsFailure B q (V \ tree.queried S) ∅ else 0) := by
  refine le_trans ?_ (reveal_phi A B hA hB hab q hq0 hq1 ok tree V ∅ fresh
    (by simpa only [empty_union] using spec))
  unfold phi; apply le_of_eq; ring

end TightCorner


