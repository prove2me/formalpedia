-- Prove2me | Definitions.hex_01.hex_13.Def_MTightCornerChenRoleEvent
-- name    : MTightCornerChenRoleEvent
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:39:55.422434+00:00
-- url     : https://prove2.me/theorems/0113e858-0142-52e6-bc6f-eaa68e6439fc
-- title:
--   Matroid prophet module Submission.TightCorner.ChenRoleEvent
-- statement:
--   Module `Submission.TightCorner.ChenRoleEvent` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenRoleEvent.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_21.hex_7f.Def_MTightCornerChenRoleClassification
import Definitions.hex_46.hex_af.Def_MTightCornerRecordRoleProbability

/-! The realized six-role event for the record seed. This deterministic step converts
mask containment and negative pivot marks to the exact event passed to the probability
bound. It does not assert that the affine family captures every realized residual. -/

namespace TightCorner
open Finset

/-- A label belongs to the D or C mask exactly when its local role predicate holds. -/
theorem recordDMask_iff_roleD {n : ℕ} (r : RecordSeed n) (e : Fin n) :
    e ∈ recordDMask r ↔ roleD (r.1 e) := by
  unfold recordDMask
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ e, h⟩⟩

theorem recordCMask_iff_roleC {n : ℕ} (r : RecordSeed n) (e : Fin n) :
    e ∈ recordCMask r ↔ roleC (r.1 e) := by
  unfold recordCMask
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ e, h⟩⟩

/-- Given the actual generators and witnesses, the six-role event holds at the realized seed.
Roles 1, 3, and 5 are excluded from the residual as required by the overlap correction. -/
theorem chen_role_event_of_masks_and_marks {n : ℕ} (r : RecordSeed n) (R : Finset (Fin n))
    (activation active witness kept parity first second : Fin n → Bool)
    (hag : ∀ e, activation e = true → active e = false)
    (haz : ∀ e, activation e = true → witness e = false)
    (hgz : ∀ e, active e = true → witness e = false)
    (hgen : ∀ e, activation e = true ∨ active e = true → e ∈ recordDMask r)
    (hwit : ∀ e, witness e = true → e ∉ recordDMask r ∧ e ∉ recordCMask r)
    (hcover : R ⊆ recordDMask r ∪ recordCMask r)
    (ha : ∀ e, activation e = true → first e = false)
    (hz : ∀ e, witness e = true → second e = false)
    (hg : ∀ e, active e = true → kept e = true → parity e = false → first e = false)
    (hR : ∀ e ∈ R, first e && second e = true) :
    let role := fun e => chenRole (activation e) (active e) (witness e) (kept e) (parity e)
    let c := recordSixRoleAssignmentClass role
    (∀ e, recordRoleConstraint (c 1 ∪ c 2 ∪ c 3 ∪ c 4) (c 5) R e (r.1 e)) ∧
      Disjoint (c 1 ∪ c 3 ∪ c 5) R := by
  classical
  dsimp only
  let role := fun e => chenRole (activation e) (active e) (witness e) (kept e) (parity e)
  let c := recordSixRoleAssignmentClass role
  change (∀ e, recordRoleConstraint (c 1 ∪ c 2 ∪ c 3 ∪ c 4) (c 5) R e (r.1 e)) ∧
    Disjoint (c 1 ∪ c 3 ∪ c 5) R
  have hc (e : Fin n) (i : Fin 6) : e ∈ c i ↔ role e = i := by
    simp [c, recordSixRoleAssignmentClass]
  constructor
  · intro e
    obtain ⟨hJ, hZ⟩ := chenRole_mask_classes (activation e) (active e) (witness e)
      (kept e) (parity e) (hag e) (haz e) (hgz e)
    unfold recordRoleConstraint
    split_ifs with hj hz' hr
    · apply (recordDMask_iff_roleD r e).mp
      apply hgen e
      apply hJ.mp
      simpa only [mem_union, hc, or_assoc] using hj
    · have hw := hwit e (hZ.mp ((hc e 5).mp hz'))
      exact ⟨fun hd => hw.1 ((recordDMask_iff_roleD r e).mpr hd),
        fun hg' => hw.2 ((recordCMask_iff_roleC r e).mpr hg')⟩
    · have ho := hcover (mem_filter.mp hr).1
      simpa only [mem_union, recordDMask_iff_roleD, recordCMask_iff_roleC] using ho
  · apply disjoint_left.mpr
    intro e he hr
    have hex := (chenRole_residual_overlap (activation e) (active e) (witness e)
      (kept e) (parity e) (first e) (second e) (hag e) (haz e) (hgz e)
      (ha e) (hz e) (hg e) (hR e hr)).1
    simp only [mem_union, hc] at he
    rcases he with (h1 | h3) | h5
    · exact hex.1 h1
    · exact hex.2.1 h3
    · exact hex.2.2 h5

end TightCorner


