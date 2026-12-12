-- Prove2me | Definitions.hex_21.hex_7f.Def_MTightCornerChenRoleClassification
-- name    : MTightCornerChenRoleClassification
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:37:19.828966+00:00
-- url     : https://prove2.me/theorems/217fef43-8e0e-5e5f-9463-7e940aadc100
-- title:
--   Matroid prophet module Submission.TightCorner.ChenRoleClassification
-- statement:
--   Module `Submission.TightCorner.ChenRoleClassification` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenRoleClassification.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Init.Data.Fin.Lemmas

/-! The labelwise part of Chen's six-role reconstruction. `kept` is decided by
scanning the reordered second stream, not the first. An activation generator is
old (its insertion times are fixed); an omitted active generator contributes an
unknown signed score in the first stream and no score in the second. -/

namespace TightCorner

/-- The codes coincide with `RecordSixRoleAssignment`: unused, activation,
active/on-parity, active/off-parity, active/omitted, and witness. -/
def chenRole (activation active witness kept chosenParity : Bool) : Fin 6 :=
  if activation then 1 else
  if active then (if kept then (if chosenParity then 2 else 3) else 4) else
  if witness then 5 else 0

def chenGeneratorRole (r : Fin 6) : Bool := r == 1 || r == 2 || r == 3 || r == 4

def chenFirstVariable (r : Fin 6) : Bool := r == 2 || r == 3 || r == 4

def chenSecondVariable (r : Fin 6) : Bool := r == 2 || r == 3 || r == 5

def chenOverlapRole (r : Fin 6) : Bool := r == 2 || r == 4

/-- Once the activation, active and witness families are pairwise disjoint,
these flags recover the mask role and both streams' retained movable sets. -/
theorem chenRole_flags (a g z keep parity : Bool)
    (hag : a = true → g = false) (haz : a = true → z = false)
    (hgz : g = true → z = false) :
    let r := chenRole a g z keep parity
    chenGeneratorRole r = (a || g) ∧
      chenFirstVariable r = g ∧
      chenSecondVariable r = ((g && keep) || z) ∧
      (r = 1 ↔ a = true) ∧ (r = 5 ↔ z = true) ∧
      chenOverlapRole r = (g && (!keep || parity)) := by
  cases a <;> cases g <;> cases z <;> cases keep <;> cases parity <;>
    simp_all [chenRole, chenGeneratorRole, chenFirstVariable, chenSecondVariable,
      chenOverlapRole]

/-- Excluded roles have a negative pivot in one of the two tests. Each
conditional mark fact is local to one stream (e.g. a retained witness has
itself as its second pivot). No independence is used to restrict overlap. -/
theorem chenRole_residual_overlap (a g z keep parity first second : Bool)
    (hag : a = true → g = false) (haz : a = true → z = false)
    (hgz : g = true → z = false)
    (ha : a = true → first = false) (hz : z = true → second = false)
    (hg : g = true → keep = true → parity = false → first = false)
    (hR : first && second = true) :
    let r := chenRole a g z keep parity
    (r ≠ 1 ∧ r ≠ 3 ∧ r ≠ 5) ∧
      (chenGeneratorRole r = true → chenOverlapRole r = true) := by
  cases a <;> cases g <;> cases z <;> cases keep <;> cases parity <;>
    simp_all [chenRole, chenGeneratorRole, chenOverlapRole, Bool.and_eq_true]

/-- Membership tests in the record event are ordinary equality with a role code. -/
theorem chenRole_mask_classes (a g z keep parity : Bool)
    (hag : a = true → g = false) (haz : a = true → z = false)
    (hgz : g = true → z = false) :
    let r := chenRole a g z keep parity
    ((r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) ↔ (a = true ∨ g = true)) ∧
      (r = 5 ↔ z = true) := by
  have h := chenRole_flags a g z keep parity hag haz hgz
  dsimp only at h ⊢
  refine ⟨?_, h.2.2.2.2.1⟩
  simpa only [chenGeneratorRole, Bool.or_eq_true, beq_iff_eq, or_assoc] using
    (congrArg (fun b : Bool => b = true) h.1).to_iff

end TightCorner


