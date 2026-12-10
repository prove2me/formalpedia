-- Prove2me | solution 1 for MindUpload.ReciprocalAudit.reciprocalCalibrationUniqueWithErasureAndError
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-10T14:09:36.223213+00:00
-- url     : https://prove2.me/submissions/b1afbc6d-642b-43ed-98f3-c8b6d802ab44

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace ReciprocalAuditAuxRa1
noncomputable section
open Classical

def disagreeAuxRa1 (x y : ℝ) : ℕ := if x = y then 0 else 1

def wrongAuxRa1 (x : ℝ) (z : Option ℝ) : ℕ :=
  match z with
  | none => 0
  | some y => disagreeAuxRa1 x y

def missingAuxRa1 (z : Option ℝ) : ℕ :=
  match z with
  | none => 1
  | some _ => 0

def mismatchAuxRa1 (a b c : ℝ) (r s t u v w : Option ℝ) : ℕ :=
  wrongAuxRa1 (a-b) r + wrongAuxRa1 (b-a) s + wrongAuxRa1 (b-c) t + wrongAuxRa1 (c-b) u +
    wrongAuxRa1 (a-c) v + wrongAuxRa1 (c-a) w

end
end ReciprocalAuditAuxRa1

open ReciprocalAuditAuxRa1

theorem solution
    (a b c x y z : ℝ) (r s t u v w : Option ℝ)
    (hmiss : missingAuxRa1 r + missingAuxRa1 s + missingAuxRa1 t + missingAuxRa1 u + missingAuxRa1 v + missingAuxRa1 w ≤ 1)
    (h1 : mismatchAuxRa1 a b c r s t u v w ≤ 1)
    (h2 : mismatchAuxRa1 x y z r s t u v w ≤ 1) :
    a-b = x-y ∧ b-c = y-z ∧ a-c = x-z := by
  -- Unfolded wrongAuxRa1-count bounds for the two models.
  have hm1 : wrongAuxRa1 (a-b) r + wrongAuxRa1 (b-a) s + wrongAuxRa1 (b-c) t + wrongAuxRa1 (c-b) u +
      wrongAuxRa1 (a-c) v + wrongAuxRa1 (c-a) w ≤ 1 := h1
  have hm2 : wrongAuxRa1 (x-y) r + wrongAuxRa1 (y-x) s + wrongAuxRa1 (y-z) t + wrongAuxRa1 (z-y) u +
      wrongAuxRa1 (x-z) v + wrongAuxRa1 (z-x) w ≤ 1 := h2
  -- A present reading cannot equal two distinct predictions; a missingAuxRa1
  -- reading is charged to `missingAuxRa1` instead.
  have coord : ∀ p q : ℝ, ∀ o : Option ℝ, p ≠ q →
      1 ≤ wrongAuxRa1 p o + wrongAuxRa1 q o + missingAuxRa1 o := by
    intro p q o hpq
    cases o with
    | none => simp [wrongAuxRa1, missingAuxRa1]
    | some y =>
        by_cases hp : p = y
        · by_cases hq : q = y
          · exfalso; apply hpq; rw [hp, hq]
          · simp [wrongAuxRa1, missingAuxRa1, disagreeAuxRa1, hp, hq]
        · simp [wrongAuxRa1, missingAuxRa1, disagreeAuxRa1, hp]
  -- Differing forward predictions also differ in the reverse direction.
  have rev1 : a-b ≠ x-y → b-a ≠ y-x := by
    intro hh h; apply hh; linarith
  have rev2 : b-c ≠ y-z → c-b ≠ z-y := by
    intro hh h; apply hh; linarith
  have rev3 : a-c ≠ x-z → c-a ≠ z-x := by
    intro hh h; apply hh; linarith
  by_cases hA : a-b = x-y <;> by_cases hB : b-c = y-z <;> by_cases hC : a-c = x-z
  · exact ⟨hA, hB, hC⟩
  · exfalso; exact hC (by linarith)
  · exfalso; exact hB (by linarith)
  · -- b-c and a-c differ: coordinates t, u, v, w each cost ≥ 1.
    exfalso
    have ct := coord (b-c) (y-z) t hB
    have cu := coord (c-b) (z-y) u (rev2 hB)
    have cv := coord (a-c) (x-z) v hC
    have cw := coord (c-a) (z-x) w (rev3 hC)
    omega
  · exfalso; exact hA (by linarith)
  · -- a-b and a-c differ: coordinates r, s, v, w each cost ≥ 1.
    exfalso
    have cr := coord (a-b) (x-y) r hA
    have cs := coord (b-a) (y-x) s (rev1 hA)
    have cv := coord (a-c) (x-z) v hC
    have cw := coord (c-a) (z-x) w (rev3 hC)
    omega
  · -- a-b and b-c differ: coordinates r, s, t, u each cost ≥ 1.
    exfalso
    have cr := coord (a-b) (x-y) r hA
    have cs := coord (b-a) (y-x) s (rev1 hA)
    have ct := coord (b-c) (y-z) t hB
    have cu := coord (c-b) (z-y) u (rev2 hB)
    omega
  · exfalso
    have cr := coord (a-b) (x-y) r hA
    have cs := coord (b-a) (y-x) s (rev1 hA)
    have ct := coord (b-c) (y-z) t hB
    have cu := coord (c-b) (z-y) u (rev2 hB)
    omega
