-- Prove2me | Definitions.hex_1e.hex_12.Def_MTightCornerChenScoreSigns
-- name    : MTightCornerChenScoreSigns
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:41:30.555928+00:00
-- url     : https://prove2.me/theorems/1e127d6c-9655-530f-bcbd-eef80dc77920
-- title:
--   Matroid prophet module Submission.TightCorner.ChenScoreSigns
-- statement:
--   Module `Submission.TightCorner.ChenScoreSigns` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenScoreSigns.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs

/-! Real signs and the shared coordinate for an active generator. For an
omitted generator the coordinate itself carries the first sign. Its second
coefficient is unused, so fixing the role does not freeze its birth parity. -/

namespace TightCorner

noncomputable def chenSignedPower (mark : Bool) (time : ℕ) : ℝ :=
  if mark then (2 : ℝ) ^ time else -(2 : ℝ) ^ time

theorem chenSignedPower_abs (mark : Bool) (time : ℕ) :
    |chenSignedPower mark time| = 2 ^ time := by
  have hp : 0 ≤ (2 : ℝ) ^ time := pow_nonneg zero_le_two _
  cases mark <;> simp [chenSignedPower, abs_of_nonneg hp]

theorem chenSignedPower_sign (mark : Bool) (time : ℕ) :
    if mark then 0 < chenSignedPower mark time else chenSignedPower mark time < 0 := by
  have hp : 0 < (2 : ℝ) ^ time := pow_pos zero_lt_two _
  cases mark <;> simpa [chenSignedPower] using hp

/-- The role-dependent sign in stream 1 is constant after role conditioning. -/
noncomputable def chenFirstActiveCoefficient (role : Fin 6) : ℝ := if role = 3 then -1 else 1

/-- Stream 2 moves only the retained off-parity role. -/
noncomputable def chenSecondActiveCoefficient (stride : ℕ) (role : Fin 6) : ℝ :=
  if role = 3 then (2 : ℝ) ^ stride else 1

/-- A single generator coordinate suffices for both pivot tests. The remaining
variable family is exactly the active generators and the negative witnesses. -/
theorem chen_active_shared_score (time stride : ℕ) (parity kept : Bool) :
    let role : Fin 6 := if kept then (if parity then 2 else 3) else 4
    let x := if kept then (2 : ℝ) ^ time else chenSignedPower parity time
    chenFirstActiveCoefficient role * x = chenSignedPower parity time ∧
    (kept = true → chenSecondActiveCoefficient stride role * x =
      chenSignedPower true (time + if parity then 0 else stride)) := by
  cases kept <;> cases parity <;>
    simp [chenFirstActiveCoefficient, chenSecondActiveCoefficient, chenSignedPower, pow_add, mul_comm]

end TightCorner


