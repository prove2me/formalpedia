-- Prove2me | Definitions.hex_46.hex_af.Def_MTightCornerRecordRoleProbability
-- name    : MTightCornerRecordRoleProbability
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:39:01.33011+00:00
-- url     : https://prove2.me/theorems/46af4697-0d4a-5243-9930-4da85391dcaa
-- title:
--   Matroid prophet module Submission.TightCorner.RecordRoleProbability
-- statement:
--   Module `Submission.TightCorner.RecordRoleProbability` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/RecordRoleProbability.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_76.hex_a1.Def_MTightCornerRecordSeed
import Definitions.hex_04.hex_22.Def_MTightCornerRecordSignPatterns
import Definitions.hex_67.hex_9f.Def_MTightCornerParameters

/-!
Coordinatewise product-probability wrapper for the generator/witness/residual roles
used in the projected-residual argument.  It isolates seed counting from the separate
matroid proof that the role sets are fixed before the relevant mask bits are exposed.
-/
namespace TightCorner

open OAI.MatroidProphet MeasureTheory

noncomputable section

/-- Local D-bit event in the exact record seed. -/
def roleD (x : RecordLocalSeed) : Prop :=
  recordBitCode (recordLocalDTranspose x).1 < 131

/-- Local C-bit event in the exact record seed. -/
def roleC (x : RecordLocalSeed) : Prop :=
  recordBitCode (recordLocalCTranspose x).1 < 31840

/-- The local condition assigned to a generator, witness, residual, or unused label. -/
def recordRoleConstraint {n : ℕ} (J Z R : Finset (Fin n))
    (e : Fin n) (x : RecordLocalSeed) : Prop :=
  if e ∈ J then roleD x
  else if e ∈ Z then ¬ roleD x ∧ ¬ roleC x
  else if e ∈ R.filter (fun e => e ∉ J) then roleD x ∨ roleC x
  else True

end
end TightCorner


