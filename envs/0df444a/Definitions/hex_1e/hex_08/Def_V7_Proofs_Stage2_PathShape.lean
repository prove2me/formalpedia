-- Prove2me | Definitions.hex_1e.hex_08.Def_V7_Proofs_Stage2_PathShape
-- name    : V7_Proofs_Stage2_PathShape
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:53:04.858804+00:00
-- url     : https://prove2.me/theorems/1e081658-a37a-412d-908d-b128dbb8d816
-- title:
--   Path Shape
-- statement:
--   Definitions and structural lemmas for Path Shape, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2/PathShape.lean

import Definitions.hex_a6.hex_54.Def_V7_Proofs_Stage2_Geometric
set_option autoImplicit true
namespace V7
namespace Stage2
def pathScale (Ma : ℝ) (s : ℕ) : ℝ := (2 : ℝ) ^ s * Ma
noncomputable def pathRadius (G Ma : ℝ) (s j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * G / pathScale Ma s
noncomputable def pathVisit (G Ma : ℝ) (s j : ℕ) : ControllerVisit :=
  ⟨pathScale Ma s, pathRadius G Ma s j⟩
noncomputable def pathGrid (G Ma : ℝ) (S : ℕ) (lastRadius : ℕ → ℕ) :
    List ControllerVisit :=
  (List.range (S + 1)).flatMap fun s =>
    (List.range (lastRadius s + 1)).map fun j => pathVisit G Ma s j
noncomputable def advanceVisit (G : ℝ) (current : ControllerVisit)
    (report : TrialReport d) : ControllerVisit :=
  match report.outcome with
  | .success _ => current
  | .radius _ => ⟨current.M, 2 * current.D⟩
  | .scale _ => ⟨2 * current.M, G / (2 * current.M)⟩
def TransitionReport (report : TrialReport d) : Prop :=
  match report.outcome with
  | .success _ => False
  | .radius _ => True
  | .scale _ => True
end Stage2
end V7


