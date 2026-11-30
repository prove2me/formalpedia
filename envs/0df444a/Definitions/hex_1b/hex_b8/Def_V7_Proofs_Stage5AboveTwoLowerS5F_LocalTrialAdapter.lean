-- Prove2me | Definitions.hex_1b.hex_b8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LocalTrialAdapter
-- name    : V7_Proofs_Stage5AboveTwoLowerS5F_LocalTrialAdapter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:03:42.532689+00:00
-- url     : https://prove2.me/theorems/1bb8c688-b052-582f-a4bb-207563733e4a
-- title:
--   Local Trial Adapter
-- statement:
--   Definitions and structural lemmas for Local Trial Adapter, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/LocalTrialAdapter.lean

import Definitions.hex_3d.hex_99.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LowerTheorem
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5F
def replayTrial (trial : LocalTrial d) : trial.State → List (Observation d) → trial.State
  | state, [] => state
  | state, obs :: rest =>
      match trial.action state with
      | .query _ next => replayTrial trial (next obs) rest
      | .finish _ _ => state
def trialActionPoint (trial : LocalTrial d) (state : trial.State) (fallback : Point d) :
    Point d :=
  match trial.action state with
  | .query point _ => point
  | .finish _ _ => fallback
noncomputable def chargedTrialAlgorithm (p : ℝ) (trial : LocalTrial d) (M D eps : ℝ) :
    DeterministicExactPairAlgorithm d :=
  { nextQuery := fun x0 history =>
      match history with
      | [] => x0
      | cached :: rest =>
          trialActionPoint trial
            (replayTrial trial (trial.initial M D ⟨cached⟩) rest) x0
    output := fun x0 history =>
      if h : ∃ obs ∈ history,
          lpNorm (conjugateExponent p) obs.gradient ≤ eps then
        (Classical.choose h).point
      else x0 }
def TrialGeneratedFrom (trial : LocalTrial d) :
    trial.State → List (Observation d) → Prop
  | _, [] => True
  | state, obs :: rest =>
      match _h : trial.action state with
      | .query point next => obs.point = point ∧ TrialGeneratedFrom trial (next obs) rest
      | .finish _ _ => False
end V7.Stage5AboveTwoLowerS5F


