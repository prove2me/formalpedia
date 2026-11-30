-- Prove2me | Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine
-- name    : V7_Proofs_Stage3BelowTwoS3F_Machine
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:19:13.558796+00:00
-- url     : https://prove2.me/theorems/c6895489-8bdc-5b99-8796-cfdd7401510b
-- title:
--   Machine
-- statement:
--   Definitions and structural lemmas for Machine, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Machine.lean

import Definitions.hex_7f.hex_7f.Def_V7_Proofs_Stage3BelowTwoS3F_DualTrajectory
set_option autoImplicit true
namespace V7.Stage3BelowTwoS3F
noncomputable local instance machinePropDecidable (q : Prop) : Decidable q :=
  Classical.propDecidable q
noncomputable def normalizedGradient (M D : ℝ) (obs : Observation d) : Point d :=
  (1 / (M * D)) • obs.gradient
noncomputable def cocoCheck (before after : Observation d) :
    ObservableGuardCheck d := ⟨.cocoercivity, before, after⟩
noncomputable def checkHolds (p M : ℝ) (check : ObservableGuardCheck d) : Prop :=
  BregmanRemainder
      { value := fun x => if x = check.xPair.point then check.xPair.value
          else if x = check.yPair.point then check.yPair.value else 0
        gradient := fun x => if x = check.xPair.point then check.xPair.gradient
          else if x = check.yPair.point then check.yPair.gradient else 0 }
      check.xPair.point check.yPair.point ≥
    (lpNorm (conjugateExponent p)
      (check.xPair.gradient - check.yPair.gradient)) ^ (2 : ℕ) / (2 * M)
noncomputable def cocoPairHolds (p M : ℝ) (before after : Observation d) : Prop :=
  before.value - after.value -
      pairing after.gradient (before.point - after.point) ≥
    (lpNorm (conjugateExponent p) (before.gradient - after.gradient)) ^ (2 : ℕ) /
      (2 * M)
inductive Program (d : ℕ) : ℕ → Type where
  | query {fuel : ℕ} (point : Point d)
      (next : Observation d → Program d fuel) : Program d (fuel + 1)
  | finish {fuel : ℕ} (guards : List (ObservableGuardCheck d))
      (outcome : TrialOutcome d) : Program d fuel
abbrev PackedProgram (d : ℕ) := (fuel : ℕ) × Program d fuel
noncomputable def Program.action : PackedProgram d →
    LocalTrialAction d (PackedProgram d)
  | ⟨_, .finish guards outcome⟩ => .finish guards outcome
  | ⟨fuel + 1, .query point next⟩ => .query point fun obs => ⟨fuel, next obs⟩
noncomputable def Program.eval (oracle : PairOracle d) :
    (fuel : ℕ) → Program d fuel → List (Observation d) → TrialReport d
  | _, .finish guards outcome, history => ⟨history, guards, outcome⟩
  | fuel + 1, .query point next, history =>
      let obs := oracle.observe point
      Program.eval oracle fuel (next obs) (history ++ [obs])
noncomputable def programTrial
    (initial : ℝ → ℝ → CachedPair d → PackedProgram d) : LocalTrial d where
  State := PackedProgram d
  initial := initial
  action := Program.action
noncomputable def dualProgram (p eps M D : ℝ) (n k : ℕ)
    (center : Point d) (q r : Point d) (G : VectorSeq d)
    (previous : Observation d) (guards : List (ObservableGuardCheck d)) :
    (fuel : ℕ) → Program d fuel
  | 0 => .finish guards (.radius previous)
  | fuel + 1 =>
      let qNext := q - increment n (n - 1 - k) • belowMirrorMap p r
      .query (center + D • qNext) fun obs =>
        if lpNorm (conjugateExponent p) obs.gradient ≤ eps then
          .finish guards (.success obs)
        else
          let check := cocoCheck previous obs
          let guardsNext := guards ++ [check]
          if cocoPairHolds p M previous obs then
            let GNext : VectorSeq d := fun i =>
              if i = k + 1 then normalizedGradient M D obs else G i
            let rNext := r - weightedSum (k + 2)
              (fun i => coeffB n (n - i) (n - 1 - k)) GNext
            dualProgram p eps M D n (k + 1) center qNext rNext GNext obs
              guardsNext fuel
          else .finish guardsNext (.scale check)
def phaseOneBudget (n : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 => phaseOneBudget n fuel + 1
noncomputable def phaseOneProgram (p eps M D : ℝ) (x0 : Point d) (n k : ℕ)
    (state : PrimalState d) (previous : Observation d)
    (guards : List (ObservableGuardCheck d)) :
    (fuel : ℕ) → Program d (phaseOneBudget n fuel)
  | 0 =>
      let center := previous.point
      let G0 := normalizedGradient M D previous
      let G : VectorSeq d := fun i => if i = 0 then G0 else 0
      let r0 := -(coeffB n n n) • G0
      dualProgram p eps M D n 0 center 0 r0 G previous guards n
  | fuel + 1 =>
      let sNext := state.s - increment n k • normalizedGradient M D previous
      let vNext := belowMirrorMap p sNext
      let xNext :=
        (weight n k / weight n (k + 1)) • state.x +
        (increment n (k + 1) / weight n (k + 1)) • vNext +
        (increment n k / weight n (k + 1)) • (vNext - state.v)
      .query (x0 + D • xNext) fun obs =>
        if lpNorm (conjugateExponent p) obs.gradient ≤ eps then
          .finish guards (.success obs)
        else
          let check := cocoCheck previous obs
          let guardsNext := guards ++ [check]
          if cocoPairHolds p M previous obs then
            phaseOneProgram p eps M D x0 n (k + 1) ⟨sNext, vNext, xNext⟩
              obs guardsNext fuel
          else .finish guardsNext (.scale check)
noncomputable def belowLocalTrial (p eps : ℝ) (x0 : Point d) (n : ℕ) :
    LocalTrial d :=
  programTrial fun M D cached =>
    ⟨phaseOneBudget n n, phaseOneProgram p eps M D x0 n 0 ⟨0, 0, 0⟩
      cached.observation [] n⟩
end V7.Stage3BelowTwoS3F


