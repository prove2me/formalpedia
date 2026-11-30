-- Prove2me | Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
-- name    : V7_Proofs_Stage1E03_Machine
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:03:15.392383+00:00
-- url     : https://prove2.me/theorems/390c3ee2-cd32-40ba-ae56-819e68c47351
-- title:
--   Machine
-- statement:
--   Definitions and structural lemmas for Machine, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Machine.lean

import Definitions.hex_86.hex_d9.Def_V7_Proofs_Euclidean
import Definitions.hex_65.hex_f4.Def_O3_Stage10EuclideanGuards
set_option autoImplicit true
namespace V7
namespace Stage1E03
noncomputable local instance e03PropDecidable (q : Prop) : Decidable q :=
  Classical.propDecidable q
noncomputable def CheckHolds (p M : ℝ) (check : ObservableGuardCheck d) : Prop :=
  match check.kind with
  | .upperModel =>
      check.yPair.value ≤ check.xPair.value +
        pairing check.xPair.gradient (check.yPair.point - check.xPair.point) +
        (M / 2) * (lpNorm p (check.yPair.point - check.xPair.point)) ^ (2 : ℕ)
  | .gradient =>
      lpNorm (conjugateExponent p) (check.yPair.gradient - check.xPair.gradient) ≤
        M * lpNorm p (check.yPair.point - check.xPair.point)
  | .cocoercivity =>
      check.xPair.value - check.yPair.value -
          pairing check.yPair.gradient (check.xPair.point - check.yPair.point) ≥
        (lpNorm (conjugateExponent p)
          (check.xPair.gradient - check.yPair.gradient)) ^ (2 : ℕ) / (2 * M)
  | .interpolation =>
      check.xPair.value - check.yPair.value -
        pairing check.yPair.gradient (check.xPair.point - check.yPair.point) -
        (lpNorm 2 (check.xPair.gradient - check.yPair.gradient)) ^ (2 : ℕ) /
          (2 * M) ≥ 0
  | .terminalDescent =>
      check.yPair.value ≤ check.xPair.value -
        (lpNorm 2 check.xPair.gradient) ^ (2 : ℕ) / (2 * M)
noncomputable def upperCheck (oy ox : Observation d) : ObservableGuardCheck d :=
  ⟨.upperModel, oy, ox⟩
noncomputable def interpolationCheck (oi oj : Observation d) :
    ObservableGuardCheck d :=
  ⟨.interpolation, oi, oj⟩
noncomputable def terminalCheck (on ov : Observation d) :
    ObservableGuardCheck d :=
  ⟨.terminalDescent, on, ov⟩
noncomputable def allInterpolationChecks (n : ℕ)
    (obsAt : ℕ → Observation d) : List (ObservableGuardCheck d) :=
  (List.range (n + 1)).flatMap fun i =>
    (List.range (n + 1)).map fun j => interpolationCheck (obsAt i) (obsAt j)
noncomputable def evaluateChecks (p M : ℝ) :
    List (ObservableGuardCheck d) →
      Except (List (ObservableGuardCheck d) × ObservableGuardCheck d)
        (List (ObservableGuardCheck d))
  | [] => .ok []
  | check :: checks =>
      if CheckHolds p M check then
        match evaluateChecks p M checks with
        | .ok passed => .ok (check :: passed)
        | .error (prior, failed) => .error (check :: prior, failed)
      else .error ([check], check)
inductive Program (d : ℕ) : ℕ → Type where
  | query {fuel : ℕ} (point : Point d)
      (next : Observation d → Program d fuel) : Program d (fuel + 1)
  | finish {fuel : ℕ} (guards : List (ObservableGuardCheck d))
      (outcome : TrialOutcome d) : Program d fuel
abbrev PackedProgram (d : ℕ) := (fuel : ℕ) × Program d fuel
noncomputable def Program.action : PackedProgram d →
    LocalTrialAction d (PackedProgram d)
  | ⟨_, .finish guards outcome⟩ => .finish guards outcome
  | ⟨fuel + 1, .query point next⟩ =>
      .query point fun obs => ⟨fuel, next obs⟩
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
noncomputable def horizon (eps M D : ℝ) : ℕ :=
  Nat.ceil (2 * Real.sqrt (M * D / eps))
noncomputable def nextEstimateState (M : ℝ) (x0 : Point d) (k : ℕ)
    (state : O3.EuclideanEstimateState d) (oy : Observation d) :
    O3.EuclideanEstimateState d :=
  let A := O3.euclideanA k
  let a := O3.euclideanWeight A
  let sNext := state.cumulativeGradient + a • oy.gradient
  let zNext := O3.Stage8EuclideanMinimizer.euclideanPsiMinimizer M x0 sNext
  ⟨O3.euclideanBarycenter A a state.accelerated zNext, sNext⟩
noncomputable def estimateQuery (M : ℝ) (x0 : Point d) (k : ℕ)
    (state : O3.EuclideanEstimateState d) : Point d :=
  O3.euclideanBarycenter (O3.euclideanA k)
    (O3.euclideanWeight (O3.euclideanA k)) state.accelerated
    (O3.Stage8EuclideanMinimizer.euclideanPsiMinimizer M x0
      state.cumulativeGradient)
noncomputable def ogmgStep (n : ℕ) (M : ℝ) (i : ℕ)
    (state : O3.OGMGExecutionState d) (oi : Observation d) :
    O3.OGMGExecutionState d :=
  let v := state.current - M⁻¹ • oi.gradient
  let momentum :=
    ((O3.stage9Theta n i - 1) * (2 * O3.stage9Theta n (i + 1) - 1)) /
      (O3.stage9Theta n i * (2 * O3.stage9Theta n i - 1))
  let correction :=
    (2 * O3.stage9Theta n (i + 1) - 1) /
      (2 * O3.stage9Theta n i - 1)
  ⟨v + momentum • (v - state.previousV) + correction • (v - state.current), v⟩
noncomputable def terminalProgram (eps M : ℝ) (n : ℕ)
    (obsAt : ℕ → Observation d) (exec : O3.OGMGExecutionState d)
    (guards : List (ObservableGuardCheck d)) : Program d 1 :=
  let on := obsAt n
  let v := exec.current - M⁻¹ • on.gradient
  .query v fun ov =>
    let terminal := terminalCheck on ov
    let allGuards := guards ++ [terminal]
    if CheckHolds 2 M terminal then
      if lpNorm 2 on.gradient ≤ eps then
        .finish allGuards (.success on)
      else .finish allGuards (.radius on)
    else .finish allGuards (.scale terminal)
noncomputable def phaseBProgram (eps M : ℝ) (n i : ℕ)
    (exec : O3.OGMGExecutionState d) (obsAt : ℕ → Observation d)
    (guards : List (ObservableGuardCheck d)) :
    (fuel : ℕ) → Program d (fuel + 1)
  | 0 =>
      let checks := allInterpolationChecks n obsAt
      match evaluateChecks 2 M checks with
      | .error (prior, failed) => .finish (guards ++ prior) (.scale failed)
      | .ok passed => terminalProgram eps M n obsAt exec (guards ++ passed)
  | fuel + 1 =>
      let next := ogmgStep n M i exec (obsAt i)
      .query next.current fun oi =>
        phaseBProgram eps M n (i + 1) next
          (fun j => if j = i + 1 then oi else obsAt j) guards fuel
def phaseABudget (n : ℕ) : ℕ → ℕ
  | 0 => n + 1
  | fuel + 1 => phaseABudget n fuel + 2
noncomputable def phaseAProgram (eps M : ℝ) (x0 : Point d) (n k : ℕ)
    (estimate : O3.EuclideanEstimateState d)
    (last : Option (Observation d))
    (guards : List (ObservableGuardCheck d)) :
    (fuel : ℕ) → Program d (phaseABudget n fuel)
  | 0 =>
      match last with
      | none => .finish guards (.scale
          (upperCheck ⟨x0, 0, 0⟩ ⟨x0, 0, 0⟩))
      | some oU =>
          let exec : O3.OGMGExecutionState d :=
            ⟨estimate.accelerated, estimate.accelerated⟩
          phaseBProgram eps M n 0 exec (fun _ => oU) guards n
  | fuel + 1 =>
      .query (estimateQuery M x0 k estimate) fun oy =>
        let next := nextEstimateState M x0 k estimate oy
        .query next.accelerated fun ox =>
          let check := upperCheck oy ox
          if CheckHolds 2 M check then
            phaseAProgram eps M x0 n (k + 1) next (some ox)
              (guards ++ [check]) fuel
          else .finish (guards ++ [check]) (.scale check)
noncomputable def euclideanLocalTrial (eps : ℝ) (x0 : Point d) (n : ℕ) :
    LocalTrial d :=
  programTrial fun M _D _cached =>
    ⟨phaseABudget n n,
      phaseAProgram eps M x0 n 0 ⟨x0, 0⟩ none [] n⟩
end Stage1E03
end V7


