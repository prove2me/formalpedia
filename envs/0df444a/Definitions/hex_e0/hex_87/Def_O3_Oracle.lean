-- Prove2me | Definitions.hex_e0.hex_87.Def_O3_Oracle
-- name    : O3_Oracle
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:09:47.428983+00:00
-- url     : https://prove2.me/theorems/e08771f6-fd06-44c6-b601-f3aa00912c74
-- title:
--   Oracle
-- statement:
--   Definitions and structural lemmas for Oracle, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
set_option autoImplicit true
namespace O3
abbrev OracleTrace (d : ℕ) := List (Observation d)
def oracleCallCount (trace : OracleTrace d) : ℕ := trace.length
def TraceExact (oracle : PairOracle d) (trace : OracleTrace d) : Prop :=
  ∀ o ∈ trace, o = oracle.observe o.point
def WasQueried (trace : OracleTrace d) (x : Vec d) : Prop :=
  ∃ o ∈ trace, o.point = x
inductive GuardKind where
  | upperModel
  | gradientLipschitz
  | interpolation
  deriving DecidableEq
structure GuardCheck where
  kind : GuardKind
  margin : ℝ
def GuardCheck.Holds (check : GuardCheck) : Prop := 0 ≤ check.margin
noncomputable def upperModelGuard (fx fy linear stepSq M : ℝ) : GuardCheck :=
  { kind := .upperModel
    margin := fx + linear + (M / 2) * stepSq - fy }
def gradientGuard (gradDiff stepNorm M : ℝ) : GuardCheck :=
  { kind := .gradientLipschitz
    margin := M * stepNorm - gradDiff }
noncomputable def interpolationGuard
    (fi fj pairing gradDiffSq M : ℝ) : GuardCheck :=
  { kind := .interpolation
    margin := fi - fj - pairing - gradDiffSq / (2 * M) }
def allGuardsPass (guards : List GuardCheck) : Prop :=
  ∀ check ∈ guards, check.Holds
def HasFailedGuard (guards : List GuardCheck) (kind : GuardKind) : Prop :=
  ∃ check ∈ guards, check.kind = kind ∧ ¬ check.Holds
inductive TrialOutcome (d : ℕ) where
  | success (point : Vec d)
  | scale (failedKind : GuardKind)
  | radius (finalPoint : Vec d)
structure TrialReport (d : ℕ) where
  observations : OracleTrace d
  guards : List GuardCheck
  outcome : TrialOutcome d
def TrialReport.calls (report : TrialReport d) : ℕ :=
  oracleCallCount report.observations
inductive TrialMachineAction (d : ℕ) (State : Type) where
  | query (point : Vec d) (next : Observation d → State)
  | finish (guards : List GuardCheck) (outcome : TrialOutcome d)
structure GuardedTrialMachine (d : ℕ) where
  State : Type
  initial : ℝ → ℝ → State
  action : State → TrialMachineAction d State
def GuardedTrialMachine.runFuel {d : ℕ} (machine : GuardedTrialMachine d)
    (oracle : PairOracle d) :
    ℕ → machine.State → OracleTrace d → Option (TrialReport d)
  | 0, _, _ => none
  | fuel + 1, state, history =>
      match machine.action state with
      | .finish guards outcome => some ⟨history, guards, outcome⟩
      | .query x next =>
          let obs := oracle.observe x
          machine.runFuel oracle fuel (next obs) (history ++ [obs])
def GuardedTrialMachine.run {d : ℕ} (machine : GuardedTrialMachine d)
    (oracle : PairOracle d) (M D : ℝ) (fuel : ℕ) : Option (TrialReport d) :=
  machine.runFuel oracle fuel (machine.initial M D) []
def TrialReport.OutcomeRecorded (report : TrialReport d) : Prop :=
  match report.outcome with
  | .success x => WasQueried report.observations x
  | .scale kind => HasFailedGuard report.guards kind
  | .radius x => WasQueried report.observations x ∧ allGuardsPass report.guards
def TrialValid
    (oracle : PairOracle d) (gradientSize : Vec d → ℝ)
    (eps L R M D : ℝ) (report : TrialReport d) : Prop :=
  TraceExact oracle report.observations ∧
  report.OutcomeRecorded ∧
  match report.outcome with
  | .success x => gradientSize (oracle.gradient x) ≤ eps
  | .scale _ => M < L
  | .radius x => eps < gradientSize (oracle.gradient x) ∧ D < R
end O3


