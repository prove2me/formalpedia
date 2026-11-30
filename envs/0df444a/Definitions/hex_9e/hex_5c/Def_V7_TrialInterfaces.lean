-- Prove2me | Definitions.hex_9e.hex_5c.Def_V7_TrialInterfaces
-- name    : V7_TrialInterfaces
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:55:13.737468+00:00
-- url     : https://prove2.me/theorems/9e5c14e3-e477-582e-960b-f1f68aac490c
-- title:
--   Trial Interfaces
-- statement:
--   Definitions and structural lemmas for Trial Interfaces, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/TrialInterfaces.lean

import Definitions.hex_29.hex_26.Def_V7_Guards
set_option autoImplicit true
namespace V7
structure ObservableGuardCheck (d : ℕ) where
  kind : ObservableGuardKind
  xPair : Observation d
  yPair : Observation d
def ObservableGuardCheck.failure (check : ObservableGuardCheck d) : ObservableGuardFailure d :=
  ⟨check.kind, check.xPair.point, check.yPair.point⟩
inductive TrialOutcome (d : ℕ) where
  | success (terminalPair : Observation d)
  | scale (failedCheck : ObservableGuardCheck d)
  | radius (terminalPair : Observation d)
structure TrialReport (d : ℕ) where
  trace : List (Observation d)
  checkedGuards : List (ObservableGuardCheck d)
  outcome : TrialOutcome d
def TrialReport.calls (report : TrialReport d) : ℕ := report.trace.length
structure CachedPair (d : ℕ) where
  observation : Observation d
inductive LocalTrialAction (d : ℕ) (State : Type) where
  | query (point : Point d) (next : Observation d → State)
  | finish (guards : List (ObservableGuardCheck d)) (outcome : TrialOutcome d)
structure LocalTrial (d : ℕ) where
  State : Type
  initial : ℝ → ℝ → CachedPair d → State
  action : State → LocalTrialAction d State
def LocalTrial.runFuel (trial : LocalTrial d) (oracle : PairOracle d) :
    ℕ → trial.State → List (Observation d) → Option (TrialReport d)
  | 0, _, _ => none
  | fuel + 1, state, history =>
      match trial.action state with
      | .finish guards outcome => some ⟨history, guards, outcome⟩
      | .query x next =>
          let obs := oracle.observe x
          trial.runFuel oracle fuel (next obs) (history ++ [obs])
def LocalTrial.Executes (trial : LocalTrial d) (M D : ℝ) (cached : CachedPair d)
    (oracle : PairOracle d) (report : TrialReport d) : Prop :=
  ∃ fuel, trial.runFuel oracle fuel (trial.initial M D cached) [] = some report
def SuccessCorrect (eps p M : ℝ) (oracle : PairOracle d)
    (report : TrialReport d) : Prop :=
  ∀ obs, report.outcome = .success obs →
    obs ∈ report.trace ∧ obs = oracle.observe obs.point ∧
      (∀ check ∈ report.checkedGuards,
        ¬ GuardFails p M oracle check.failure) ∧
      lpNorm (conjugateExponent p) obs.gradient ≤ eps
def ScaleCorrect (p M L : ℝ) (oracle : PairOracle d)
    (report : TrialReport d) : Prop :=
  ∀ failed, report.outcome = .scale failed →
    failed ∈ report.checkedGuards ∧
      report.checkedGuards.getLast? = some failed ∧
      (∀ check ∈ report.checkedGuards.dropLast,
        ¬ GuardFails p M oracle check.failure) ∧
      GuardFails p M oracle failed.failure ∧ M < L
def RadiusCorrect (eps p M D R : ℝ) (oracle : PairOracle d)
    (report : TrialReport d) : Prop :=
  ∀ terminal, report.outcome = .radius terminal →
    terminal ∈ report.trace ∧ terminal = oracle.observe terminal.point ∧
    (∀ check ∈ report.checkedGuards,
      ¬ GuardFails p M oracle check.failure) ∧
    eps < lpNorm (conjugateExponent p) terminal.gradient ∧ D < R
def TrialOutcomeExhaustive (report : TrialReport d) : Prop :=
  (∃ x, report.outcome = .success x) ∨
  (∃ g, report.outcome = .scale g) ∨
  ∃ x, report.outcome = .radius x
def TrialReport.consecutiveGuardAccounting (report : TrialReport d) : Prop :=
  match report.outcome with
  | .success _ => report.checkedGuards.length + 1 = report.calls
  | .scale _ => report.checkedGuards.length = report.calls
  | .radius _ => report.checkedGuards.length = report.calls
def ObservationAvailable (cached : CachedPair d) (report : TrialReport d)
    (obs : Observation d) : Prop :=
  obs = cached.observation ∨ obs ∈ report.trace
def ConsecutiveAvailable (cached : CachedPair d) (report : TrialReport d)
    (check : ObservableGuardCheck d) : Prop :=
  ∃ before after,
    cached.observation :: report.trace =
      before ++ [check.xPair, check.yPair] ++ after
def CheckedGuardsHaveKinds (report : TrialReport d)
    (allowed : List ObservableGuardKind) : Prop :=
  ∀ check ∈ report.checkedGuards, check.kind ∈ allowed
def GuardRecorded (report : TrialReport d) (kind : ObservableGuardKind)
    (x y : Point d) : Prop :=
  ∃ check ∈ report.checkedGuards,
    check.kind = kind ∧ check.xPair.point = x ∧ check.yPair.point = y
def ConsecutiveGuardLedger (cached : CachedPair d)
    (report : TrialReport d) : Prop :=
  ∀ i < report.checkedGuards.length, ∃ check,
    (report.checkedGuards.drop i).head? = some check ∧
    ((cached.observation :: report.trace).drop i).head? = some check.xPair ∧
    ((cached.observation :: report.trace).drop (i + 1)).head? = some check.yPair
def GuardDataExact (cached : CachedPair d) (oracle : PairOracle d)
    (report : TrialReport d) : Prop :=
  cached.observation = oracle.observe cached.observation.point ∧
  ∀ check ∈ report.checkedGuards,
    ObservationAvailable cached report check.xPair ∧
    ObservationAvailable cached report check.yPair ∧
    check.xPair = oracle.observe check.xPair.point ∧
    check.yPair = oracle.observe check.yPair.point
def TrialCertificate (eps p M D L R : ℝ) (cached : CachedPair d)
    (oracle : PairOracle d)
    (report : TrialReport d) : Prop :=
  TraceExact oracle report.trace ∧
  GuardDataExact cached oracle report ∧
  TrialOutcomeExhaustive report ∧
  SuccessCorrect eps p M oracle report ∧
  ScaleCorrect p M L oracle report ∧
  RadiusCorrect eps p M D R oracle report
end V7


