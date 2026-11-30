-- Prove2me | Definitions.hex_fb.hex_11.Def_O3_Controller
-- name    : O3_Controller
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:10:42.712032+00:00
-- url     : https://prove2.me/theorems/fb1195b1-3b9f-449b-8bef-e88b3a69db8a
-- title:
--   Controller
-- statement:
--   Definitions and structural lemmas for Controller, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean

import Definitions.hex_e0.hex_87.Def_O3_Oracle
set_option autoImplicit true
namespace O3
structure ControllerConfig where
  initialScale : ℝ
  gradientSizeAtStart : ℝ
  eps : ℝ
  /-- Counted prefix calls (initial query and anchor probes). -/
  prefixCalls : ℕ
def ControllerConfig.scaleAt (cfg : ControllerConfig) (s : ℕ) : ℝ :=
  (2 : ℝ) ^ s * cfg.initialScale
noncomputable def ControllerConfig.radiusAt (cfg : ControllerConfig) (s j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * cfg.gradientSizeAtStart / cfg.scaleAt s
structure ControllerState (d : ℕ) where
  scaleEpoch : ℕ
  radiusLevel : ℕ
  totalCalls : ℕ
  rejectedCalls : ℕ
  history : List (TrialReport d)
def initialControllerState (cfg : ControllerConfig) : ControllerState d :=
  { scaleEpoch := 0
    radiusLevel := 0
    totalCalls := cfg.prefixCalls
    rejectedCalls := 0
    history := [] }
def ControllerState.scale (cfg : ControllerConfig) (state : ControllerState d) : ℝ :=
  cfg.scaleAt state.scaleEpoch
noncomputable def ControllerState.radius (cfg : ControllerConfig) (state : ControllerState d) : ℝ :=
  cfg.radiusAt state.scaleEpoch state.radiusLevel
abbrev TrialRoutine (d : ℕ) := ℝ → ℝ → TrialReport d
structure ControllerFinish (d : ℕ) where
  point : Vec d
  totalCalls : ℕ
  rejectedCalls : ℕ
  terminalCalls : ℕ
  history : List (TrialReport d)
inductive ControllerStep (d : ℕ) where
  | next (state : ControllerState d)
  | done (finish : ControllerFinish d)
def controllerStep (_cfg : ControllerConfig) (state : ControllerState d)
    (report : TrialReport d) : ControllerStep d :=
  let calls := report.calls
  match report.outcome with
  | .success x =>
      .done
        { point := x
          totalCalls := state.totalCalls + calls
          rejectedCalls := state.rejectedCalls
          terminalCalls := calls
          history := state.history ++ [report] }
  | .scale _ =>
      .next
        { scaleEpoch := state.scaleEpoch + 1
          radiusLevel := 0
          totalCalls := state.totalCalls + calls
          rejectedCalls := state.rejectedCalls + calls
          history := state.history ++ [report] }
  | .radius _ =>
      .next
        { scaleEpoch := state.scaleEpoch
          radiusLevel := state.radiusLevel + 1
          totalCalls := state.totalCalls + calls
          rejectedCalls := state.rejectedCalls + calls
          history := state.history ++ [report] }
noncomputable def currentTrial (routine : TrialRoutine d) (cfg : ControllerConfig)
    (state : ControllerState d) : TrialReport d :=
  routine (state.scale cfg) (state.radius cfg)
inductive ControllerRunResult (d : ℕ) where
  | exhausted (state : ControllerState d)
  | success (finish : ControllerFinish d)
noncomputable def runController (routine : TrialRoutine d) (cfg : ControllerConfig) :
    ℕ → ControllerState d → ControllerRunResult d
  | 0, state => .exhausted state
  | fuel + 1, state =>
      match controllerStep cfg state (currentTrial routine cfg state) with
      | .done finish => .success finish
      | .next state' => runController routine cfg fuel state'
def ControllerState.Accounting (cfg : ControllerConfig)
    (state : ControllerState d) : Prop :=
  state.totalCalls = cfg.prefixCalls + state.rejectedCalls
def ControllerFinish.Accounting (cfg : ControllerConfig)
    (finish : ControllerFinish d) : Prop :=
  finish.totalCalls =
    cfg.prefixCalls + finish.rejectedCalls + finish.terminalCalls
def trialReportsCallCount (reports : List (TrialReport d)) : ℕ :=
  (reports.map TrialReport.calls).sum
def ControllerState.HistoryAccounting (cfg : ControllerConfig)
    (state : ControllerState d) : Prop :=
  state.totalCalls = cfg.prefixCalls + trialReportsCallCount state.history ∧
  state.rejectedCalls = trialReportsCallCount state.history
def ControllerFinish.HistoryAccounting (cfg : ControllerConfig)
    (finish : ControllerFinish d) : Prop :=
  finish.totalCalls = cfg.prefixCalls + trialReportsCallCount finish.history ∧
  finish.totalCalls = cfg.prefixCalls + finish.rejectedCalls + finish.terminalCalls
noncomputable def ControllerNext (routine : TrialRoutine d) (cfg : ControllerConfig)
    (state' state : ControllerState d) : Prop :=
  controllerStep cfg state (currentTrial routine cfg state) = .next state'
structure ControllerCaps (cfg : ControllerConfig) (L R : ℝ) where
  scaleCap : ℕ
  radiusCap : ℕ
  scaleDominates : ∀ s, scaleCap ≤ s → L ≤ cfg.scaleAt s
  radiusDominates : ∀ s j, s ≤ scaleCap → radiusCap ≤ j → R ≤ cfg.radiusAt s j
def controllerRank (caps : ControllerCaps cfg L R)
    (state : ControllerState d) : ℕ :=
  (caps.scaleCap - state.scaleEpoch) * (caps.radiusCap + 1) +
    (caps.radiusCap - state.radiusLevel)
end O3


