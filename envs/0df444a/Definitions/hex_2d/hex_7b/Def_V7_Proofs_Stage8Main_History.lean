-- Prove2me | Definitions.hex_2d.hex_7b.Def_V7_Proofs_Stage8Main_History
-- name    : V7_Proofs_Stage8Main_History
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:26:04.807731+00:00
-- url     : https://prove2.me/theorems/2d7b77b0-73a3-5dc7-a37f-7dc67cb215b0
-- title:
--   History
-- statement:
--   Definitions and structural lemmas for History, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/History.lean

import Definitions.hex_2c.hex_f2.Def_V7_Proofs_Stage8Main_AnchorSplice
import Definitions.hex_81.hex_3d.Def_V7_Proofs_Stage2Resume_Amortization
set_option autoImplicit true
namespace V7.Stage8Main
def VisitTransition (G : ℝ) (current next : ControllerVisit)
    (report : TrialReport d) : Prop :=
  match report.outcome with
  | .success _ => False
  | .radius _ => next.M = current.M ∧ next.D = 2 * current.D
  | .scale _ => next.M = 2 * current.M ∧ next.D = G / next.M
def ValidReport (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    (visit : ControllerVisit) (report : TrialReport d) : Prop :=
  GuardLedgerComplete data.input.p report report.checkedGuards ∧
  visit.D ≥ data.G / visit.M ∧
  TrialCertificate data.input.eps data.input.p visit.M visit.D
    inst.L inst.R data.cached inst.oracle report ∧
  (report.calls : ℝ) ≤ runtimeCoefficient data *
    (visit.M * visit.D / data.input.eps) ^ localCostExponent data.input.p
structure ReadyInvariant (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    (state : RuntimeControllerState d) : Prop where
  valid : List.Forall₂ (ValidReport data inst) state.visits state.reports
  pathWithNext : ∀ report,
    ControllerPath data.G data.Ma (data.G / data.Ma)
      (state.visits ++ [⟨state.M data, state.D data⟩])
      (state.reports ++ [report])
structure FinishInvariant (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    (finish : RuntimeFinish d) : Prop where
  path : ControllerPath data.G data.Ma (data.G / data.Ma)
    finish.visits finish.reports
  valid : List.Forall₂ (ValidReport data inst) finish.visits finish.reports
  terminal : ∃ report terminal,
    report ∈ finish.reports ∧ report.outcome = .success terminal ∧
    terminal.point = finish.returned ∧ terminal ∈ report.trace ∧
    lpNorm (conjugateExponent data.input.p)
      (inst.oracle.gradient terminal.point) ≤ data.input.eps
end V7.Stage8Main


