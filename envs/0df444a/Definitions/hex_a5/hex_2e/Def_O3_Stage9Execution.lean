-- Prove2me | Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
-- name    : O3_Stage9Execution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:11:50.197268+00:00
-- url     : https://prove2.me/theorems/a52e2d55-c419-5836-a3db-f3070903161b
-- title:
--   Stage9 Execution
-- statement:
--   Definitions and structural lemmas for Stage9 Execution, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
set_option autoImplicit true
open scoped BigOperators
namespace O3
structure OGMGExecutionConfig (d : ℕ) where
  horizon : ℕ
  oracle : PairOracle d
  M : ℝ
  U : Vec d
  theta : ℕ → ℝ
noncomputable def stage9ExecutionConfig {d : ℕ} (n : ℕ)
    (oracle : PairOracle d) (M : ℝ) (U : Vec d) : OGMGExecutionConfig d :=
  { horizon := n
    oracle := oracle
    M := M
    U := U
    theta := stage9Theta n }
structure OGMGExecutionState (d : ℕ) where
  current : Vec d
  previousV : Vec d
noncomputable def ogmgExecutionStep (cfg : OGMGExecutionConfig d) (i : ℕ)
    (state : OGMGExecutionState d) : OGMGExecutionState d :=
  let v := state.current - cfg.M⁻¹ • (cfg.oracle.observe state.current).gradient
  let momentum :=
    ((cfg.theta i - 1) * (2 * cfg.theta (i + 1) - 1)) /
      (cfg.theta i * (2 * cfg.theta i - 1))
  let correction := (2 * cfg.theta (i + 1) - 1) / (2 * cfg.theta i - 1)
  { current := v + momentum • (v - state.previousV) +
      correction • (v - state.current)
    previousV := v }
noncomputable def ogmgState (cfg : OGMGExecutionConfig d) : ℕ → OGMGExecutionState d
  | 0 => ⟨cfg.U, cfg.U⟩
  | i + 1 => ogmgExecutionStep cfg i (ogmgState cfg i)
noncomputable def ogmgObservation (cfg : OGMGExecutionConfig d) (i : ℕ) : Observation d :=
  cfg.oracle.observe (ogmgState cfg i).current
noncomputable def ogmgGradient (cfg : OGMGExecutionConfig d) (i : ℕ) : Vec d :=
  (ogmgObservation cfg i).gradient
noncomputable def ogmgV (cfg : OGMGExecutionConfig d) (i : ℕ) : Vec d :=
  (ogmgState cfg i).current - cfg.M⁻¹ • ogmgGradient cfg i
noncomputable def ogmgNewIterates (cfg : OGMGExecutionConfig d) : Fin cfg.horizon → Vec d :=
  fun i => (ogmgState cfg (i.val + 1)).current
noncomputable def ogmgTerminalObservation (cfg : OGMGExecutionConfig d) : Observation d :=
  cfg.oracle.observe (ogmgV cfg cfg.horizon)
noncomputable def ogmgExecutionTrace (cfg : OGMGExecutionConfig d) : OracleTrace d :=
  finiteDataOGMGTrace cfg.oracle (ogmgNewIterates cfg) (ogmgV cfg cfg.horizon)
noncomputable def ogmgDataObservation (cfg : OGMGExecutionConfig d)
    (i : Fin (cfg.horizon + 1)) : Observation d :=
  ogmgObservation cfg i.val
noncomputable def ogmgFunctionValue (cfg : OGMGExecutionConfig d) (i : ℕ) : ℝ :=
  (ogmgObservation cfg i).value
noncomputable def ogmgGradientSq (cfg : OGMGExecutionConfig d) (i : ℕ) : ℝ :=
  (lpNorm 2 (ogmgGradient cfg i)) ^ (2 : ℕ)
noncomputable def ogmgPairTerm (cfg : OGMGExecutionConfig d)
    (i j : ℕ) : ℝ :=
  pairing (ogmgGradient cfg j) (ogmgV cfg i - ogmgV cfg j)
noncomputable def ogmgInterpolationCheck (cfg : OGMGExecutionConfig d)
    (i j : Fin (cfg.horizon + 1)) : GuardCheck :=
  let oi := ogmgDataObservation cfg i
  let oj := ogmgDataObservation cfg j
  interpolationGuard oi.value oj.value
    (pairing oj.gradient (oi.point - oj.point))
    ((lpNorm 2 (oi.gradient - oj.gradient)) ^ (2 : ℕ)) cfg.M
noncomputable def ogmgAllInterpolationChecks
    (cfg : OGMGExecutionConfig d) : List GuardCheck :=
  (List.finRange (cfg.horizon + 1)).flatMap fun i =>
    (List.finRange (cfg.horizon + 1)).map fun j =>
      ogmgInterpolationCheck cfg i j
def OGMGAllInterpolationGuardsHold (cfg : OGMGExecutionConfig d) : Prop :=
  allGuardsPass (ogmgAllInterpolationChecks cfg)
noncomputable def ogmgTerminalDescentCheck
    (cfg : OGMGExecutionConfig d) : GuardCheck :=
  let on := ogmgObservation cfg cfg.horizon
  let ov := ogmgTerminalObservation cfg
  upperModelGuard on.value ov.value
    (pairing on.gradient (ov.point - on.point))
    ((lpNorm 2 (ov.point - on.point)) ^ (2 : ℕ)) cfg.M
noncomputable def ogmgExecutionGuards
    (cfg : OGMGExecutionConfig d) : List GuardCheck :=
  ogmgAllInterpolationChecks cfg ++ [ogmgTerminalDescentCheck cfg]
end O3


