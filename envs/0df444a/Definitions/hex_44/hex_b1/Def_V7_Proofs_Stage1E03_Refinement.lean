-- Prove2me | Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
-- name    : V7_Proofs_Stage1E03_Refinement
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:09:01.069774+00:00
-- url     : https://prove2.me/theorems/44b12694-db11-4f76-acbd-95a3b1908abb
-- title:
--   Refinement
-- statement:
--   Definitions and structural lemmas for Refinement, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Refinement.lean

import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
set_option autoImplicit true
namespace V7
namespace Stage1E03
noncomputable local instance refinementPropDecidable (q : Prop) : Decidable q :=
  Classical.propDecidable q
def prependReport (history : List (Observation d))
    (guards : List (ObservableGuardCheck d)) (tail : TrialReport d) :
    TrialReport d :=
  ⟨history ++ tail.trace, guards ++ tail.checkedGuards, tail.outcome⟩
noncomputable def sourceTerminalReport (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (U : Point d) : TrialReport d :=
  let cfg := O3.stage9ExecutionConfig n inst.oracle M U
  let on := inst.oracle.observe (O3.ogmgState cfg n).current
  let ov := inst.oracle.observe (O3.ogmgV cfg n)
  let terminal := terminalCheck on ov
  if CheckHolds 2 M terminal then
    if lpNorm 2 on.gradient ≤ eps then
      ⟨[ov], [terminal], .success on⟩
    else ⟨[ov], [terminal], .radius on⟩
  else ⟨[ov], [terminal], .scale terminal⟩
noncomputable def sourcePhaseBSuffix (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (U : Point d) : TrialReport d :=
  let cfg := O3.stage9ExecutionConfig n inst.oracle M U
  let checks := allInterpolationChecks n fun i =>
    inst.oracle.observe (O3.ogmgState cfg i).current
  match evaluateChecks 2 M checks with
  | .error (prior, failed) => ⟨[], prior, .scale failed⟩
  | .ok passed => prependReport [] passed (sourceTerminalReport inst eps M n U)
noncomputable def sourcePhaseBReport (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (U : Point d) : TrialReport d :=
  let cfg := O3.stage9ExecutionConfig n inst.oracle M U
  let newTrace := (List.range n).map fun j =>
    inst.oracle.observe (O3.ogmgState cfg (j + 1)).current
  prependReport newTrace [] (sourcePhaseBSuffix inst eps M n U)
noncomputable def sourcePhaseAReport (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) : ℕ → ℕ → TrialReport d
  | _, 0 => sourcePhaseBReport inst eps M n
      (sourceEstimateState inst.oracle M x0 n).accelerated
  | k, fuel + 1 =>
      let oy := inst.oracle.observe
        (estimateQuery M x0 k (sourceEstimateState inst.oracle M x0 k))
      let ox := inst.oracle.observe
        (sourceEstimateState inst.oracle M x0 (k + 1)).accelerated
      let check := upperCheck oy ox
      if CheckHolds 2 M check then
        prependReport [oy, ox] [check]
          (sourcePhaseAReport inst eps M n (k + 1) fuel)
      else ⟨[oy, ox], [check], .scale check⟩
end Stage1E03
end V7


