-- Prove2me | Definitions.hex_82.hex_bb.Def_V7_MainStatement
-- name    : V7_MainStatement
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T02:07:20.700071+00:00
-- url     : https://prove2.me/theorems/82bb6eac-2040-4bc3-926f-dbd211b455dc
-- title:
--   Main Statement
-- statement:
--   Definitions and structural lemmas for Main Statement, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/MainStatement.lean

import Definitions.hex_a8.hex_62.Def_V7_StrictStatements
import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Definitions.hex_85.hex_6b.Def_V7_ControllerStatements
set_option autoImplicit true
namespace V7
noncomputable def CurrentMainRate (p Cp C Kbar L M0 : ℝ) : ℝ :=
  if p < 2 then
    Cp * Kbar ^ (1 / 2 : ℝ) + Cp * Real.log (Real.exp 1 + L / M0)
  else if p = 2 then
    C * Kbar ^ (1 / 2 : ℝ) + C * Real.log (Real.exp 1 + L / M0)
  else
    Cp * Kbar ^ (p / (p + 2)) + Cp * Real.log (Real.exp 1 + L / M0)
noncomputable def MainStatement : Prop :=
  ∃ family : RuntimeMethodFamily,
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ), 1 < p →
        ∃ Cp : ℝ, 0 < Cp ∧
          ∀ (d : ℕ) (input : MethodInput d),
            input.p = p → 0 < input.eps → 0 < input.M0 →
            ∀ inst : PositiveInstance p d input.x0,
              SecantInitialization input inst.oracle →
              input.M0 ≤ inst.L →
              ∃ run : PairRunResult d,
                let Kbar := conditionBar inst input.eps
                Executes (family d) input inst.oracle run ∧
                TraceExact inst.oracle run.trace ∧
                run.trace ≠ [] ∧
                run.trace.head?.map O3.Observation.point = some input.x0 ∧
                run.returnedWasQueried ∧
                lpNorm (conjugateExponent p) (inst.oracle.gradient run.returned) ≤ input.eps ∧
                (run.postInitializationCallCount : ℝ) ≤
                  CurrentMainRate p Cp C Kbar inst.L input.M0
end V7


