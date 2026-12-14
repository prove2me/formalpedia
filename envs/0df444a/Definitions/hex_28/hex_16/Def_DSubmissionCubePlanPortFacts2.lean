-- Prove2me | Definitions.hex_28.hex_16.Def_DSubmissionCubePlanPortFacts2
-- name    : DSubmissionCubePlanPortFacts2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:53:14.995796+00:00
-- url     : https://prove2.me/theorems/2816e9e7-8d79-5c6f-9417-d1c5a5c7159d
-- title:
--   D module Submission.Cube.PlanPortFacts2
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_1d.hex_14.Def_DSubmissionCubePlanStageParams
import Definitions.hex_e0.hex_6b.Def_DSubmissionMultiscaleInputsWidth
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false

/-! # Cube numeric facts for the ported planner stages (helper)

Cube analogues of the small width-plan facts that the multiscale stage files read from
`Multiscale.PlanStageVTapes` (`ma_lin`, `vol_eq`, `V_le`) and from the multiscale codes kit
(`PlanStageCodes.L_le_labelBits`, `W_le_small`), plus the size bound `smallExp_lin`,
`small_size` of the top file of B1 (`Multiscale/PlanStageEnds.lean`). Proofs copied from those
files (credit to their authors), with the cube `fold_bounds`, `labelBits_lin`, `low_le_k`. -/

namespace Cube.PlanPortFacts2
open OAI.PowerSaving OAI.PowerSaving.RAM Filter
open Cube.WidthPlan Cube.PlannerSpec
noncomputable section

theorem ma_lin : ∃ C, ∀ k, m k + Cube.WidthPlan.a k ≤ C * (k + 1) :=
  Multiscale.PlanCanParams.lin_of_eventually (fun k => m k + Cube.WidthPlan.a k) 1 (by
    filter_upwards [eventually_f_pos] with k hk
    have := (Cube.PlanStageParams.fold_bounds k hk).2
    omega)

theorem vol_eq (k : ℕ) : (2 ^ (2 * (m k + Cube.WidthPlan.a k))) ^ f k = V k := by
  rw [← pow_mul, V, Nat.mul_comm]

theorem V_le (k : ℕ) : V k ≤ 2 ^ k := by
  have h := low_le_k k
  unfold low at h
  unfold V
  exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_comm]; exact h)

theorem L_le_labelBits (k : ℕ) : Policy.L k ≤ labelBits k :=
  Multiscale.InputsWidth.L_le_labelBits (shape k) (r_pos k)

theorem W_le_small (k : ℕ) : W k ≤ small k := by
  unfold small smallExp W
  have : 2 ^ labelBits k ≤ 2 ^ (2 * (m k + Cube.WidthPlan.a k) +
      2 * labelBits k + 2 * Policy.L k + 2 * t k) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem smallExp_lin : ∃ C, ∀ k, smallExp k ≤ C * (k + 1) := by
  obtain ⟨C1, h1⟩ := ma_lin
  obtain ⟨C2, h2⟩ := Cube.PlanStageParams.labelBits_lin
  refine ⟨3 * C1 + 4 * C2 + 1, fun k => ?_⟩
  have := h1 k
  have := h2 k
  have := L_le_labelBits k
  have := twice_t_le k
  have e : (3 * C1 + 4 * C2 + 1) * (k + 1) = 3 * (C1 * (k + 1)) + 4 * (C2 * (k + 1)) + (k + 1) := by
    ring
  rw [e]; unfold smallExp; omega

theorem small_size : Small (fun k : ℕ => 2 ^ k) fun k => 2 ^ smallExp k := by
  obtain ⟨C, hC⟩ := smallExp_lin
  exact (Multiscale.PlanCanParams.pow_lin C).mono fun k => Nat.pow_le_pow_right (by norm_num) (hC k)

end
end Cube.PlanPortFacts2


