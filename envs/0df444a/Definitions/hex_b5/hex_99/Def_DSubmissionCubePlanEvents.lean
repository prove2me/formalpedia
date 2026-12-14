-- Prove2me | Definitions.hex_b5.hex_99.Def_DSubmissionCubePlanEvents
-- name    : DSubmissionCubePlanEvents
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:51:28.731913+00:00
-- url     : https://prove2.me/theorems/b59949ea-7058-531b-ae9a-ac38f2e0fce4
-- title:
--   D module Submission.Cube.PlanEvents
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_f2.hex_9a.Def_DSubmissionCubePlanEventsRAM
import Definitions.hex_ab.hex_3e.Def_DSubmissionCubePolicy
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # The event-table planner: closed statements

From the cube dimension `m` (or from the Walsh width `k`, with `m = Cube.Policy.m k`, which is
also `Cube.WidthPlan.m k` by `rfl`) one fixed RAM program computes the event tables of the
three passes of the cube Walsh step, in schedule order, with their run flags:

* `tables m = (Design.table (Schedule.upEdges m), Design.table (Schedule.downEdges m))`, the
  tables of the ascending pass (used by the first and the third pass) and of the descending
  pass;
* `passTables m = [up, down, up]` (`PlanEventsRAM.passTables`), one table per pass in
  temporal order.

Statements (size measure `2^m`, so the cost is `2^{O(m)}`):
* `tables_dry_m : mBench.Dry (fun m => 2^m) … tables`, `passTables_dry_m`, the same for `passTables`;
* `tables_can : ∃ c, Can false (fun m => 2^m) w … id tables (fun m => 2^(c·(m+1)))`;
* `tables_program`: one closed program, work `C·(2^(c·(m+1)) + 1)`, words `≤ 2^(c·(m+1))`;
* `tables_dry_k`, `passTables_dry_k`: the same from the width `k` on the bench
  `PlanCanParams.env` (input `k`, word bound `2^k`) with the measure `2^(m k) + k`, where
  `m k = Cube.Policy.m k = 2^(z k) + 1` is computed first (`policy_m_grain`). Since
  `m k ≤ 2√(k+1)` (`Cube.Policy.m_le_sqrt`), the measure is `2^{O(√k)}`, which is what a later
  `small_dom`-style domination needs. -/

namespace Cube.PlanEvents
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open Multiscale.PlanCanParams (grain_sub logG sqrtG pow_lin u_le)
open Bench

noncomputable section

/-- The two event tables of the cube of dimension `m`. -/
def tables (m : ℕ) : (p (a Design.Ev) (a Design.Ev)).T :=
  (Design.table (Schedule.upEdges m), Design.table (Schedule.downEdges m))

/-! ## From the cube dimension -/

/-- The bench: input word `m`, word bound `2^m`. -/
abbrev mBench : Bench false ℕ := ⟨fun m => 2 ^ m, w, id⟩

theorem mBench_dim : Dim mBench (fun m => 2 ^ m) id :=
  ⟨⟨PolyCan.id, (Small.self _).mono fun _ => Nat.lt_two_pow_self.le⟩, Small.self _, Small.self _⟩

theorem tables_dry_m : mBench.Dry (fun m => 2 ^ m) (p (a Design.Ev) (a Design.Ev)) tables :=
  (tables_dry mBench_dim).congr fun _ => rfl

theorem passTables_dry_m : mBench.Dry (fun m => 2 ^ m) (a (a Design.Ev)) passTables :=
  passTables_dry mBench_dim

theorem two_pow_add_two_le (m : ℕ) : 2 ^ m + 2 ≤ 2 ^ (2 * (m + 1)) := by
  have h1 : 2 ^ m + 2 ≤ 2 ^ (m + 2) := by
    rw [pow_add]; have := Nat.one_le_two_pow (n := m); omega
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem pow_measure (d m : ℕ) : (2 ^ m + 2) ^ d ≤ 2 ^ (2 * d * (m + 1)) := by
  calc (2 ^ m + 2) ^ d ≤ (2 ^ (2 * (m + 1))) ^ d := Nat.pow_le_pow_left (two_pow_add_two_le m) d
    _ = 2 ^ (2 * d * (m + 1)) := by rw [← pow_mul]; congr 1; ring

/-- **The event tables as a `Can` with work `2^{c(m+1)}`.** -/
theorem tables_can : ∃ c : ℕ, Can false (fun m => 2 ^ m) w (p (a Design.Ev) (a Design.Ev)) id tables
    fun m => 2 ^ (c * (m + 1)) := by
  obtain ⟨d, h⟩ := tables_dry_m
  exact ⟨2 * d, Can.mono h fun m => pow_measure d m⟩

theorem passTables_can : ∃ c : ℕ, Can false (fun m => 2 ^ m) w (a (a Design.Ev)) id passTables
    fun m => 2 ^ (c * (m + 1)) := by
  obtain ⟨d, h⟩ := passTables_dry_m
  exact ⟨2 * d, Can.mono h fun m => pow_measure d m⟩

/-- **One fixed RAM program computes both event tables from `m`**, with work and words
`2^{O(m)}`. -/
theorem tables_program : ∃ (prog : Prog false w (p (a Design.Ev) (a Design.Ev))) (C c : ℕ), ∀ m : ℕ,
    (run prog m).OK (tables m) (C * (2 ^ (c * (m + 1)) + 1)) (2 ^ (c * (m + 1))) := by
  obtain ⟨c, h⟩ := tables_can
  obtain ⟨prog, C, e, hh⟩ := h.unfold_bound
  refine ⟨prog, C, c + 2 * e, fun m => (hh m).mono ?_ ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))) _)
  · refine (pow_measure e m).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    exact Nat.mul_le_mul_right _ (by omega)

/-! ## From the Walsh width -/

theorem policy_u_grain : Multiscale.PlanCanParams.env.Grain id Cube.Policy.u := by
  have hw : Small Multiscale.PlanCanParams.env.size id :=
    (Small.self _).mono fun i => Nat.lt_two_pow_self.le
  have hk : Multiscale.PlanCanParams.env.Grain id id := ⟨PolyCan.id, hw⟩
  exact logG 2 le_rfl (hk.add (Grain.wc 1)) hk (Small.self id) (Small.self _)
    fun k => Nat.lt_two_pow_self

theorem policy_u_le (k : ℕ) : Cube.Policy.u k ≤ k := u_le k

theorem policy_z_le (k : ℕ) : Cube.Policy.z k ≤ Cube.Policy.u k := by
  unfold Cube.Policy.z; omega

theorem two_pow_policy_z_le (k : ℕ) : 2 ^ Cube.Policy.z k ≤ k + 1 :=
  (Nat.pow_le_pow_right (by norm_num) (policy_z_le k)).trans (Nat.pow_log_le_self 2 (by omega))

theorem policy_m_le (k : ℕ) : Cube.Policy.m k ≤ k + 2 := by
  have := two_pow_policy_z_le k; unfold Cube.Policy.m; omega

/-- The cube dimension `m k = 2^(z k) + 1` from the width `k`. -/
theorem policy_m_grain : Multiscale.PlanCanParams.env.Grain id Cube.Policy.m := by
  have hu := policy_u_grain
  have huS : Small id Cube.Policy.u := (Small.self id).mono policy_u_le
  have hs := sqrtG hu huS
  have hz : Multiscale.PlanCanParams.env.Grain id Cube.Policy.z :=
    (grain_sub (hu.div (Grain.wc 2)) ((Grain.wc Cube.Policy.D0).mul hs)).congr fun _ => rfl
  have hzS : Small id Cube.Policy.z := huS.mono policy_z_le
  have hzP : Small Multiscale.PlanCanParams.env.size fun k => 2 ^ Cube.Policy.z k :=
    (((Small.self _).mono fun i => Nat.lt_two_pow_self.le).add (Small.const _ 1)).mono
      two_pow_policy_z_le
  exact ((Grain.twoPow hz hzS hzP).add (Grain.wc 1)).congr fun _ => rfl

/-- The measure of the width-indexed planner: `2^(m k) + k = 2^{O(√k)}`. -/
def kMeasure (k : ℕ) : ℕ := 2 ^ Cube.Policy.m k + k

theorem kBench_dim : Dim Multiscale.PlanCanParams.env kMeasure Cube.Policy.m := by
  have hg := policy_m_grain
  have hS : Small kMeasure id :=
    (Small.self kMeasure).mono fun k => show k ≤ kMeasure k from Nat.le_add_left _ _
  refine ⟨⟨PolyCan.weaken hg.dry (Small.self _) hS, hg.small⟩,
    (Small.self kMeasure).mono fun k => Nat.le_add_right _ _,
    (pow_lin 2).mono fun k => Nat.pow_le_pow_right (by norm_num) (by have := policy_m_le k; omega)⟩

/-- **The event tables from the width `k`** (`m = Cube.Policy.m k`), measure `2^(m k) + k`. -/
theorem tables_dry_k : Multiscale.PlanCanParams.env.Dry kMeasure (p (a Design.Ev) (a Design.Ev))
    fun k => tables (Cube.Policy.m k) :=
  tables_dry kBench_dim

/-- The tape `[up, down, up]` of the three passes from the width `k`. -/
theorem passTables_dry_k : Multiscale.PlanCanParams.env.Dry kMeasure (a (a Design.Ev))
    fun k => passTables (Cube.Policy.m k) :=
  passTables_dry kBench_dim

end

end Cube.PlanEvents


