-- Prove2me | Definitions.hex_2c.hex_27.Def_DSubmissionCubePlanStageRanks
-- name    : DSubmissionCubePlanStageRanks
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:46:49.006711+00:00
-- url     : https://prove2.me/theorems/2c27bf26-f64a-59ec-96f5-bc3f2408c18b
-- title:
--   D module Submission.Cube.PlanStageRanks
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_40.hex_bc.Def_DSubmissionCubePlanPortFacts
import Definitions.hex_f4.hex_9f.Def_DSubmissionAdaptiveNativeExplicitChartReadRAM
import Definitions.hex_6b.hex_82.Def_DSubmissionAdaptiveNativeGradeBankLedger
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2

set_option autoImplicit false

/-! # Stage 5 of the cube planner: the reduced rank row (work item C1c)

Cube port of `Multiscale/PlanStageRanks.lean` (credit to its authors), reduced to what the cube
uses: `stage_ranks : b4.Dry small TRanks ranks`, the statement of
`Cube.PlannerSpec.stage_ranks`, where `ranks k = [rankTape t j 0 0 | j ≤ m]` is the single
boundary row `(s, d) = (0, 0)` (`j = m` is the padding query of `chargedPrepared`).

The derivation reuses the hand-written closed programs through `PlannerSpec.can_of_prog`:
* `SparseMiddleGradesRAM.build (2t)` gives all grade tapes `levels (2t)` once
  (`build_ok`, `O(2^{2t})`), bound in the environment;
* the query stride tape `Q = [2^j | j ≤ m]` is a `tab` of `Grain.twoPow`;
* `QueryGradeDirectoryRAM.build` on `((2^{2t}, grade 0), grade 0, Q)` gives the row
  `[rankTape t j 0 0 | j ≤ m]` (`build_ok`).
Everything costs `poly(2^{2t}, m)`, and `2^{2t}, m ≤ small`. Compared with the multiscale
stage, the two nested `arrayG` over `(s, d) ≤ t` and the complement tape are dropped (the cube
complement tape is the grade-table stage `b13`). The only cube-specific inputs are
`m ≤ k + 2` (`Cube.PlanEvents.policy_m_le`), `2t ≤ m + 1` (`Cube.WidthPlan.twice_t_le`) and the
shape of `Cube.PlannerSpec.smallExp` (which contains `2t`). -/

namespace Cube.PlanStageRanks
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open Bench Cube.WidthPlan Cube.PlannerSpec
open Multiscale (Shape)
open Multiscale.PlannerSpec (can_of_prog)
open AdaptiveDFT
noncomputable section

/-! ## Numeric facts -/

theorem m_le (k : ℕ) : m k ≤ k + 2 := PlanEvents.policy_m_le k

theorem m_le_two_t (k : ℕ) : m k ≤ 2 * t k := by unfold t; omega

theorem two_t_le (k : ℕ) : 2 * t k ≤ k + 3 := by
  have := twice_t_le k; have := m_le k; omega

theorem pow_two_t_le (k : ℕ) : 2 ^ (2 * t k) ≤ 8 * 2 ^ k := by
  have : 2 ^ (2 * t k) ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (two_t_le k)
  rw [pow_add] at this; omega

theorem pow_two_t_le_small (k : ℕ) : 2 ^ (2 * t k) ≤ small k := by
  have : 2 ^ (2 * t k) ≤ 2 ^ smallExp k := Nat.pow_le_pow_right (by norm_num) (by unfold smallExp; omega)
  unfold small; omega

theorem m_le_small (k : ℕ) : m k + 1 ≤ small k := by
  have h1 := m_le_two_t k
  have h2 := pow_two_t_le_small k
  have h3 : 2 * t k < 2 ^ (2 * t k) := Nat.lt_two_pow_self
  omega

/-- `2^k`-polynomial bound of a quantity `≤ c·2^k + c`. -/
theorem small_lin (F : ℕ → ℕ) (c : ℕ) (h : ∀ k, F k ≤ c * 2 ^ k + c) :
    Small (fun k : ℕ => 2 ^ k) F :=
  ((((Small.const _ c).mul (Small.self _)).add (Small.const _ c))).mono h

theorem smallS_N : Small small fun k => 2 ^ (2 * t k) := (Small.self _).mono pow_two_t_le_small

theorem smallS_m : Small small fun k => m k + 1 := (Small.self _).mono m_le_small

/-! ## Benches -/

def LvF (k : ℕ) : Tape (Tape ℕ) := SparseMiddleGradesRAM.levels (2 * t k)
def QF (k : ℕ) : Tape ℕ := Tape.tab (m k + 1) fun j => 2 ^ j

abbrev c1 : Bench false ℕ := b4.extend (a (a w)) LvF
abbrev c2 : Bench false ℕ := c1.extend (a w) QF

theorem hPar : b4.Moves (fun _ => 0) Multiscale.PlanCanParams.Out params :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (envNow b4))))

theorem nick_m : b4.Nick m :=
  ⟨Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd hPar)))),
    small_lin _ 4 fun k => by have := m_le k; have : k < 2 ^ k := Nat.lt_two_pow_self; omega⟩

theorem nick_t : b4.Nick t :=
  ⟨Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd hPar))))),
    small_lin _ 4 fun k => by have := two_t_le k; have : k < 2 ^ k := Nat.lt_two_pow_self; omega⟩

theorem nick_2t : b4.Nick fun k => 2 * t k := (Nick.wc 2).mul nick_t

/-! ## The grade tapes -/

theorem levels_moves : b4.Moves (fun k => 0 + 2 ^ (2 * t k)) (a (a w)) LvF := by
  have hg := can_of_prog (s := w) (t := a (a w)) (fun k : ℕ => 2 ^ k) (fun k => 2 * t k) LvF
    (fun k => 2 ^ (2 * t k)) (fun k => 4 * 2 ^ (2 * t k) + 2 * t k + 4) SparseMiddleGradesRAM.build 1500
    (small_lin _ 40 fun k => by
      have := pow_two_t_le k; have := two_t_le k; have : k < 2 ^ k := Nat.lt_two_pow_self; omega)
    fun k => SparseMiddleGradesRAM.build_ok _
  exact Can.pipe nick_2t.close hg

theorem levels_dry : b4.Dry small (a (a w)) LvF :=
  Moves.dry levels_moves (smallS_N.mono fun k => by omega)

/-! ## The stride tape -/

theorem nick_c1 {x : ℕ → ℕ} (h : b4.Nick x) : c1.Nick x :=
  (Nick.transfer h (Instant.extend (t := a (a w)) b4 LvF)).congr fun _ => rfl

theorem nick_c2 {x : ℕ → ℕ} (h : b4.Nick x) : c2.Nick x :=
  (Nick.transfer (nick_c1 h) (Instant.extend (t := a w) c1 QF)).congr fun _ => rfl

theorem stride_dry : c1.Dry small (a w) QF := by
  have hn : c1.Grain small fun k => m k + 1 := ((nick_c1 nick_m).add (Nick.wc 1)).grain small
  refine arrayG hn smallS_m (fun _ j => 2 ^ j) ?_
  refine Grain.twoPow (chopG hn) smallS_m.during ?_ |>.dry
  refine ⟨2, fun e => ?_⟩
  show 2 ^ e.j ≤ (2 ^ e.i + 2) ^ 2
  have h1 := e.hj; have h2 := m_le e.i
  have : 2 ^ e.j ≤ 2 ^ (e.i + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at this
  nlinarith [Nat.one_le_two_pow (n := e.i)]

/-! ## One row `[rankTape t j s d | j ≤ m]` -/

theorem look_levels (T r : ℕ) (hr : r ≤ T) :
    (SparseMiddleGradesRAM.levels T).look r (Ty.blank (a w)) = SparseMiddleGradesRAM.grade T r := by
  rw [SparseMiddleGradesRAM.levels, Tape.look_tab, if_pos (by omega)]

/-- The configuration of the row `(s, d)` at width `k`. -/
def cfgF (k s d : ℕ) : QueryGradeDirectoryRAM.Configuration.T :=
  ((2 ^ (2 * t k), (LvF k).look s (Ty.blank (a w))), (LvF k).look d (Ty.blank (a w)), QF k)

def rowW (k : ℕ) : ℕ := 2 ^ (2 * t k) + 65 * (2 ^ (2 * t k) + 1) + 180 * (m k + 2) * (2 ^ (2 * t k) + 1)
def rowP (k : ℕ) : ℕ := 4 * 2 ^ (2 * t k) + m k + 7

theorem row_ok (k s d : ℕ) (hs : s ≤ t k) (hd : d ≤ t k) :
    (run QueryGradeDirectoryRAM.build (cfgF k s d)).OK
      (Tape.tab (m k + 1) fun j => Shape.rankTape (t k) j s d) (1 * (rowW k + 1)) (rowP k) := by
  have hS := look_levels (2 * t k) s (by omega)
  have hD := look_levels (2 * t k) d (by omega)
  have h := QueryGradeDirectoryRAM.build_ok (2 ^ (2 * t k)) (SparseMiddleGradesRAM.grade (2 * t k) s)
    (SparseMiddleGradesRAM.grade (2 * t k) d) (QF k)
    (fun i _ => (SparseMiddleGradesRAM.grade_bound _ _ i).le)
    (fun j hj => by
      have hj' : j < m k + 1 := hj
      simp only [QF, Tape.look_tab, hj', ↓reduceIte]
      exact Nat.pow_le_pow_right (by norm_num) (by have := m_le_two_t k; omega))
  have hval : QueryGradeDirectoryRAM.table (2 ^ (2 * t k)) (SparseMiddleGradesRAM.grade (2 * t k) s)
      (SparseMiddleGradesRAM.grade (2 * t k) d) (QF k) =
      Tape.tab (m k + 1) fun j => Shape.rankTape (t k) j s d := by
    unfold QueryGradeDirectoryRAM.table
    refine Multiscale.PlanCanList.tab_congr fun j hj => ?_
    have hj' : j < m k + 1 := hj
    simp only [QF, Tape.look_tab, hj', ↓reduceIte, Shape.rankTape]
  rw [hval, SparseMiddleGradesRAM.grade_len, SparseMiddleGradesRAM.grade_len] at h
  have c1 := Nat.choose_le_two_pow (2 * t k) s
  have c2 := Nat.choose_le_two_pow (2 * t k) d
  have hQl : (QF k).len = m k + 1 := rfl
  rw [hQl] at h
  unfold cfgF; rw [LvF, hS, hD]
  refine h.mono ?_ ?_
  · unfold rowW
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 180 (le_refl (m k + 1 + 1))) (Nat.succ_le_succ c2)
    nlinarith
  · unfold rowP; omega

theorem rowP_small : Small (fun k : ℕ => 2 ^ k) rowP :=
  small_lin _ 40 fun k => by
    have := pow_two_t_le k; have := m_le k; have : k < 2 ^ k := Nat.lt_two_pow_self
    unfold rowP; omega

theorem rowW_small : Small small rowW :=
  ((smallS_N.add ((Small.const _ 65).mul (smallS_N.add (Small.const _ 1)))).add
    (((Small.const _ 180).mul (smallS_m.add (Small.const _ 1))).mul (smallS_N.add (Small.const _ 1)))).mono
    fun k => by unfold rowW; simp only [Nat.add_assoc]; exact le_refl _

/-! ## The row `(0, 0)` on `c2` -/

theorem lv_c1 : c1.Moves (fun _ => 0) (a (a w)) LvF := cherry (t := a (a w)) b4 LvF
theorem q_c2 : c2.Moves (fun _ => 0) (a w) QF := cherry (t := a w) c1 QF

theorem row00_dry : c2.Dry small (a (a w))
    (fun k => Tape.tab (m k + 1) fun j => Shape.rankTape (t k) j 0 0) := by
  have hLv : c2.Dry small (a (a w)) LvF :=
    ((Moves.transfer lv_c1 (Instant.extend (t := a w) c1 QF)).congr fun _ => rfl).dunes small
  have hQ : c2.Dry small (a w) QF := q_c2.dunes small
  have h0 : c2.Dry small w fun _ => 0 := (Grain.wc 0).dry
  have hN : c2.Dry small w fun k => 2 ^ (2 * t k) :=
    (Grain.twoPow ((nick_c2 nick_2t).grain small) (smallS_N.mono fun k => (Nat.lt_two_pow_self).le)
      (small_lin (fun k => 2 ^ (2 * t k)) 8 fun k => by have := pow_two_t_le k; omega)).dry
  have hcfg : c2.Dry small QueryGradeDirectoryRAM.Configuration fun k => cfgF k 0 0 :=
    Dry.pair (Dry.pair hN (Dry.look hLv h0)) (Dry.pair (Dry.look hLv h0) hQ)
  have hrow := can_of_prog (s := QueryGradeDirectoryRAM.Configuration) (t := a (a w)) c2.size
    (fun k => cfgF k 0 0) (fun k => Tape.tab (m k + 1) fun j => Shape.rankTape (t k) j 0 0)
    rowW rowP QueryGradeDirectoryRAM.build 1 rowP_small
    (fun k => row_ok k 0 0 (Nat.zero_le _) (Nat.zero_le _))
  exact PolyCan.pipe hcfg (PolyCan.of_can hrow rowW_small)

/-! ## The stage -/

theorem stage_c2 : c2.Dry small TRanks ranks := row00_dry.congr fun _ => rfl

/-- **C1c**: the rank row `(0, 0)` (`Cube.PlannerSpec.stage_ranks`). -/
theorem stage_ranks : b4.Dry small TRanks ranks :=
  PolyCan.bind levels_dry (PolyCan.bind stride_dry stage_c2)

end
end Cube.PlanStageRanks


