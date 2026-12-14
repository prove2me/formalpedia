-- Prove2me | Definitions.hex_bf.hex_f8.Def_DSubmissionCubePlanStageVTapes
-- name    : DSubmissionCubePlanStageVTapes
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:47:57.157157+00:00
-- url     : https://prove2.me/theorems/bff8b0b9-771b-5d38-8792-8a01ea76c07b
-- title:
--   D module Submission.Cube.PlanStageVTapes
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_40.hex_bc.Def_DSubmissionCubePlanPortFacts
import Definitions.hex_c4.hex_e5.Def_DSubmissionMultiscalePlannerPoC
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false

/-! # Planner stage D1: the volume tapes (chirp chart and gauge table)

Cube port of `Multiscale/PlanStageVTapes.lean` (credit to its authors).

`stage_vtapes : Lin b5 (fun _ => 2) TVol vtapes` (work item D1 of `PlannerSpec`).

* **Chirp chart.** `PlannerPoC.powers`, `table`, `liftM` compose (`Bench.caseM`) to a closed
  derivation of `liftColumns (digitTab m a) f` from the parameters `(m, a, f, 0, 0)` with work
  `V + f + 2^(2(m+a))·(a+1) + 1`; `Can.unfold_bound` turns it into one program and
  `PlannerSpec.can_of_prog` re-reads it over the width bench (word bound `2^k`).
  `PlannerPoC.chirpChart_tape` identifies it with `(chirpChart m f).tape`.
* **Gauge table.** The closed program `MiddleGaugeTableRAM.compile` on `(m+a, f)`
  (`compile_ok`, work `1400·(V+1)`), again through `can_of_prog`.

The parameters `m`, `a`, `f` are read from the `params` tuple of the `b5` environment. -/

namespace Cube.PlanStageVTapes
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Bench Filter
open Cube.WidthPlan Cube.PlannerSpec
open Multiscale.PlannerSpec (Cell can_of_prog TVol)
open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns)
noncomputable section

/-! ## Reading the parameters -/

theorem hPar : b5.Moves (fun _ => 0) Multiscale.PlanCanParams.Out Cube.PlannerSpec.params :=
  Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst (envNow b5)))))

theorem hm : b5.Moves (fun _ => 0) w m :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd hPar))))

theorem ha : b5.Moves (fun _ => 0) w a :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd hPar)))))))

theorem hf : b5.Moves (fun _ => 0) w f :=
  Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd
    (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd hPar))))))))))))

/-! ## Size bounds over the width bench -/

/-- `m + a` is at most linear in `k` (eventually `2(m+a) ≤ k`). -/
theorem ma_lin : ∃ C, ∀ k, m k + a k ≤ C * (k + 1) :=
  Multiscale.PlanCanParams.lin_of_eventually (fun k => m k + a k) 1 (by
    filter_upwards [eventually_f_pos] with k hk
    have := (Cube.PlanStageParams.fold_bounds k hk).2
    omega)

theorem small_ma : Small (fun k : ℕ => 2 ^ k) fun k => m k + a k := by
  obtain ⟨C, hC⟩ := ma_lin
  refine (Multiscale.PlanCanParams.pow_lin C).mono fun k => ?_
  have h1 := hC k
  have h2 : C * (k + 1) < 2 ^ (C * (k + 1)) := Nat.lt_two_pow_self
  omega

theorem small_col : Small (fun k : ℕ => 2 ^ k) fun k => 2 ^ (2 * (m k + a k)) := by
  obtain ⟨C, hC⟩ := ma_lin
  refine (Multiscale.PlanCanParams.pow_lin (2 * C)).mono fun k => Nat.pow_le_pow_right (by norm_num) ?_
  have h1 := hC k
  rw [Nat.mul_assoc]
  omega

theorem vol_eq (k : ℕ) : (2 ^ (2 * (m k + a k))) ^ f k = V k := by
  rw [← pow_mul, V, Nat.mul_comm]

theorem V_le (k : ℕ) : V k ≤ 2 ^ k := by
  have h := low_le_k k
  unfold low at h
  unfold V
  exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_comm]; exact h)

theorem k_le (k : ℕ) : k ≤ 2 ^ k := Nat.lt_two_pow_self.le

/-! ## The chirp chart -/

/-- The PoC column lift, composed: parameters `q ↦ liftColumns (digitTab m a) f`. -/
theorem poc_lift : Multiscale.PlannerPoC.b0.Moves Multiscale.PlannerPoC.work (Ty.a Multiscale.PlannerPoC.Cell)
    fun q => Multiscale.PlannerPoC.G q q.2.2.1 :=
  Bench.caseM Multiscale.PlannerPoC.powers (Bench.caseM Multiscale.PlannerPoC.table Multiscale.PlannerPoC.liftM)

/-- The numeric parameters of the chirp chart (`lb = R = 0`). -/
def xc (k : ℕ) : Multiscale.PlannerPoC.Par := (m k, a k, f k, 0, 0)

theorem size_xc (k : ℕ) : Multiscale.PlannerPoC.size (xc k) = V k + 2 ^ (2 * (m k + a k)) + 1 + f k := by
  unfold Multiscale.PlannerPoC.size Multiscale.PlannerPoC.vol Multiscale.PlannerPoC.nb xc
  simp only [pow_zero, add_zero]
  rw [vol_eq]

theorem work_xc (k : ℕ) :
    Multiscale.PlannerPoC.work (xc k) = V k + f k + 2 ^ (2 * (m k + a k)) * (a k + 1) + 1 := by
  unfold Multiscale.PlannerPoC.work Multiscale.PlannerPoC.vol Multiscale.PlannerPoC.nb xc
  simp only [pow_zero]
  rw [vol_eq]

theorem chirp_can : Can false (fun k : ℕ => 2 ^ k) Multiscale.PlannerPoC.Inp (Ty.a Cell) xc
    (fun k => liftColumns (Multiscale.PlannerPoC.digitTab (m k) (a k)) (f k))
    (fun k => Multiscale.PlannerPoC.work (xc k)) := by
  obtain ⟨prog, C, d, h⟩ := Can.unfold_bound poc_lift
  have hS : Small (fun k : ℕ => 2 ^ k) fun k => Multiscale.PlannerPoC.size (xc k) :=
    ((((Small.self _).add small_col).add (Small.const _ 1)).add (Small.self _)).mono fun k => by
      rw [size_xc]
      have := V_le k
      have := k_le k
      have : f k ≤ k := (f_le k).trans (Nat.div_le_self _ _)
      omega
  exact can_of_prog _ _ _ _ (fun k => (Multiscale.PlannerPoC.size (xc k) + 2) ^ d) prog C
    ((hS.add (Small.const _ 2)).pow d) fun k => h (xc k)

theorem chirp_moves : b5.Moves (fun k => 0 + Multiscale.PlannerPoC.work (xc k)) (Ty.a Cell)
    fun k => liftColumns (Multiscale.PlannerPoC.digitTab (m k) (a k)) (f k) := by
  have hin : b5.Moves (fun _ => 0) Multiscale.PlannerPoC.Inp xc :=
    Moves.pair hm (Moves.pair ha (Moves.pair hf (Moves.pair (Moves.wc 0) (Moves.wc 0))))
  exact Can.pipe hin chirp_can

/-! ## The gauge table -/

/-- The gauge table of the cube plan (the second tape of `vtapes`). -/
def gaugeT (k : ℕ) : Tape (ℕ × ℕ) := AdaptiveDFT.MiddleGaugeTableRAM.table (m k + a k) (f k)

theorem gauge_moves : b5.Moves (fun k => 0 + 2 ^ (2 * (m k + a k) * f k)) (Ty.a Cell)
    gaugeT := by
  have hH : b5.Moves (fun _ => 0) w fun k => m k + a k := Can.wadd hm ha small_ma
  have hin : b5.Moves (fun _ => 0) (p w w) fun k => (m k + a k, f k) := Moves.pair hH hf
  have hV : ∀ k, 2 ^ (2 * (m k + a k) * f k) ≤ 2 ^ k := fun k =>
    Nat.pow_le_pow_right (by norm_num) (by
      have := low_le_k k; unfold low at this; exact this)
  have hg := can_of_prog (fun k : ℕ => 2 ^ k) (fun k => (m k + a k, f k)) gaugeT
    (fun k => 2 ^ (2 * (m k + a k) * f k)) (fun k => 2 ^ (2 * (m k + a k) * f k) + 4)
    AdaptiveDFT.MiddleGaugeTableRAM.compile 1400
    ((Small.self _).add (Small.const _ 4) |>.mono fun k => by have := hV k; omega)
    fun k => AdaptiveDFT.MiddleGaugeTableRAM.compile_ok _ _
  exact Can.pipe hin hg

/-! ## The stage -/

/-- The polynomial part of the stage cost. -/
def G (k : ℕ) : ℕ := f k + 2 ^ (2 * (m k + a k)) * (a k + 1) + 1

theorem col_le_small (k : ℕ) : 2 ^ (2 * (m k + a k)) ≤ small k := by
  have : 2 ^ (2 * (m k + a k)) ≤ 2 ^ smallExp k :=
    Nat.pow_le_pow_right (by norm_num) (by unfold smallExp; omega)
  unfold small; omega

theorem small_G : Small small G := by
  refine (((Small.self small).add ((Small.self small).mul ((Small.self small).add
    (Small.const _ 1)))).add (Small.const _ 1)).mono fun k => ?_
  have h1 := col_le_small k
  have h2 : f k ≤ small k :=
    ((f_le k).trans (Nat.div_le_self _ _)).trans (le_small k)
  have h3 : a k < 2 ^ (2 * (m k + a k)) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : 2 ^ (2 * (m k + a k)) * (a k + 1) ≤ small k * (small k + 1) :=
    Nat.mul_le_mul h1 (by omega)
  unfold G
  omega

/-- **D1.** The chirp chart and the gauge table: two tapes of length `V`. -/
theorem stage_vtapes : Lin b5 (fun _ => 2) TVol vtapes := by
  have hc := chirp_moves
  have hg := gauge_moves
  have hpair : b5.Moves (fun k => (0 + Multiscale.PlannerPoC.work (xc k)) + (0 + 2 ^ (2 * (m k + a k) * f k)))
      TVol fun k => (liftColumns (Multiscale.PlannerPoC.digitTab (m k) (a k)) (f k), gaugeT k) :=
    Moves.pair (hc.weaken (Dom.of_le fun k => Nat.le_add_right _ _))
      (hg.weaken (Dom.of_le fun k => Nat.le_add_left _ _))
  have hv : ∀ k, (liftColumns (Multiscale.PlannerPoC.digitTab (m k) (a k)) (f k), gaugeT k) =
      vtapes k := fun k => by
    unfold vtapes
    rw [Multiscale.PlannerPoC.chirpChart_tape]
    rfl
  refine Lin.of_moves (hpair.congr hv) (fun k => ?_) small_G
  have h1 := work_xc k
  have h2 : 2 ^ (2 * (m k + a k) * f k) = V k := by
    unfold V; rw [Nat.mul_comm]
  rw [h1, h2]
  unfold G
  omega

end
end Cube.PlanStageVTapes


