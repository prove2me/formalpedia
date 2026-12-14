-- Prove2me | Definitions.hex_77.hex_20.Def_DSubmissionCubePlanStageChargedKit
-- name    : DSubmissionCubePlanStageChargedKit
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:16:32.653273+00:00
-- url     : https://prove2.me/theorems/77205cb0-d946-5aee-b757-426fe34c3c7e
-- title:
--   D module Submission.Cube.PlanStageChargedKit
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_be.hex_74.Def_DSubmissionCubePlanStageChargedMath
import Definitions.hex_66.hex_80.Def_DSubmissionMultiscalePlanStageSpectraGrain
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_34.hex_7f.Def_DSubmissionCubePlanStageCodesLists
import Definitions.hex_4a.hex_e9.Def_DSubmissionCubePlanStageCodesEnc
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! # Stage C3 (charged tables), word derivations on any bench above `b1`

Every word of `PlanStageChargedMath` (`pcN`, `omN`, `chN`, `subN`, `twN`, `posN`, `negN`, `vanN`,
`agrN`) is a `Grain` (measure `small`) on every bench `q` with `q.Instant b1 f`, built from the
A1 kit (`PlanStageCodes.rG`, `digG`, `bitG`, `eqG`, `twoPowG`); all values are below
`U k = 12·W k ^ 3`. The complex power `(2:ℂ)^n` is a doubling loop (`cpowG`, cost `n`),
so `2^((a+1)·f)` needs only `(a+1)·f ≤ k`.

Cube port of `Multiscale/PlanStageChargedKit.lean` (credit to its authors). The generic `cpowG`/`cpowInvG` are copied with the rest; the words are derived with the cube codes kit `Cube.PlanStageCodes`. -/

namespace Cube.PlanStageCharged
open Multiscale
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Cube.PlannerSpec (b1 small smallExp)
open Cube.PlanStageCodes (U Uq UqS scanI prmM rL dig bitN eqN eqN_le bitN_le)

noncomputable section

section Gen
variable {ι : Type} {b : Bench false ι} {S : ι → ℕ}

/-- `(2:ℂ)^n` by a doubling loop of `n` steps. -/
theorem cpowG {n : ι → ℕ} (hn : b.Grain S n) (hnS : Small S n) :
    b.Dry S sc fun i => (2 : ℂ) ^ n i := by
  let x : ι → ℕ → T sc := fun _ j => (2 : ℂ) ^ j
  have tok := Dry.token (t := sc) b n S x
  have two : (b.climbs n sc x).Dry (fun i => S i.i) sc fun _ => (2 : ℂ) :=
    Dry.congr (PolyCan.add (cl := .scalar) Dry.one Dry.one) fun _ => one_add_one_eq_two
  exact cycleG hn hnS x (Dry.congr Dry.one fun _ => (pow_zero _).symm)
    (Dry.congr (Dry.mul two tok) fun d => by simp only [x, pow_succ]; ring)

theorem cpowInvG {n : ι → ℕ} (hn : b.Grain S n) (hnS : Small S n) :
    b.Dry S sc fun i => ((2 : ℂ) ^ n i)⁻¹ :=
  PolyCan.inv (cpowG hn hnS) fun _ => pow_ne_zero _ (by norm_num)

end Gen

section Kit
variable {κ : Type} {q : Bench false κ} {f : κ → ℕ}

theorem LG (g : q.Instant b1 f) : q.Grain (fun e => small (f e)) fun e => Lk (f e) :=
  (PlanStageCodes.LN g).grain _

theorem LS : Small (fun e => small (f e)) fun e => Lk (f e) :=
  (UqS (f := f)).mono fun e => PlanStageCodes.L_le_U _

theorem upG {n x : κ → ℕ} (h : q.Grain (fun e => small (f e)) x) :
    (q.scan n).Grain (fun d => small (f d.i)) fun d => x d.i :=
  PlanCanParams.grain_lift h

/-- Sums with a summand derivable on the scan bench and a total below `U`. -/
theorem sumU (g : q.Instant b1 f) {n : κ → ℕ} (hn : q.Grain (fun e => small (f e)) n)
    (hnU : ∀ e, n e ≤ U (f e)) (t : κ → ℕ → ℕ)
    (ht : (q.scan n).Grain (fun d => small (f d.i)) fun d => t d.i d.j)
    (hs : ∀ e, ∑ j ∈ range (n e), t e j ≤ U (f e)) :
    q.Grain (fun e => small (f e)) fun e => ∑ j ∈ range (n e), t e j :=
  PlanCanParams.sumG hn ((UqS (f := f)).mono hnU) t ht.dry ((Uq g).mono hs)

theorem pow_L_U (k p : ℕ) (h : p < Lk k) : 2 ^ p ≤ U k :=
  PlanStageCodes.two_pow_le_U_of_le_L k p h.le

theorem bitLG (g : q.Instant b1 f) {x : κ → ℕ} (hx : q.Grain (fun e => small (f e)) x) :
    (q.scan fun e => Lk (f e)).Grain (fun d => small (f d.i)) fun d => bitN (x d.i) d.j :=
  PlanStageCodes.bitG (scanI g _) (upG hx) (chopG (LG g)) fun d => pow_L_U _ _ d.hj

theorem sum_le_L (k : ℕ) (t : ℕ → ℕ) (h : ∀ p, t p ≤ 1) : ∑ p ∈ range (Lk k), t p ≤ U k :=
  (PlanStageCodes.sum_le_of_le_one _ _ h).trans (PlanStageCodes.L_le_U _)

theorem pcG (g : q.Instant b1 f) {x : κ → ℕ} (hx : q.Grain (fun e => small (f e)) x) :
    q.Grain (fun e => small (f e)) fun e => pcN (Lk (f e)) (x e) :=
  sumU g (LG g) (fun e => PlanStageCodes.L_le_U _) (fun e p => bitN (x e) p) (bitLG g hx)
    fun e => sum_le_L _ _ fun p => bitN_le _ _

theorem lbG (g : q.Instant b1 f) : q.Grain (fun e => small (f e)) fun e => WidthPlan.labelBits (f e) :=
  (⟨(prmM g).snd.snd.snd.snd.snd.snd.fst, (Uq g).mono fun e => PlanStageCodes.lb_le_U _⟩ :
    q.Nick fun e => WidthPlan.labelBits (f e)).grain _

theorem omN_le (k x : ℕ) : omN (Lk k) (rL k) x ≤ WidthPlan.labelBits k := by
  rw [tot_eq k]; unfold omN
  exact sum_le_sum fun p _ => by have := bitN_le x p; nlinarith

theorem omG (g : q.Instant b1 f) {x : κ → ℕ} (hx : q.Grain (fun e => small (f e)) x) :
    q.Grain (fun e => small (f e)) fun e => omN (Lk (f e)) (rL (f e)) (x e) :=
  sumU g (LG g) (fun e => PlanStageCodes.L_le_U _) (fun e p => bitN (x e) p * rL (f e) p)
    ((bitLG g hx).mul (PlanStageCodes.rG (scanI g _) (chopG (LG g))))
    fun e => (omN_le _ _).trans (PlanStageCodes.lb_le_U _)

theorem chG (g : q.Instant b1 f) {x : κ → ℕ} (hx : q.Grain (fun e => small (f e)) x) :
    q.Grain (fun e => small (f e)) fun e =>
      chN (Lk (f e)) (rL (f e)) (WidthPlan.labelBits (f e)) 0 (x e) := by
  have two := (Grain.wc 2).mul (omG g hx)
  have lb := lbG g
  have b0 := PlanStageCodes.bitG g hx (Grain.wc 0) fun e => by
    simp only [pow_zero]; have := PlanStageCodes.twelve_le_U (f e); omega
  exact ((two.cmp lb).add ((PlanStageCodes.eqG two lb).mul b0)).congr fun e => rfl

theorem subG (g : q.Instant b1 f) {n u : κ → ℕ} (hn : q.Grain (fun e => small (f e)) n)
    (hu : q.Grain (fun e => small (f e)) u) :
    q.Grain (fun e => small (f e)) fun e => subN (Lk (f e)) (n e) (u e) :=
  sumU g (LG g) (fun e => PlanStageCodes.L_le_U _) (fun e p => bitN (n e) p * (1 - bitN (u e) p))
    ((bitLG g hn).mul (PlanCanParams.grain_sub (Grain.wc 1) (bitLG g hu)))
    fun e => sum_le_L _ _ fun p => by
      have := bitN_le (n e) p; have : 1 - bitN (u e) p ≤ 1 := Nat.sub_le _ _; nlinarith

theorem twG (g : q.Instant b1 f) {n u : κ → ℕ} (hn : q.Grain (fun e => small (f e)) n)
    (hu : q.Grain (fun e => small (f e)) u) (c : ℕ) :
    q.Grain (fun e => small (f e)) fun e =>
      twN (Lk (f e)) (rL (f e)) (WidthPlan.labelBits (f e)) 0 (n e) (u e) c := by
  have par := (PlanCanParams.grain_sub (pcG g hu) (pcG g hn)).residue (Grain.wc 2)
  exact (((chG g hu).mul (PlanStageCodes.eqG (subG g hn hu) (Grain.wc 0))).mul
    (PlanStageCodes.eqG par (Grain.wc c))).congr fun e => rfl

theorem twoL_U (k : ℕ) : 2 ^ Lk k ≤ U k := PlanStageCodes.two_pow_le_U_of_le_L k _ le_rfl

theorem twoLG (g : q.Instant b1 f) : q.Grain (fun e => small (f e)) fun e => 2 ^ Lk (f e) :=
  PlanStageCodes.twoPowG g (LG g) fun e => twoL_U _

theorem sgnG (g : q.Instant b1 f) {n : κ → ℕ} (hn : q.Grain (fun e => small (f e)) n) (c : ℕ) :
    q.Grain (fun e => small (f e)) fun e =>
      ∑ u ∈ range (2 ^ Lk (f e)), twN (Lk (f e)) (rL (f e)) (WidthPlan.labelBits (f e)) 0 (n e) u c :=
  sumU g (twoLG g) (fun e => twoL_U _) _
    (twG (scanI g _) (upG hn) (chopG (twoLG g)) c)
    fun e => ((sum_le_sum fun u _ => twN_le _ _ _ _ _ u c).trans (by simp)).trans (twoL_U _)

theorem posG (g : q.Instant b1 f) {n : κ → ℕ} (hn : q.Grain (fun e => small (f e)) n) :
    q.Grain (fun e => small (f e)) fun e => posK (f e) (n e) := sgnG g hn 0

theorem negG (g : q.Instant b1 f) {n : κ → ℕ} (hn : q.Grain (fun e => small (f e)) n) :
    q.Grain (fun e => small (f e)) fun e => negK (f e) (n e) := sgnG g hn 1

theorem digLG (g : q.Instant b1 f) {x : κ → ℕ} (hx : q.Grain (fun e => small (f e)) x) :
    (q.scan fun e => Lk (f e)).Grain (fun d => small (f d.i)) fun d => dig (f d.i) (x d.i) d.j :=
  PlanStageCodes.digG (scanI g _) (upG hx) (chopG (LG g))
    ((LS.reindex During.i).mono fun d => d.hj.le)

theorem vanG (g : q.Instant b1 f) {n l : κ → ℕ} (hn : q.Grain (fun e => small (f e)) n)
    (hl : q.Grain (fun e => small (f e)) l) :
    q.Grain (fun e => small (f e)) fun e => vanN (f e) (n e) (l e) :=
  sumU g (LG g) (fun e => PlanStageCodes.L_le_U _)
    (fun e p => (1 - bitN (n e) p) * (1 - eqN (dig (f e) (l e) p) 0))
    ((PlanCanParams.grain_sub (Grain.wc 1) (bitLG g hn)).mul
      (PlanCanParams.grain_sub (Grain.wc 1) (PlanStageCodes.eqG (digLG g hl) (Grain.wc 0))))
    fun e => sum_le_L _ _ fun p => by
      have h1 : 1 - bitN (n e) p ≤ 1 := Nat.sub_le _ _
      have h2 : 1 - eqN (dig (f e) (l e) p) 0 ≤ 1 := Nat.sub_le _ _
      nlinarith

theorem agrG (g : q.Instant b1 f) {n l l' : κ → ℕ} (hn : q.Grain (fun e => small (f e)) n)
    (hl : q.Grain (fun e => small (f e)) l) (hl' : q.Grain (fun e => small (f e)) l') :
    q.Grain (fun e => small (f e)) fun e => agrN (f e) (n e) (l e) (l' e) :=
  sumU g (LG g) (fun e => PlanStageCodes.L_le_U _)
    (fun e p => bitN (n e) p * (1 - eqN (dig (f e) (l e) p) (dig (f e) (l' e) p)))
    ((bitLG g hn).mul (PlanCanParams.grain_sub (Grain.wc 1)
      (PlanStageCodes.eqG (digLG g hl) (digLG g hl'))))
    fun e => sum_le_L _ _ fun p => by
      have h1 := bitN_le (n e) p
      have h2 : 1 - eqN (dig (f e) (l e) p) (dig (f e) (l' e) p) ≤ 1 := Nat.sub_le _ _
      nlinarith

end Kit

end

end Cube.PlanStageCharged


