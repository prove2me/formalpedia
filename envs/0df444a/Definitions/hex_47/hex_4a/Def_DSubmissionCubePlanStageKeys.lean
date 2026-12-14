-- Prove2me | Definitions.hex_47.hex_4a.Def_DSubmissionCubePlanStageKeys
-- name    : DSubmissionCubePlanStageKeys
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:22:06.697901+00:00
-- url     : https://prove2.me/theorems/474ad02f-47c4-5f15-b2b1-2e32a81d76a2
-- title:
--   D module Submission.Cube.PlanStageKeys
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_40.hex_bc.Def_DSubmissionCubePlanPortFacts
import Definitions.hex_eb.hex_81.Def_DSubmissionCubePlanStageKeysRAM
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_52.hex_c0.Def_DSubmissionCubePlanStageCodesTapes
import Definitions.hex_34.hex_7f.Def_DSubmissionCubePlanStageCodesLists
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_18.hex_3d.Def_DSubmissionMultiscalePlanStageCodesRAM
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Work item A2: the `keyTab` stage of the planner

Cube port of `Multiscale/PlanStageKeys.lean` (credit to its authors).

`PlanStageKeys.stage_keys : b2.Dry small TKeys keyTab`, the statement of
`PlannerSpec.stage_keys`, and the read-back facts `PlanStageKeys.maskCode_wbit`,
`PlanStageKeys.maskCode_lt` (statements of `PlannerSpec.maskCode_wbit/lt`, in
`PlanStageKeysPure`).

Route (helper files `PlanStageKeys*.lean`):
* `keyTab_eq` (Pure): the stage value on numbers. A pair of labels is the pair code
  `c = c₁·W + c₂` (`v = labelOf c₁`, `w = labelOf c₂`), `freePairs` is the filter `PL` of
  `range (W·W)` by odd distance (every pair is `Covered` by the greedy banks,
  `greedyBanks_covered_all`), and `keyList = dedup` is the filter of the index range of `PL`
  by "no later index with an equal key" (`dedup_eq_filter_range`, `lastN`). Keys are compared
  through `keyEqN` (mask, common code, form and flip indices per block; `keyEqN_iff`). Every
  field of `keyEnc` is a word function of `(c₁, c₂)` (`keyEncC`, `keyEnc_eq`); the first form
  and first flip are searches over the stored banks of `codes` with the separation and
  admissibility tests read off parities (`sepN_iff`, `admN_iff`).
* `keyTabT` (here): the table as a filter loop over the index range of `PL` (cost
  `O(|PL|²·d·|bank|·L)`, polynomial in `small`), with the per-key fields derived in
  `PlanStageKeysRAM`. -/

namespace Cube.PlanStageKeys
open Multiscale Multiscale.PlanStageCodes
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.PlanCanList (ofList filter_dry count_grain)
open Cube.PlannerSpec (b1 b2 small keyTab)
open Multiscale.PlannerSpec (TKeys)
open Cube.PlanStageCodes

noncomputable section

theorem PL_len (k : ℕ) : (PL k).length ≤ U k := by
  have := W2_le_U k
  rw [sq] at this
  exact ((List.length_filter_le _ _).trans (by simp)).trans this

theorem PL_mem (k : ℕ) : ∀ x ∈ PL k, x ≤ U k := fun x hx => by
  have h := List.mem_range.1 (List.mem_filter.1 hx).1
  have := W2_le_U k
  rw [sq] at this
  omega

section Top
variable {κ : Type} {q : Bench false κ} {f : κ → ℕ}

theorem WG (g : q.Instant b1 f) : q.Grain (fun e => small (f e)) fun e => WidthPlan.W (f e) :=
  (WN g).grain _

theorem PLT (g : q.Instant b1 f) : q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (PL (f e)) := by
  have hW := WG g
  have nG := hW.mul hW
  have nS : Small (fun e => small (f e)) fun e => WidthPlan.W (f e) * WidthPlan.W (f e) :=
    (UqS (f := f)).mono fun e => by rw [← sq]; exact W2_le_U _
  have sc := scanI g fun e => WidthPlan.W (f e) * WidthPlan.W (f e)
  have j := chopG nG
  have Wt := trG (fun e => WidthPlan.W (f e) * WidthPlan.W (f e)) hW
  have pv := (cardNG sc (j.div Wt) (j.residue Wt)).residue (Grain.wc 2)
  refine (filter_dry (t := w) nG nS (fun e j => decide (cardN (f e) (j / WidthPlan.W (f e))
    (j % WidthPlan.W (f e)) % 2 = 1)) _ (fun _ j => j) pv.dry (fun d => ?_) j.dry).congr fun e => ?_
  · rw [decide_eq_true_iff]; omega
  · rw [List.map_id']; rfl

theorem PLlenG (g : q.Instant b1 f) : q.Grain (fun e => small (f e)) fun e => (PL (f e)).length :=
  dryLen (PLT g) ((Uq g).mono fun e => PL_len _)

/-- Reading `PL` at a derived index. -/
theorem PLlook (g : q.Instant b1 f) {x : κ → ℕ} (hx : q.Grain (fun e => small (f e)) x) :
    q.Grain (fun e => small (f e)) fun e => (PL (f e)).getD (x e) 0 :=
  lookG (PLT g) hx (Uq g) fun e => PL_mem _

theorem lastNG (g : q.Instant b2 f) {i : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i) :
    q.Grain (fun e => small (f e)) fun e => lastN (f e) (i e) := by
  have g1 := g1of g
  have hn := PLlenG g1
  have hnS := (UqS (f := f)).mono fun e => PL_len (f e)
  have sc := scanI g1 fun e => (PL (f e)).length
  have sc2 := scanI2 g fun e => (PL (f e)).length
  have j := chopG hn
  have ej := PLlook sc j
  have ei := PLlook sc (trG (fun e => (PL (f e)).length) hi)
  have Wt := trG (fun e => (PL (f e)).length) (WG g1)
  have kq := keyEqNG sc2 (ej.div Wt) (ej.residue Wt) (ei.div Wt) (ei.residue Wt)
  have pv := ((trG (fun e => (PL (f e)).length) hi).cmp j).mul kq
  refine count_grain hn hnS _ _ pv.dry fun d => ?_
  simp only [Bool.and_eq_true, decide_eq_true_iff, mul_ne_zero_iff]
  split_ifs <;> simp_all

theorem keyTabT (g : q.Instant b2 f) :
    q.Dry (fun e => small (f e)) TKeys fun e => keyTabN (f e) := by
  have g1 := g1of g
  have hn := PLlenG g1
  have hnS := (UqS (f := f)).mono fun e => PL_len (f e)
  have sc := scanI g1 fun e => (PL (f e)).length
  have sc2 := scanI2 g fun e => (PL (f e)).length
  have j := chopG hn
  have ej := PLlook sc j
  have Wt := trG (fun e => (PL (f e)).length) (WG g1)
  have pv := (lastNG sc2 j).cmp (Grain.wc 1)
  have T1 := filter_dry (t := PlannerSpec.KeyEnc) hn hnS (fun e i => decide (lastN (f e) i = 0)) _
    (fun e i => keyEncC (f e) ((PL (f e)).getD i 0 / WidthPlan.W (f e))
      ((PL (f e)).getD i 0 % WidthPlan.W (f e))) pv.dry
    (fun d => by rw [ite_lt_one_ne, decide_eq_true_iff])
    (keyEncT sc2 (ej.div Wt) (ej.residue Wt))
  -- the plain order
  have LG := (LN g1).grain fun e => small (f e)
  have jL := chopG LG
  have P0 := posT g1 (fun _ p => decide (p ≠ 0)) _ ((Grain.wc 0).cmp jL) fun d => by
    rw [decide_eq_true_iff]; split_ifs <;> omega
  have nG := Multiscale.PlanCanParams.grain_sub LG (Grain.wc 1)
  have sc1 := scanI g1 fun e => Policy.L (f e) - 1
  have T2 := arrayG (t := w) nG (LS'.mono fun _ => Nat.sub_le _ _) (fun e i => (PLs (f e)).getD i 0)
    (posLook sc1 _ (Dry.transfer P0 (Instant.scan q _)) (chopG nG)).dry
  exact T1.pair T2

end Top

/-- **A2.** The encoded key list, in polynomial work. -/
theorem stage_keys : b2.Dry small TKeys keyTab :=
  (keyTabT (self_instant b2)).congr fun k => (keyTab_eq k).symm

end

end Cube.PlanStageKeys


