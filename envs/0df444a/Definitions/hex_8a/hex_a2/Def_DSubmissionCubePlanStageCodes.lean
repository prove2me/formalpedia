-- Prove2me | Definitions.hex_8a.hex_a2.Def_DSubmissionCubePlanStageCodes
-- name    : DSubmissionCubePlanStageCodes
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:16:04.129234+00:00
-- url     : https://prove2.me/theorems/8aa263fe-ee1f-59a6-97d5-72588a3ecf9b
-- title:
--   D module Submission.Cube.PlanStageCodes
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_40.hex_bc.Def_DSubmissionCubePlanPortFacts
import Definitions.hex_52.hex_c0.Def_DSubmissionCubePlanStageCodesTapes
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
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

/-! # Work item A1: the `codes` stage of the planner

Cube port of `Multiscale/PlanStageCodes.lean` (credit to its authors). The generic layers
`Multiscale/PlanStageCodesPure.lean` and `Multiscale/PlanStageCodesRAM.lean` are imported
unchanged; `Enc`, `Lists`, `Kit`, `Tapes` and the `Keys` files are ported.

`PlanStageCodes.stage_codes : b1.Dry small TCodes codes`, the statement of
`PlannerSpec.stage_codes`.

Route (helper files `PlanStageCodes*.lean`):
* `codes_eq` (Lists): the stage value on numbers. Offsets and out offsets are prefix sums
  over the `r` tape of the parameters; the banks are greedy covers on codes,
  `((Bk k).forms i s).map labelCode = formB k i s` and
  `((Bk k).flips i s).map flipCode = flipB k i s`, by `greedy_map` (Pure): `Cover.greedy`
  commutes with encodings of candidates and items whenever the cover relation is read off the
  codes (`formF_code`, `flipF_code`, Enc). The tie-breaking of `Cover.best` is preserved since
  the encoded candidate list keeps the `Enum.allPi` order (`map_allPi_sufN`).
* `greedy_dry` (RAM): the greedy cover as a loop over the fuel with state
  `(remaining items, chosen codes)` (`gstep_iter`), each round an inner loop over candidates
  for the first one of maximal gain (`best_take_succ`); `sufN_dry` builds the mixed-radix
  candidate/item enumerations position by position.
* Every size is below `U k = 12·W k ^ 3`, polynomial in `2^k` and in `small k` (Kit). -/

namespace Cube.PlanStageCodes
open Multiscale Multiscale.PlanStageCodes
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.PlanCanList (ofList)
open Cube.PlannerSpec (b1 small codes)
open Multiscale.PlannerSpec (TCodes)

noncomputable section

/-- **A1.** Offsets, out offsets and the greedy banks as codes, in polynomial work. -/
theorem stage_codes : b1.Dry small TCodes codes := by
  have g0 : b1.Instant b1 id := self_instant b1
  have LG := (LN g0).grain fun k => small (id k)
  have dG := (dN g0).grain fun k => small (id k)
  have dS : Small (fun k => small (id k)) fun k => Policy.d (id k) := UqS.mono fun k => d_le_U _
  -- offsets
  have scL := scanI g0 fun k => Policy.L (id k)
  have jL := chopG LG
  have T1 := arrayG (t := w) LG LS' (fun k p => offL k p) (offG scL jL jS').dry
  have T2 := arrayG (t := w) LG LS' (fun k p => outL k p) (outG scL jL jS' fun d => d.hj.le).dry
  -- banks
  let c1 := b1.scan fun k => Policy.d (id k)
  have g1 : c1.Instant b1 fun e => id e.i := scanI g0 _
  have iG := chopG dG
  have n2G := (sizeG g1 iG).add (Grain.wc 1)
  have n2S : Small (fun e : During (fun k => Policy.d (id k)) => small (id e.i))
      fun e => sizeN (id e.i) e.j + 1 :=
    UqS.mono fun e => (Nat.succ_le_succ (sizeN_le _ _)).trans
      ((L1_le_W _).trans (W_le_U _))
  have g2 := scanI g1 fun e => sizeN (id e.i) e.j + 1
  have iT := trG (fun e => sizeN (id e.i) e.j + 1) iG
  have sG := chopG n2G
  have hsL : ∀ e : During (fun e : During (fun k => Policy.d (id k)) => sizeN (id e.i) e.j + 1),
      e.j ≤ Policy.L (id e.i.i) := fun e => by
    have := e.hj; have := sizeN_le (id e.i.i) e.i.j; omega
  have body := (formBT g2 iT sG hsL).pair (flipBT g2 iT sG hsL)
  have inner := arrayG (t := PlannerSpec.TBank) n2G n2S
    (fun d s => (ofList 0 (formB d.i d.j s), ofList 0 (flipB d.i d.j s))) body
  have outer := arrayG (t := a PlannerSpec.TBank) dG dS
    (fun k i => Tape.tab (sizeN k i + 1) fun s => (ofList 0 (formB k i s), ofList 0 (flipB k i s)))
    inner
  exact ((T1.pair T2).pair outer).congr fun k => (codes_eq k).symm

end

end Cube.PlanStageCodes


