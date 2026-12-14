-- Prove2me | Definitions.hex_aa.hex_9a.Def_DSubmissionCubePlanStageEndsMath
-- name    : DSubmissionCubePlanStageEndsMath
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:52:54.566183+00:00
-- url     : https://prove2.me/theorems/aa9adefb-3ba0-5d35-ace3-6d49a2321ac6
-- title:
--   D module Submission.Cube.PlanStageEndsMath
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_a2.hex_fb.Def_DSubmissionMultiscalePlanStageEndsMath
import Definitions.hex_1d.hex_14.Def_DSubmissionCubePlanStageParams
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # B1 helper: the endpoint charts as numeric column tables

Pure mathematics for `PlanStageEnds.stage_ends'`:

* bits of digit sums (`wbit_digits`, `digits_lt`) and of masks (`mask_wbit`, a local proof
  that avoids the open `PlannerSpec.maskCode_wbit`);
* **the fits decision**: a fitting source (destination) endpoint exists iff the label is red
  (blue) on `D` (`src_exists_iff`, `dst_exists_iff`), using `KeyFacts.keyList_letters` for
  the blue (red) letters at every position of `D`;
* the chart of an endpoint label as `liftColumns` of one column table chosen by one numeric
  bit (`src_chart`, `dst_chart`; for a label that does not fit, the identity table);
* on the plan of width `k`: every local label of a realized key is a red source `srcLoc`
  and a blue destination `dstLoc` (coset coordinates, `KeyFacts.srcLabel_src`,
  `dstLabel_dst`), so all charts of one side of a key are the lift of one column table
  `Tsrc k e` / `Tdst k e` read from the key encoding (`src_entry`, `dst_entry`,
  `freeEnds_eq`). Only these two lemmas see the local-label enumeration.

Cube port of `Multiscale/PlanStageEndsMath.lean` (credit to its authors). Only the section
"The plan of width `k`" depends on the width plan; it is copied here with
`Multiscale.{WidthPlan,Policy,PlannerSpec}` replaced by the cube modules. The generic sections
(digit sums, masks, the fits decision, `srcM`/`dstM`, `src_chart`/`dst_chart`, `lk`,
`finTab_lk`) are imported unchanged from `Multiscale.PlanStageEnds`, so that the generic RAM
layer `Multiscale/PlanStageEndsRAM.lean` (`key_moves`, stated with these `srcM`/`dstM`/`lk`)
applies verbatim to the cube tables `Tsrc`/`Tdst`. -/

namespace Cube.PlanStageEnds
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.ChartDigits
open Multiscale (Shape)
open Multiscale.PlanStageEnds (srcM dstM lk finTab_lk mask_wbit src_chart dst_chart)
noncomputable section

/-! ## The plan of width `k` -/

section Plan
open Cube.PlannerSpec Cube.WidthPlan
open Multiscale.PlannerSpec (KeyEnc finTab)
open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns)

/-- The encoding of key `e`. -/
abbrev KE (k e : ℕ) : KeyEnc.T := keyEnc k (key k e)
/-- Letter widths, offsets and the plain order (tapes of earlier stages). -/
def ppT (k : ℕ) : Tape ℕ := (keyTab k).2
/-- Fields of the key encoding. -/
def dmE (k e : ℕ) : ℕ := (KE k e).1.1
def ellE (k e : ℕ) : ℕ := (KE k e).1.2.2
def ptE (k e : ℕ) : ℕ := (KE k e).2.2.1.1
def hsE (k e : ℕ) : ℕ := (KE k e).2.2.1.2.2.1
def spT (k e : ℕ) : Tape ℕ := (KE k e).2.2.2.1.1
def dpT (k e : ℕ) : Tape ℕ := (KE k e).2.2.2.1.2.1

/-- The source column table of key `e`. -/
def Tsrc (k e : ℕ) : Tape (ℕ × ℕ) :=
  endTab (m k) (Cube.WidthPlan.a k) (Policy.L k) (srcM (dmE k e) (ptE k e) (hsE k e) (lk (spT k e)) (lk (ppT k)) false)
    (srcM (dmE k e) (ptE k e) (hsE k e) (lk (spT k e)) (lk (ppT k)) true)
/-- The destination column table of key `e`. -/
def Tdst (k e : ℕ) : Tape (ℕ × ℕ) :=
  endTab (m k) (Cube.WidthPlan.a k) (Policy.L k)
    (dstM (Policy.L k) (dmE k e) (ptE k e) (hsE k e) (lk (dpT k e)) (lk (ppT k)) false)
    (dstM (Policy.L k) (dmE k e) (ptE k e) (hsE k e) (lk (dpT k e)) (lk (ppT k)) true)
theorem key_mem (k e : ℕ) (he : e < nK k) : key k e ∈ (Sh k).keyList (Bk k) := by
  unfold key
  rw [List.getD_eq_getElem _ _ he]
  exact List.getElem_mem he


variable (k e : ℕ)



theorem p0_eq : (Sh k).p₀.val = 0 := rfl
theorem pt_eq : ((Sh k).ptOf (key k e)).val = ptE k e := by simp only [ptE, KE, keyEnc]
theorem hs_eq : (Sh k).hsOf (key k e) = hsE k e := by simp only [hsE, KE, keyEnc]
theorem ell_eq : ellE k e = ell k e := by simp only [ellE, KE, keyEnc, ell]
theorem pp_lk (i : Fin ((Sh k).L - 1)) : ((Sh k).plainPos i).val = lk (ppT k) i.val :=
  (finTab_lk _ (fun i => ((Sh k).plainPos i).val) i).symm
theorem sp_lk (i : Fin ((Sh k).L - 1)) : ((Sh k).srcPos (key k e) i).val = lk (spT k e) i.val :=
  (finTab_lk _ (fun i => ((Sh k).srcPos (key k e) i).val) i).symm
theorem dp_lk (i : Fin ((Sh k).L - 1)) : ((Sh k).dstPos (key k e) i).val = lk (dpT k e) i.val :=
  (finTab_lk _ (fun i => ((Sh k).dstPos (key k e) i).val) i).symm



theorem dm_iff (q : Fin (Sh k).L) : q ∈ (key k e).D ↔ wbit (dmE k e) q.val = 1 := mask_wbit _ q

/-- **Source endpoint chart of every local label** of a realized key: the coset source labels are
red sources, so the chart is the source column table (independent of the label). -/
theorem src_entry (he : e < nK k) (l : ℕ) :
    ((Sh k).chartOf (m k) (f k) (srcE k e l)).tape = liftColumns (Tsrc k e) (f k) := by
  have hσ := key_mem k e he
  have hs := Shape.srcLabel_src (Bk k) (key k e) hσ (Shape.unpackLocal (ell k e) l)
  have h := src_chart (Bk k) (hL k) (key k e) hσ (dmE k e) (ptE k e) (hsE k e) (lk (ppT k))
    (p0_eq k) (dm_iff k e) (pt_eq k e) (hs_eq k e) (pp_lk k) (lk (spT k e)) (sp_lk k e)
    (m := m k) (f := f k) (srcLoc k e l) hs.1 0
    ⟨fun _ p hp => Shape.src_red (Bk k) (key k e) _ hs p hp, fun _ => rfl⟩
  rw [if_pos rfl] at h
  exact h

/-- **Destination endpoint chart of every local label**: the coset destination labels are blue. -/
theorem dst_entry (he : e < nK k) (l : ℕ) :
    ((Sh k).chartOf (m k) (f k) (dstE k e l)).tape = liftColumns (Tdst k e) (f k) := by
  have hσ := key_mem k e he
  have hd : (Bk k).Dst (key k e) (dstLoc k e l) :=
    Shape.dstLabel_dst (Bk k) (key k e) hσ (Shape.unpackLocal (ell k e) l)
  have h := dst_chart (Bk k) (hL k) (key k e) hσ (dmE k e) (ptE k e) (hsE k e) (lk (ppT k))
    (p0_eq k) (dm_iff k e) (pt_eq k e) (hs_eq k e) (pp_lk k) (lk (dpT k e)) (dp_lk k e)
    (m := m k) (f := f k) (dstLoc k e l) hd.1 0
    ⟨fun _ p hp => by unfold Shape.blueOf; dsimp only; exact hd.2 p hp, fun _ => rfl⟩
  rw [if_pos rfl] at h
  exact h

/-- The endpoint stage value as column lifts of the two tables of every key. -/
theorem freeEnds_eq (k : ℕ) : freeEnds k = Tape.tab (nK k) fun e =>
    (Tape.tab (2 ^ ell k e) fun _ => liftColumns (Tsrc k e) (f k),
     Tape.tab (2 ^ ell k e) fun _ => liftColumns (Tdst k e) (f k)) :=
  Multiscale.PlanCanList.tab_congr fun e he => by
    rw [Multiscale.PlanCanList.tab_congr fun l _ => src_entry k e he l, Multiscale.PlanCanList.tab_congr fun l _ => dst_entry k e he l]

end Plan

end
end Cube.PlanStageEnds


