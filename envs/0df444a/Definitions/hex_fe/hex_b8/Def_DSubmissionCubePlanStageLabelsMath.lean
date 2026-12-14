-- Prove2me | Definitions.hex_fe.hex_b8.Def_DSubmissionCubePlanStageLabelsMath
-- name    : DSubmissionCubePlanStageLabelsMath
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:19:23.906451+00:00
-- url     : https://prove2.me/theorems/feb8acc4-9eab-5ff0-b77c-8ebf32c0c954
-- title:
--   D module Submission.Cube.PlanStageLabelsMath
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_76.hex_e2.Def_DSubmissionCubePlanStageCharged
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_77.hex_20.Def_DSubmissionCubePlanStageChargedKit
import Definitions.hex_34.hex_7f.Def_DSubmissionCubePlanStageCodesLists
import Definitions.hex_4a.hex_e9.Def_DSubmissionCubePlanStageCodesEnc
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Stage C4 (charged charts per label), the column tables

For label code `l < W` and query `j < m`, the charged destination chart and the inverse
charged source chart are the column lifts of one table each (`ChartDigits.dstChart_tape`,
`srcChartInv_tape`):
* `dstT k l j`: the `2^{2H}` entries `(chargedDstNat x, chirpNat x)`;
* `srcT k l j`: the forward entries `(x, chirpNat x)` scattered to `chargedSrcNat x`.
Here `rr = rL k` (letter widths), `oo` reads the out-offset table `finTab L outOffset`, and
`vl = dig k l` (letter codes of `labelOf l`). Both tables are `bounded` (`dstT_bounded`,
`srcT_bounded`), and `labelCharts k` is their lift (`labelCharts_eq`).

Cube port of `Multiscale/PlanStageLabelsMath.lean` (credit to its authors). The column words `chargedDstNat`, `chargedSrcNat`, `chirpNat` and their chart lemmas (`Multiscale.ChartDigits`) are generic and imported unchanged; the tables read the cube width plan. -/

namespace Cube.PlanStageLabels
open Multiscale
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open Cube.PlannerSpec
open Multiscale.PlannerSpec (finTab maskCode flipCode can_of_prog Cell TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol TEnds TRoutes TSpec TGroup TCharged TLabel)
open Multiscale.ChartDigits
open Cube.PlanStageCodes (rL dig)
open Cube.PlanStageCharged (Lk)
open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns bounded)

noncomputable section

/-- The out-offset table. -/
def ooT (k : ℕ) : Tape ℕ := finTab (Sh k).L (Sh k).outOffset

def oo (k p : ℕ) : ℕ := (ooT k).look p 0

theorem ho (k : ℕ) : ∀ p : Fin (Sh k).L, oo k p.val = (Sh k).outOffset p := fun p => by
  simp [oo, ooT, finTab, Tape.look_tab, p.isLt]

/-- Column count `2^{2H}`. -/
abbrev NN (k : ℕ) : ℕ := 2 ^ (2 * (WidthPlan.m k + WidthPlan.a k))

def dstT (k l j : ℕ) : Tape (ℕ × ℕ) :=
  Tape.tab (NN k) fun x =>
    (chargedDstNat (WidthPlan.m k) (WidthPlan.a k) (Lk k) 0 j (rL k) (oo k) (dig k l) x,
      chirpNat (WidthPlan.m k) (WidthPlan.a k) j x)

def srcT (k l j : ℕ) : Tape (ℕ × ℕ) :=
  Tape.sow (NN k) (NN k) (0, 0) fun x =>
    (chargedSrcNat (WidthPlan.m k) (WidthPlan.a k) (Lk k) 0 j (rL k) (oo k) (dig k l) x,
      (x, chirpNat (WidthPlan.m k) (WidthPlan.a k) j x))

theorem dst_eq (k l j : ℕ) (hj : j < WidthPlan.m k) :
    (Shape.dstChart (f := WidthPlan.f k) (WidthPlan.hL k) ((Sh k).labelOf l) ⟨j, hj⟩).tape =
      liftColumns (dstT k l j) (WidthPlan.f k) :=
  ChartDigits.dstChart_tape (WidthPlan.hL k) (rL k) (oo k) (PlanStageCharged.rL_hr k) (ho k)
    (dig k l) ((Sh k).labelOf l) ⟨j, hj⟩ (PlanStageCharged.dig_labelOf k l)

theorem src_eq (k l j : ℕ) (hj : j < WidthPlan.m k) :
    ((Sh k).srcChartInv (WidthPlan.m k) (WidthPlan.f k) (WidthPlan.hL k) ((Sh k).labelOf l) ⟨j, hj⟩).tape =
      liftColumns (srcT k l j) (WidthPlan.f k) :=
  ChartDigits.srcChartInv_tape (WidthPlan.hL k) (rL k) (oo k) (PlanStageCharged.rL_hr k) (ho k)
    (dig k l) ((Sh k).labelOf l) ⟨j, hj⟩ (PlanStageCharged.dig_labelOf k l)

/-- The stage value through the column tables. -/
def labelN (k : ℕ) : TLabel.T :=
  Tape.tab (WidthPlan.W k) fun l =>
    (Tape.tab (WidthPlan.m k) fun j => liftColumns (dstT k l j) (WidthPlan.f k),
     Tape.tab (WidthPlan.m k) fun j => liftColumns (srcT k l j) (WidthPlan.f k))

theorem labelCharts_eq (k : ℕ) : labelCharts k = labelN k := by
  unfold labelCharts labelN
  refine PlanCanList.tab_congr fun l _ => ?_
  refine Prod.ext ?_ ?_ <;> dsimp only <;> refine PlanCanList.tab_congr fun j hj => ?_
  · rw [dif_pos hj]; exact dst_eq k l j hj
  · rw [dif_pos hj]; exact src_eq k l j hj

/-! ## Boundedness -/

theorem frmNat_lt (m L p0 : ℕ) (isDual : Bool) (rr oo vl : ℕ → ℕ) (b : ℕ) (z : ℕ → ℕ) (P l : ℕ) :
    frmNat m L p0 isDual rr oo vl b z P l < 2 := Nat.mod_lt _ (by norm_num)

theorem encBit_lt (m L p0 j : ℕ) (isDual : Bool) (rr oo vl : ℕ → ℕ) (zs zf : ℕ → ℕ)
    (hs : ∀ c, zs c < 2) (c : ℕ) : encBit m L p0 j isDual rr oo vl zs zf c < 2 := by
  unfold encBit
  split_ifs
  · exact frmNat_lt _ _ _ _ _ _ _ _ _ _ _
  · exact hs _
  · exact frmNat_lt _ _ _ _ _ _ _ _ _ _ _

theorem wbit_eta (w : ℕ) : wbit w = fun c => wbit w (0 + c) := funext fun c => by rw [zero_add]

theorem dstNat_lt (m a L p0 j : ℕ) (rr oo vl : ℕ → ℕ) (w : ℕ) :
    chargedDstNat m a L p0 j rr oo vl w < 2 ^ (2 * (m + a)) := by
  unfold chargedDstNat
  exact PlanStageEnds.digits_lt _ (fun b => by
    split_ifs
    · exact encBit_lt _ _ _ _ _ _ _ _ _ _ (fun c => wbit_lt _ _) _
    · exact encBit_lt _ _ _ _ _ _ _ _ _ _ (fun c => wbit_lt _ _) _) _

theorem chirpNat_lt (m a j w : ℕ) : chirpNat m a j w < 2 := Nat.mod_lt _ (by norm_num)

theorem dstT_bounded (k l j : ℕ) : bounded (dstT k l j) := by
  intro i hi
  simp only [dstT, Tape.len_tab] at hi
  simp only [dstT, Tape.look_tab, if_pos hi, Tape.len_tab]
  exact ⟨dstNat_lt _ _ _ _ _ _ _ _ _, chirpNat_lt _ _ _ _⟩

theorem sow_all {α : Type} (P : α → Prop) (len count : ℕ) (z : α) (g : ℕ → ℕ × α) (hz : P z)
    (hg : ∀ x < count, P (g x).2) (i : ℕ) (hi : i < len) : P ((Tape.sow len count z g).look i z) := by
  induction count with
  | zero =>
    show P ((Tape.tab len fun _ => z).look i z)
    rw [Tape.look_tab, if_pos hi]; exact hz
  | succ c ih =>
    show P (((Tape.sow len c z g).set (g c).1 (g c).2).look i z)
    have hlen : i < (Tape.sow len c z g).len := by rw [Tape.len_sow]; exact hi
    have hlen' : i < ((Tape.sow len c z g).set (g c).1 (g c).2).len := by
      rw [Tape.len_set]; exact hlen
    rw [Tape.look_of_lt _ _ hlen']
    simp only [Tape.set]
    split_ifs with h
    · exact hg c (by omega)
    · have := ih (fun x hx => hg x (by omega))
      rw [Tape.look_of_lt _ _ hlen] at this
      exact this

theorem srcT_bounded (k l j : ℕ) : bounded (srcT k l j) := by
  intro i hi
  simp only [srcT, Tape.len_sow] at hi ⊢
  exact sow_all (fun e : ℕ × ℕ => e.1 < NN k ∧ e.2 < 2) _ _ _ _ ⟨Nat.two_pow_pos _, by norm_num⟩
    (fun x hx => ⟨hx, chirpNat_lt _ _ _ _⟩) i hi

theorem dstT_len (k l j : ℕ) : (dstT k l j).len = NN k := rfl
theorem srcT_len (k l j : ℕ) : (srcT k l j).len = NN k := Tape.len_sow _ _ _ _

end

end Cube.PlanStageLabels


