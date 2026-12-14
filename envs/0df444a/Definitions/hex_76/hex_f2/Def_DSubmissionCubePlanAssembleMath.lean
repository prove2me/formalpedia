-- Prove2me | Definitions.hex_76.hex_f2.Def_DSubmissionCubePlanAssembleMath
-- name    : DSubmissionCubePlanAssembleMath
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:23:49.567597+00:00
-- url     : https://prove2.me/theorems/76f2e0ec-906a-5115-abb7-05738cde292b
-- title:
--   D module Submission.Cube.PlanAssembleMath
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_f4.hex_9f.Def_DSubmissionAdaptiveNativeExplicitChartReadRAM
import Definitions.hex_6b.hex_82.Def_DSubmissionAdaptiveNativeGradeBankLedger
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Planner stage D3c, math layer: the preparation as references into the stage pool

The planner's target `Cube.PlannerSpec.target k = preparationAt (Q k) k` is equal to the value
`targetR k` built **only** from the stored stage values of the bench `b13` (`params`, `keyTab`,
`trees`, `ranks`, `vtapes`, `freeEnds`, `freeRoutes`, `spectra`, `charged`, `labelCharts`,
`events`, `grades`) by tuples, `Tape.tab` tables of references and `Tape.look` reads
(`targetR_eq`). Scalars are the width-plan words (`m k`, `f k`, `ell k e`, …); the `Dry` layer
(`PlanAssemble.lean`) reads them from the parameter tuple and the key encoding.

The reference forms, piece by piece (all at `src = dst = 0`, so `(2t).choose 0 = 1`):
* `chirpR`: the chirp phase `((config (m+a) m 0 f 1, 1), [(l, chirp chart) | l < W])`;
* `ingR`, `egR`: the tree levels of `trees` with headers `(f, 1)` and `(1, V)`;
* `srcR`, `dstR`: the free endpoint descriptors (leaf index of `trees`, chart of `freeEnds`);
* `queriesR`: the free queries `(rank row j, source routes j, destination routes j)`;
* `freePlanR`, `freePrepR`: the free rectangles (`Shape.freePlan`, `Shape.freePrepared`);
* `rowMR`, `memR`: the charged destination charts and source descriptors of group `g`,
  query `j`, read from `labelCharts` at the member codes `cR` of `charged`;
* `chPlanR`, `chPrepR`: `Shape.chargedPlan`, `Shape.chargedPrepared`;
* `mixR`, `chPlan1R`, `chPrep1R`: the edge plans `Edge.mixPlan`, `Edge.chargedPlan1`,
  `Edge.chargedPrepared1` (one-query tapes `[oneRank]`);
* `boundaryR`, `edgeR`, `QR`, `targetR`. -/

namespace Cube.PlanAssemble
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open Cube.WidthPlan Cube.PlannerSpec
open Multiscale (Shape)
open Multiscale.PlannerSpec (Cell TGroup KeyEnc)
open Multiscale.PlanCanList (tab_congr ofList)
open AdaptiveDFT
noncomputable section

/-! ## Element types and defaults of the stored tables -/

abbrev EndsE : Ty := p (a (a Cell)) (a (a Cell))
abbrev RoutesE : Ty := p (a (a (a Cell))) (a (a (a Cell)))
abbrev LabelE : Ty := p (a (a Cell)) (a (a Cell))

/-! ## The reference forms -/

/-- The chirp phase (`Shape.chirpPhase` with `R = 1`). -/
def chirpR (k : ℕ) : Multiscale.BoundaryRAM.Phase.T :=
  ((FreeRectangleEndpointsRAM.config (m k + a k) (m k) 0 (f k) 1, 1),
    Tape.tab (W k) fun l => (l, (vtapes k).1))

/-- The ingress levels. -/
def ingR (k : ℕ) : (a Multiscale.BoundaryRAM.Level).T :=
  Tape.tab (Sh k).d fun i => ((f k, 1), (trees k).1.1.look i (Tape.empty _))

/-- The egress levels with their folds. -/
def egR (k : ℕ) : (a (p Multiscale.BoundaryRAM.Level Multiscale.BoundaryRAM.Fold)).T :=
  Tape.tab (Sh k).d fun i =>
    (((f k, 1), (trees k).1.2.1.look i (Tape.empty _)), ((1, V k), (trees k).1.2.2.look i (Tape.empty _)))

/-- The free source descriptors of key `e`. -/
def srcR (k e : ℕ) : (a FreeRectangleEndpointsRAM.Descriptor).T :=
  Tape.tab (2 ^ ell k e) fun l =>
    (((trees k).2.1.look e (Tape.empty _)).look l 0,
      ((freeEnds k).look e (Ty.blank EndsE)).1.look l (Tape.empty _))

/-- The free destination descriptors of key `e`. -/
def dstR (k e : ℕ) : (a FreeRectangleEndpointsRAM.Descriptor).T :=
  Tape.tab (2 ^ ell k e) fun l => (0, ((freeEnds k).look e (Ty.blank EndsE)).2.look l (Tape.empty _))

/-- The free queries of key `e`. -/
def queriesR (k e : ℕ) : (a FreeQueryMixingRAM.Query).T :=
  FreePreparedPlanRAM.queries (m k) (Tape.tab (m k) fun j => (ranks k).look j (Tape.empty _))
    ((freeRoutes k).look e (Ty.blank RoutesE)).1 ((freeRoutes k).look e (Ty.blank RoutesE)).2

/-- The free scale `(2^((a+1)f))⁻¹`. -/
def scaleR (k : ℕ) : ℂ := ((2 : ℂ) ^ ((a k + 1) * f k))⁻¹

/-- The free rectangle plan of key `e`. -/
def freePlanR (k e : ℕ) : FreeRectangleBoundaryRAM.Plan.T :=
  FreeRectangleBoundaryRAM.plan (m k + a k) (m k) ((Sh k).hsOf (key k e)) ((Sh k).hdOf (key k e))
    (f k) 1 1 (ell k e) (V k) (scaleR k) (srcR k e) (dstR k e)
    ((spectra k).look e (Tape.empty _)) (queriesR k e)

/-- The free prepared plan. -/
def freePrepR (k : ℕ) : PreparedGradeBoundaryRAM.Plan.T :=
  ((1, V k), (Tape.tab 0 (fun _ => 0), (trees k).2.2,
    Tape.tab (nK k) fun e => (1, Ty.blank ChargedRectangleBoundaryRAM.Plan, freePlanR k e)))

/-- The stored row of charged group `g`. -/
def grpR (k g : ℕ) : TGroup.T := (charged k).1.look g (Ty.blank TGroup)
/-- Number of members of group `g`. -/
def nMR (k g : ℕ) : ℕ := (grpR k g).1
/-- Member code `l` of group `g`. -/
def cR (k g l : ℕ) : ℕ := (grpR k g).2.2.look l 0
/-- The stored charts of label code `c`. -/
def labR (k c : ℕ) : LabelE.T := (labelCharts k).look c (Ty.blank LabelE)

/-- The charged destination charts of group `g`, query `j`. -/
def rowMR (k g j : ℕ) : Tape (Tape (ℕ × ℕ)) :=
  Tape.tab (nMR k g) fun l => (labR k (cR k g l)).1.look j (Tape.empty _)

/-- The charged source descriptors of group `g`, query `j`. -/
def memR (k g j : ℕ) : (a ChargedRectangleSourceRAM.Descriptor).T :=
  Tape.tab (nMR k g) fun l => (cR k g l, (labR k (cR k g l)).2.look j (Tape.empty _))

/-- The active flags of query `j`. -/
def flagsR (k j : ℕ) : Tape ℕ := (charged k).2.1.look j (Tape.empty _)

/-- The charged rectangle plan of group `g` (all queries). -/
def chPlanR (k g : ℕ) : ChargedRectangleBoundaryRAM.Plan.T :=
  ChargedRectangleBoundaryRAM.plan (nMR k g) 1 (V k) (grpR k g).2.1
    (Tape.tab (m k) fun j => rowMR k g j)
    (Tape.tab (m k) fun j => ((flagsR k j, f k * (2 * (m k + a k))), (ranks k).look j (Tape.empty _),
      memR k g j))

/-- The charged prepared plan. -/
def chPrepR (k : ℕ) : PreparedGradeBoundaryRAM.Plan.T :=
  ((1, V k), ((ranks k).look (m k) (Tape.empty _), (charged k).2.2,
    Tape.tab (nG k) fun g => (0, chPlanR k g, Ty.blank FreeRectangleBoundaryRAM.Plan)))

/-- The boundary plan at `(0, 0)`. -/
def boundaryR (k : ℕ) : Multiscale.BoundaryRAM.Plan.T :=
  (((chirpR k, ingR k), (freePrepR k, (egR k, chirpR k))), chPrepR k)

/-- The edge mix plan of query `j` and key `e`. -/
def mixR (k j e : ℕ) : FreeRectangleBoundaryRAM.MixPlan.T :=
  (((ell k e, V k), 1), (spectra k).look e (Tape.empty _),
    Tape.tab 1 fun _ => (Edge.oneRank, ((freeRoutes k).look e (Ty.blank RoutesE)).1.look j (Tape.empty _),
      ((freeRoutes k).look e (Ty.blank RoutesE)).2.look j (Tape.empty _)))

/-- The one-query charged plan of group `g`, query `j`. -/
def chPlan1R (k g j : ℕ) : ChargedRectangleBoundaryRAM.Plan.T :=
  ChargedRectangleBoundaryRAM.plan (nMR k g) 1 (V k) (grpR k g).2.1
    (Tape.tab 1 fun _ => rowMR k g j)
    (Tape.tab 1 fun _ => ((flagsR k j, f k * (2 * (m k + a k))), Edge.oneRank, memR k g j))

/-- The one-query charged prepared plan of query `j`. -/
def chPrep1R (k j : ℕ) : PreparedGradeBoundaryRAM.Plan.T :=
  ((1, V k), (Tape.tab 0 (fun _ => 0), (charged k).2.2,
    Tape.tab (nG k) fun g => (0, chPlan1R k g j, Ty.blank FreeRectangleBoundaryRAM.Plan)))

/-- The edge plan. -/
def edgeR (k : ℕ) : Edge.Plan.T :=
  (boundaryR k, (Tape.tab (m k) fun j => Tape.tab (nK k) fun e => mixR k j e,
    Tape.tab (m k) fun j => chPrep1R k j))

/-- The bank plan. -/
def QR (k : ℕ) : CPlan.T :=
  ((edgeR k, events k), ((e k, (grades k).2), ((grades k).1, (vtapes k).2)))

/-- The preparation. -/
def targetR (k : ℕ) : Prep.T := ((tail k, ((W k, slots k), 2 ^ low k, slots k)), QR k)

/-! ## Reads of the stored tables -/

theorem look_tab' {α : Type} (n : ℕ) (g : ℕ → α) (i : ℕ) (z : α) (h : i < n) :
    (Tape.tab n g).look i z = g i := by rw [Tape.look_tab, if_pos h]

theorem ing_look (k i : ℕ) (hi : i < (Sh k).d) :
    (trees k).1.1.look i (Tape.empty _) = (Sh k).ingressLevel (Bk k) (m k) i :=
  look_tab' _ _ _ _ hi

theorem eg_look (k i : ℕ) (hi : i < (Sh k).d) :
    (trees k).1.2.1.look i (Tape.empty _) = (Sh k).egressLevel (Bk k) (m k) ((Sh k).d - 1 - i) :=
  look_tab' _ _ _ _ hi

theorem fold_look (k i : ℕ) (hi : i < (Sh k).d) :
    (trees k).1.2.2.look i (Tape.empty _) = (Sh k).egressFold (Bk k) ((Sh k).d - 1 - i) :=
  look_tab' _ _ _ _ hi

theorem leaf_look (k e l : ℕ) (he : e < nK k) (hl : l < 2 ^ ell k e) :
    ((trees k).2.1.look e (Tape.empty _)).look l 0 = (Sh k).leafIndex (Bk k) (key k e) (srcLoc k e l) := by
  show ((Tape.tab (nK k) fun e => Tape.tab (2 ^ ell k e) fun l =>
    (Sh k).leafIndex (Bk k) (key k e) (srcLoc k e l)).look e _).look l 0 = _
  rw [look_tab' _ _ _ _ he, look_tab' _ _ _ _ hl]

theorem ends_look (k e : ℕ) (he : e < nK k) :
    (freeEnds k).look e (Ty.blank EndsE) =
      (Tape.tab (2 ^ ell k e) fun l => ((Sh k).chartOf (m k) (f k) (srcE k e l)).tape,
       Tape.tab (2 ^ ell k e) fun l => ((Sh k).chartOf (m k) (f k) (dstE k e l)).tape) :=
  look_tab' _ _ _ _ he

theorem routes_look (k e : ℕ) (he : e < nK k) :
    (freeRoutes k).look e (Ty.blank RoutesE) =
      (Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l =>
          if h : j < m k then ((Sh k).srcRouteOf (m k) (f k) (srcE k e l) ⟨j, h⟩).tape else Tape.empty _,
       Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l =>
          if h : j < m k then ((Sh k).dstRouteOf (m k) (f k) (dstE k e l) ⟨j, h⟩).tape else Tape.empty _) :=
  look_tab' _ _ _ _ he

theorem spectra_look (k e : ℕ) (he : e < nK k) :
    (spectra k).look e (Tape.empty _) = Edge.spectrum (Bk k) (key k e) :=
  look_tab' _ _ _ _ he

theorem ranks_look (k j : ℕ) (hj : j ≤ m k) :
    (ranks k).look j (Tape.empty _) = Shape.rankTape (t k) j 0 0 :=
  look_tab' _ _ _ _ (Nat.lt_succ_of_le hj)

theorem grp_look (k g : ℕ) (hg : g < nG k) :
    grpR k g = ((members k g).length,
      ((Multiscale.ChargedMask.coeff (Sh k).r (Sh k).p₀ (group k g).1 : ℚ) : ℂ) /
        (2 : ℂ) ^ ((a k + 1) * f k),
      ofList 0 ((members k g).map (Sh k).labelCode)) :=
  look_tab' _ _ _ _ hg

theorem flags_look (k j : ℕ) (hj : j < m k) :
    flagsR k j = Shape.activeFlags (S := Sh k) ⟨j, hj⟩ := by
  unfold flagsR
  show (Tape.tab (m k) (fun j => if h : j < m k then Shape.activeFlags (S := Sh k) ⟨j, h⟩
    else Tape.empty _)).look j _ = _
  rw [look_tab' _ _ _ _ hj, dif_pos hj]

theorem lab_look (k c : ℕ) (hc : c < W k) :
    labR k c =
      (Tape.tab (m k) fun j => if h : j < m k then
          (Shape.dstChart (f := f k) (hL k) ((Sh k).labelOf c) ⟨j, h⟩).tape else Tape.empty _,
       Tape.tab (m k) fun j => if h : j < m k then
          ((Sh k).srcChartInv (m k) (f k) (hL k) ((Sh k).labelOf c) ⟨j, h⟩).tape else Tape.empty _) :=
  look_tab' _ _ _ _ hc

/-- The member of index `l`, as the plan reads it. -/
def memb (k g l : ℕ) : (Sh k).Label := (members k g).getD l ((Sh k).labelOf 0)

theorem nM_eq (k g : ℕ) (hg : g < nG k) : nMR k g = (members k g).length := by
  unfold nMR; rw [grp_look k g hg]

theorem cR_eq (k g l : ℕ) (hg : g < nG k) (hl : l < (members k g).length) :
    cR k g l = (Sh k).labelCode (memb k g l) := by
  unfold cR; rw [grp_look k g hg]
  show (ofList 0 ((members k g).map (Sh k).labelCode)).look l 0 = _
  rw [Multiscale.PlanCanList.ofList_look, List.getD_eq_getElem _ _ (by simpa using hl),
    List.getElem_map, memb, List.getD_eq_getElem _ _ hl]

theorem cR_lt (k g l : ℕ) (hg : g < nG k) (hl : l < (members k g).length) : cR k g l < W k := by
  rw [cR_eq k g l hg hl]; exact (Sh k).labelCode_lt _

theorem lab_memb (k g l : ℕ) (hg : g < nG k) (hl : l < (members k g).length) :
    labR k (cR k g l) =
      (Tape.tab (m k) fun j => if h : j < m k then
          (Shape.dstChart (f := f k) (hL k) (memb k g l) ⟨j, h⟩).tape else Tape.empty _,
       Tape.tab (m k) fun j => if h : j < m k then
          ((Sh k).srcChartInv (m k) (f k) (hL k) (memb k g l) ⟨j, h⟩).tape else Tape.empty _) := by
  rw [lab_look k _ (cR_lt k g l hg hl), cR_eq k g l hg hl, (Sh k).labelOf_labelCode]

theorem rowM_look (k g j l : ℕ) (hg : g < nG k) (hl : l < (members k g).length) (hj : j < m k) :
    (labR k (cR k g l)).1.look j (Tape.empty _) =
      (Shape.dstChart (f := f k) (hL k) (memb k g l) ⟨j, hj⟩).tape := by
  rw [lab_memb k g l hg hl]; dsimp only; rw [look_tab' _ _ _ _ hj, dif_pos hj]

theorem mem_look (k g j l : ℕ) (hg : g < nG k) (hl : l < (members k g).length) (hj : j < m k) :
    (labR k (cR k g l)).2.look j (Tape.empty _) =
      ((Sh k).srcChartInv (m k) (f k) (hL k) (memb k g l) ⟨j, hj⟩).tape := by
  rw [lab_memb k g l hg hl]; dsimp only; rw [look_tab' _ _ _ _ hj, dif_pos hj]

/-! ## The pieces -/

theorem chirpR_eq (k : ℕ) : chirpR k = (Sh k).chirpPhase (m k) (f k) ((2 * t k).choose 0) := by
  rw [Nat.choose_zero_right]; rfl

theorem ingR_eq (k : ℕ) :
    ingR k = Tape.tab (Sh k).d fun i => ((f k, (2 * t k).choose 0), (Sh k).ingressLevel (Bk k) (m k) i) := by
  rw [Nat.choose_zero_right]
  exact tab_congr fun i hi => by rw [ing_look k i hi]

theorem egR_eq (k : ℕ) :
    egR k = Tape.tab (Sh k).d fun i =>
      (((f k, (2 * t k).choose 0), (Sh k).egressLevel (Bk k) (m k) ((Sh k).d - 1 - i)),
        (((2 * t k).choose 0, V k), (Sh k).egressFold (Bk k) ((Sh k).d - 1 - i))) := by
  rw [Nat.choose_zero_right]
  exact tab_congr fun i hi => by rw [eg_look k i hi, fold_look k i hi]

theorem srcR_eq (k e : ℕ) (he : e < nK k) :
    srcR k e = Tape.tab (2 ^ ell k e) fun l =>
      ((Sh k).leafIndex (Bk k) (key k e) ((Sh k).srcLabel (Bk k) (key k e) (Shape.unpackLocal (ell k e) l)),
        ((Sh k).chartOf (m k) (f k) (srcE k e l)).tape) := by
  unfold srcR
  refine tab_congr fun l hl => ?_
  rw [leaf_look k e l he hl, ends_look k e he]; dsimp only; rw [look_tab' _ _ _ _ hl]; rfl

theorem dstR_eq (k e : ℕ) (he : e < nK k) :
    dstR k e = Tape.tab (2 ^ ell k e) fun l => (0, ((Sh k).chartOf (m k) (f k) (dstE k e l)).tape) := by
  unfold dstR
  refine tab_congr fun l hl => ?_
  rw [ends_look k e he]; dsimp only; rw [look_tab' _ _ _ _ hl]

theorem queriesR_eq (k e : ℕ) (he : e < nK k) :
    queriesR k e = FreePreparedPlanRAM.queries (m k) (Tape.tab (m k) fun j => Shape.rankTape (t k) j 0 0)
      (Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l =>
          if h : j < m k then ((Sh k).srcRouteOf (m k) (f k) (srcE k e l) ⟨j, h⟩).tape else Tape.empty _)
      (Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l =>
          if h : j < m k then ((Sh k).dstRouteOf (m k) (f k) (dstE k e l) ⟨j, h⟩).tape else Tape.empty _) := by
  unfold queriesR
  rw [routes_look k e he]
  congr 1
  exact tab_congr fun j hj => ranks_look k j hj.le

theorem freePlanR_eq (k e : ℕ) (he : e < nK k) :
    freePlanR k e = (Sh k).freePlan (Bk k) (m k) (f k) (t k) 0 0 (key k e) := by
  unfold freePlanR
  rw [srcR_eq k e he, dstR_eq k e he, spectra_look k e he, queriesR_eq k e he]
  simp only [Shape.freePlan, Nat.choose_zero_right]
  rfl

theorem freePrepR_eq (k : ℕ) :
    freePrepR k = (Sh k).freePrepared (Bk k) (m k) (f k) (t k) 0 0 := by
  unfold freePrepR Shape.freePrepared
  rw [Nat.choose_zero_right]
  congr 1; congr 1; congr 1
  exact tab_congr fun e he => by rw [freePlanR_eq k e he]; rfl

theorem rowM_eq (k g j : ℕ) (hg : g < nG k) (hj : j < m k) :
    rowMR k g j = Tape.tab (members k g).length fun l =>
      (Shape.dstChart (f := f k) (hL k) (memb k g l) ⟨j, hj⟩).tape := by
  unfold rowMR; rw [nM_eq k g hg]
  exact tab_congr fun l hl => rowM_look k g j l hg hl hj

theorem memR_eq (k g j : ℕ) (hg : g < nG k) (hj : j < m k) :
    memR k g j = Tape.tab (members k g).length fun l =>
      ((Sh k).labelCode (memb k g l), ((Sh k).srcChartInv (m k) (f k) (hL k) (memb k g l) ⟨j, hj⟩).tape) := by
  unfold memR; rw [nM_eq k g hg]
  exact tab_congr fun l hl => by rw [cR_eq k g l hg hl, ← mem_look k g j l hg hl hj, cR_eq k g l hg hl]

theorem chPlanR_eq (k g : ℕ) (hg : g < nG k) :
    chPlanR k g = (Sh k).chargedPlan (m k) (f k) (t k) 0 0 (hL k) (group k g) := by
  have hM : (Tape.tab (m k) fun j => rowMR k g j) = Tape.tab (m k) fun j =>
      Tape.tab (members k g).length fun l => if h : j < m k then
        (Shape.dstChart (f := f k) (hL k) (memb k g l) ⟨j, h⟩).tape else Tape.empty _ :=
    tab_congr fun j hj => by
      rw [rowM_eq k g j hg hj]
      exact tab_congr fun l _ => by rw [dif_pos hj]
  have hQ : (Tape.tab (m k) fun j => ((flagsR k j, f k * (2 * (m k + a k))),
      (ranks k).look j (Tape.empty _), memR k g j)) = Tape.tab (m k) fun j =>
      (((if h : j < m k then Shape.activeFlags (S := Sh k) ⟨j, h⟩ else Tape.empty _),
          f k * (2 * (m k + a k))),
        Shape.rankTape (t k) j 0 0,
        Tape.tab (members k g).length fun l =>
          ((Sh k).labelCode (memb k g l),
            if h : j < m k then ((Sh k).srcChartInv (m k) (f k) (hL k) (memb k g l) ⟨j, h⟩).tape
            else Tape.empty _)) :=
    tab_congr fun j hj => by
      rw [flags_look k j hj, ranks_look k j hj.le, memR_eq k g j hg hj, dif_pos hj]
      exact congrArg _ (congrArg _ (tab_congr fun l _ => by rw [dif_pos hj]))
  unfold chPlanR Shape.chargedPlan
  rw [hM, hQ, nM_eq k g hg, grp_look k g hg, Nat.choose_zero_right]
  dsimp only
  rfl

theorem chPrepR_eq (k : ℕ) :
    chPrepR k = (Sh k).chargedPrepared (m k) (f k) (t k) 0 0 (hL k) := by
  unfold chPrepR Shape.chargedPrepared
  rw [Nat.choose_zero_right, ranks_look k (m k) le_rfl]
  congr 1; congr 1; congr 1
  exact tab_congr fun g hg => by rw [chPlanR_eq k g hg]; rfl

theorem boundaryR_eq (k : ℕ) :
    boundaryR k = (Sh k).boundaryPlan (Bk k) (m k) (f k) (t k) 0 0 (hL k) := by
  unfold boundaryR Shape.boundaryPlan
  rw [chirpR_eq, ingR_eq, egR_eq, freePrepR_eq, chPrepR_eq]
  rfl

theorem mixR_eq (k j e : ℕ) (hj : j < m k) (he : e < nK k) :
    mixR k j e = Edge.mixPlan (Bk k) (m k) (f k) (t k) (key k e) ⟨j, hj⟩ := by
  have h1 : ((freeRoutes k).look e (Ty.blank RoutesE)).1.look j (Tape.empty _) =
      Edge.srcRoutes (Bk k) (m k) (f k) (key k e) ⟨j, hj⟩ := by
    rw [routes_look k e he]; dsimp only; rw [look_tab' _ _ _ _ hj]
    exact tab_congr fun l _ => dif_pos hj
  have h2 : ((freeRoutes k).look e (Ty.blank RoutesE)).2.look j (Tape.empty _) =
      Edge.dstRoutes (Bk k) (m k) (f k) (key k e) ⟨j, hj⟩ := by
    rw [routes_look k e he]; dsimp only; rw [look_tab' _ _ _ _ hj]
    exact tab_congr fun l _ => dif_pos hj
  unfold mixR Edge.mixPlan Edge.edgeQueries
  rw [spectra_look k e he, h1, h2, Nat.choose_zero_right]
  rfl

theorem chPlan1R_eq (k g j : ℕ) (hg : g < nG k) (hj : j < m k) :
    chPlan1R k g j = Edge.chargedPlan1 (m k) (f k) (t k) (hL k) (group k g) ⟨j, hj⟩ := by
  unfold chPlan1R Edge.chargedPlan1 Edge.cq1
  rw [nM_eq k g hg, grp_look k g hg, Nat.choose_zero_right, rowM_eq k g j hg hj, memR_eq k g j hg hj,
    flags_look k j hj]
  dsimp only
  rfl

theorem chPrep1R_eq (k j : ℕ) (hj : j < m k) :
    chPrep1R k j = Edge.chargedPrepared1 (m k) (f k) (t k) (hL k) ⟨j, hj⟩ := by
  unfold chPrep1R Edge.chargedPrepared1
  rw [Nat.choose_zero_right]
  congr 1; congr 1; congr 1
  exact tab_congr fun g hg => by rw [chPlan1R_eq k g j hg hj]; rfl

theorem edgeR_eq (k : ℕ) : edgeR k = Edge.plan (banks k) (m k) (f k) (t k) (hL k) := by
  have hA : (Tape.tab (m k) fun j => Tape.tab (nK k) fun e => mixR k j e) =
      Tape.tab (m k) fun j => Tape.tab (Edge.nKeys (banks k)) fun e =>
        if hj : j < m k then Edge.mixPlan (banks k) (m k) (f k) (t k) (Edge.keyAt (banks k) e) ⟨j, hj⟩
        else FreeRectangleBoundaryRAM.MixPlan.blank :=
    tab_congr fun j hj => tab_congr fun e he => by rw [dif_pos hj, mixR_eq k j e hj he]; rfl
  have hB : (Tape.tab (m k) fun j => chPrep1R k j) =
      Tape.tab (m k) fun j =>
        if hj : j < m k then Edge.chargedPrepared1 (m k) (f k) (t k) (hL k) ⟨j, hj⟩
        else PreparedGradeBoundaryRAM.Plan.blank :=
    tab_congr fun j hj => by rw [dif_pos hj, chPrep1R_eq k j hj]
  unfold edgeR Edge.plan
  rw [boundaryR_eq, hA, hB]

/-- **The preparation is assembled from the pool.** -/
theorem targetR_eq (k : ℕ) : targetR k = target k := by
  unfold targetR QR target TopLevel.preparationAt GenericStepRAM.preparation
    AdaptiveDFT.FlatMiddleSchedulerRAM.dims Q
  rw [edgeR_eq]
  rfl

end
end Cube.PlanAssemble


