-- Prove2me | Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
-- name    : DSubmissionCubePlannerSpec
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:55:17.820953+00:00
-- url     : https://prove2.me/theorems/fcb12428-ea8f-5a28-984c-4cddface6c3d
-- title:
--   D module Submission.Cube.PlannerSpec
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_86.hex_e5.Def_DSubmissionCubeEdgePlan2
import Definitions.hex_b5.hex_99.Def_DSubmissionCubePlanEvents
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_ab.hex_3e.Def_DSubmissionCubePolicy
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_52.hex_97.Def_DSubmissionMultiscaleBank
import Definitions.hex_49.hex_c9.Def_DSubmissionMultiscaleBoundaryOK
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_b8.hex_e0.Def_DSubmissionMultiscaleSignature3
import Definitions.hex_3a.hex_fa.Def_DSubmissionMultiscaleAmbient2

set_option autoImplicit false

/-! # Planner specification of the cube: staged `Can` derivation of `preparationAt (Q k) k`

Cube analogue of `Multiscale/PlannerSpec.lean` (credit to its authors: the `Lin` layer, the
`chain` composition and the stage list are copied from there). It fixes the planner behind the
`plan`, `Q`, `prepare`, `prepareWork`, `prepareDegree`, `prepare_ok`, `prepareK`, `prepareC`
and `prepare_work_le` fields of `Cube.TopLevel.Inputs`:

* the **plan** `CPlan = ((Edge.Plan, (upTable, downTable)), ((e, parity), (P, G)))`, which is
  `Cube.BankRAM.BPlan Cube.Edge.Plan` (the layout the bank program reads; written out here so
  that this file does not import the bank files), and its value `Q k`: the edge plan
  `Edge.plan (banks k) (m k) (f k) (t k) (hL k)`, the event tables `PlanEvents.tables (m k)`,
  the gauge exponent `e k`, the parity and complement tapes on `2^m` grade rows and the gauge
  table;
* the **stage values** (Lean functions of `k` with RAM types), one **stage judgment** per stage
  (`Dry`: cost `poly(small k)`; `Lin`: cost `n k · V k + poly(small k)`), bundled in `Stages`;
* the **proved composition** `chain`, `planner_of` and the `Inputs` fields, with
  `prepareWork k = C·(planSize k + 1)`, `prepareK = 2C`, `prepareC = 0`
  (`PlanSizes.prepare_le_form`: no comparison with the bank's work is needed, since
  `planSize ≤ 2^k` eventually);
* `BankFields` and `BankFields.toInputs`: the remaining (bank) fields of `Inputs` at this plan,
  so that the planner part is plugged in once and for all.

## Stages

| bench | adds value | type | judgment | status |
|---|---|---|---|---|
| `b0` | input `k` | `w` | | |
| `b1` | `params`: the cube parameter tuple | `PlanCanParams.Out` | `Dry id` | port P0 |
| `b2` | `codes` | `TCodes` | `Dry` | port A1 |
| `b3` | `keyTab` | `TKeys` | `Dry` | port A2 |
| `b4` | `trees` | `TTrees` | `Dry` | port D2 |
| `b5` | `ranks`: `rankTape t j 0 0`, `j ≤ m` | `TRanks` | `Dry` | port C1 (reduced) |
| `b6` | `vtapes`: chirp chart, gauge table | `TVol` | `Lin 2` | port D1 |
| `b7` | `freeEnds` | `TEnds` | `Lin nEnds` | port B1 |
| `b8` | `freeRoutes` | `TRoutes` | `Lin nRoutes` | port B2 |
| `b9` | `spectra` | `TSpec` | `Dry` | port C2 |
| `b10` | `charged` | `TCharged` | `Dry` | port C3 |
| `b11` | `labelCharts` | `TLabel` | `Lin nLabel` | port C4 |
| `b12` | `events`: `PlanEvents.tables m` | `TEv` | `Dry` | **proved** (`stage_events`) |
| `b13` | `grades`: complement and parity tapes | `TGrades` | `Dry` | **proved** (`stage_grades`) |
| | `preparationAt (Q k) k` | `Prep` | `Dry` | new D3c |

`small_dom` and `planSize_le` are proved in `Cube/PlanSizes.lean`.

The stage values `codes … labelCharts` are the multiscale ones verbatim, at the cube width plan
(`Cube.WidthPlan.shape/banks/m/f/t/a/W`). The multiscale stage lemmas cannot be applied: they
are statements about `Multiscale.WidthPlan` (whose `shape k`, `m k`, `f k` are different
functions of `k`), and their proofs read the multiscale parameter tuple
`Multiscale.PlanCanParams.params` and multiscale facts (`Multiscale.Policy.L`,
`Multiscale.WidthPlan.W`, …) directly. The ports below are mechanical copies of the multiscale
stage files with `Multiscale.{WidthPlan,Policy,PlannerSpec,PlanCanParams}` replaced by the cube
modules; only the generic layers (files that never mention the width plan, e.g.
`PlanStageCodesPure/RAM`, `PlanStageEndsRAM`, `PlanStageRoutesDry/Ev/Tab`,
`PlanStageSpectraGrain`, `PlanStageLocalCodesDry/Math`, `PlanTreeFacts`, `ChartDigits`,
`PlanCanList`) are imported unchanged. -/

namespace Cube.PlannerSpec
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty OAI.PowerSaving.Binary
open Finset Filter Bench
open Cube.WidthPlan
open Cube.Policy (beta L d)
open Multiscale (Shape)
open Multiscale.PlanCanList (ofList)
open Multiscale.PlannerSpec (finTab maskCode flipCode TBank TCodes TState KeyEnc TKeys Desc Dir
  TTrees TVol TEnds TRoutes TSpec TGroup TCharged TLabel Cell can_of_prog)
noncomputable section

/-! ## The `Lin` layer (copied from `Multiscale.PlannerSpec`, cube `V` and `small`) -/

/-- Cost `n k · V k + (small k + 2)^D` for some fixed `D`. -/
def Lin (b : Bench false ℕ) (n : ℕ → ℕ) (t : Ty) (x : ℕ → T t) : Prop :=
  ∃ D : ℕ, b.Moves (fun k => n k * V k + (small k + 2) ^ D) t x

theorem Lin.mono {b : Bench false ℕ} {n n' : ℕ → ℕ} {t : Ty} {x : ℕ → T t}
    (h : Lin b n t x) (hn : ∀ k, n k ≤ n' k) : Lin b n' t x := by
  obtain ⟨D, h⟩ := h
  exact ⟨D, h.weaken (Dom.of_le fun k => by
    have := Nat.mul_le_mul_right (V k) (hn k); omega)⟩

theorem Lin.of_dry {b : Bench false ℕ} {t : Ty} {x : ℕ → T t} (h : b.Dry small t x) :
    Lin b (fun _ => 0) t x := by
  obtain ⟨D, h⟩ := h
  exact ⟨D, Can.mono h fun k => by simp⟩

theorem Lin.lift {b : Bench false ℕ} {n : ℕ → ℕ} {t s : Ty} {x : ℕ → T t}
    (h : Lin b n t x) (y : ℕ → T s) : Lin (b.extend s y) n t x := by
  obtain ⟨D, h⟩ := h
  exact ⟨D, Moves.transfer h (Instant.extend b y)⟩

/-- Composition of two stages: bind the first value, then run the second stage. -/
theorem Lin.bind {b : Bench false ℕ} {n n' : ℕ → ℕ} {t s : Ty} {x : ℕ → T t} {y : ℕ → T s}
    (h : Lin b n t x) (g : Lin (b.extend t x) n' s y) : Lin b (fun k => n k + n' k) s y := by
  obtain ⟨D, h⟩ := h
  obtain ⟨E, g⟩ := g
  have hp (k : ℕ) (j : ℕ) (hj : j ≤ D + E) : (small k + 2) ^ j ≤ (small k + 2) ^ (D + E) :=
    Nat.pow_le_pow_right (by omega) hj
  refine ⟨D + E, Bench.caseM (h.weaken (Dom.of_le fun k => ?_)) (g.weaken (Dom.of_le fun k => ?_))⟩
  · have := hp k D (by omega)
    have := Nat.mul_le_mul_right (V k) (Nat.le_add_right (n k) (n' k))
    simp only [Nat.add_mul] at this ⊢
    omega
  · have := hp k E (by omega)
    have := Nat.mul_le_mul_right (V k) (Nat.le_add_left (n' k) (n k))
    simp only [Nat.add_mul] at this ⊢
    omega

/-- A `Moves` judgment whose cost is `n·V` plus anything polynomial in `small`. -/
theorem Lin.of_moves {b : Bench false ℕ} {n W G : ℕ → ℕ} {t : Ty} {x : ℕ → T t}
    (h : b.Moves W t x) (hW : ∀ k, W k ≤ n k * V k + G k) (hG : Small small G) : Lin b n t x := by
  obtain ⟨D, hD⟩ := hG
  exact ⟨D, h.weaken (Dom.of_le fun k => (hW k).trans (Nat.add_le_add_left (hD k) _))⟩

/-! ## Stage values -/

/-- The block of position `p`, as the bounded search the RAM runs (`d k` past the end). -/
def blkN (k p : ℕ) : ℕ :=
  ((List.range (d k)).find? fun i => decide (p < Multiscale.Policy.prefixSize (L k) (d k) i)).getD (d k)

/-- Alphabet bits of position `p` (the tape entry). -/
def rN (k p : ℕ) : ℕ := Multiscale.Policy.blockBits (beta k) (blkN k p)

/-- **Stage 1 (parameters).** The cube parameter tuple, in the slots of the multiscale tuple
`PlanCanParams.params`: `(β, L, d)`, the block and position tapes, and
`(u, z, m, t, labelBits, a, W, R, reserve, slots, f, low, tail, groups, e)` of
`Cube.Policy`/`Cube.WidthPlan` (`R = slots = 2^m`, `reserve = m`). -/
def params (k : ℕ) : Multiscale.PlanCanParams.Out.T :=
  ((beta k, L k, d k),
    (Tape.tab (d k) (Multiscale.Policy.blockSize (L k) (d k)),
      Tape.tab (d k) (Multiscale.Policy.prefixSize (L k) (d k)),
      Tape.tab (d k) (Policy.bits k), Tape.tab (L k) (blkN k), Tape.tab (L k) (rN k)),
    (Policy.u k, Policy.z k, m k, t k, labelBits k, a k, W k, R k, reserve k,
      slots k, f k, low k, tail k, groups k, e k))

/-- **Stage 2 (codes).** As `Multiscale.PlannerSpec.codes`. -/
def codes (k : ℕ) : TCodes.T :=
  ((finTab (Sh k).L (Sh k).off, finTab (Sh k).L (Sh k).outOffset),
    Tape.tab (Sh k).d fun i => Tape.tab ((Sh k).size i + 1) fun s =>
      (ofList 0 (((Bk k).forms i s).map (Sh k).labelCode),
        ofList 0 (((Bk k).flips i s).map flipCode)))

/-- **Stage 3 (keys).** As `Multiscale.PlannerSpec.keyEnc`/`keyTab`. -/
def keyEnc (k : ℕ) (σ : (Sh k).Key) : KeyEnc.T :=
  ((maskCode σ.D, (Sh k).labelCode σ.common, (Sh k).ell σ),
    (ofList (0, 0, 0) ((Sh k).keyStates σ),
      (((Sh k).ptOf σ).val, ((Sh k).psOf σ).val, (Sh k).hsOf σ, (Sh k).hdOf σ),
      ((finTab ((Sh k).L - 1) fun i => ((Sh k).srcPos σ i).val,
        finTab ((Sh k).L - 1) fun i => ((Sh k).dstPos σ i).val,
        finTab (Sh k).L fun p => (Sh k).dOff σ p),
       (finTab (Sh k).L fun p => (bits ((Sh k).r p)).loc (((Bk k).keyColouring σ).form p),
        finTab (Sh k).L fun p => (((Bk k).keyColouring σ).flip p).val))))

def keyTab (k : ℕ) : TKeys.T :=
  (Tape.tab (nK k) fun e => keyEnc k (key k e), finTab ((Sh k).L - 1) fun i => ((Sh k).plainPos i).val)

/-- The red source of local label `l` of key `e`. -/
def srcLoc (k e l : ℕ) : (Sh k).Label := (Sh k).srcLabel (Bk k) (key k e) (Shape.unpackLocal (ell k e) l)
/-- The blue destination of local label `l` of key `e`. -/
def dstLoc (k e l : ℕ) : (Sh k).Label := (Sh k).dstLabel (Bk k) (key k e) (Shape.unpackLocal (ell k e) l)
def srcE (k e l : ℕ) := (Sh k).srcHalvesOf (Bk k) (key k e) (srcLoc k e l)
def dstE (k e l : ℕ) := (Sh k).dstHalvesOf (Bk k) (key k e) (dstLoc k e l)

/-- **Stage 4 (trees).** As `Multiscale.PlannerSpec.trees`. -/
def trees (k : ℕ) : TTrees.T :=
  ((Tape.tab (Sh k).d fun i => (Sh k).ingressLevel (Bk k) (m k) i,
    Tape.tab (Sh k).d fun i => (Sh k).egressLevel (Bk k) (m k) ((Sh k).d - 1 - i),
    Tape.tab (Sh k).d fun i => (Sh k).egressFold (Bk k) ((Sh k).d - 1 - i)),
   (Tape.tab (nK k) fun e => Tape.tab (2 ^ ell k e) fun l => (Sh k).leafIndex (Bk k) (key k e) (srcLoc k e l),
    (Sh k).freeDirectory (Bk k)))

/-- **Stage 5 (ranks).** Only the boundary `(0, 0)` is used by the cube: the rank tapes
`rankTape t j 0 0` for `j ≤ m` (`j = m` is the padding query of `chargedPrepared`). -/
abbrev TRanks : Ty := a (a w)

def ranks (k : ℕ) : TRanks.T := Tape.tab (m k + 1) fun j => Shape.rankTape (t k) j 0 0

/-- **Stage 6 (volume tapes).** The chirp chart and the gauge table, both of length `V`. -/
def vtapes (k : ℕ) : TVol.T :=
  (((Sh k).chirpChart (m k) (f k)).tape, AdaptiveDFT.MiddleGaugeTableRAM.table (m k + a k) (f k))

/-- **Stage 7 (endpoint charts).** As `Multiscale.PlannerSpec.freeEnds`. -/
def freeEnds (k : ℕ) : TEnds.T :=
  Tape.tab (nK k) fun e =>
    (Tape.tab (2 ^ ell k e) fun l => ((Sh k).chartOf (m k) (f k) (srcE k e l)).tape,
     Tape.tab (2 ^ ell k e) fun l => ((Sh k).chartOf (m k) (f k) (dstE k e l)).tape)

/-- **Stage 8 (route charts).** As `Multiscale.PlannerSpec.freeRoutes`. -/
def freeRoutes (k : ℕ) : TRoutes.T :=
  Tape.tab (nK k) fun e =>
    (Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l =>
        if h : j < m k then ((Sh k).srcRouteOf (m k) (f k) (srcE k e l) ⟨j, h⟩).tape else Tape.empty _,
     Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l =>
        if h : j < m k then ((Sh k).dstRouteOf (m k) (f k) (dstE k e l) ⟨j, h⟩).tape else Tape.empty _)

/-- **Stage 9 (spectra).** As `Multiscale.PlannerSpec.spectra`. -/
def spectra (k : ℕ) : TSpec.T :=
  Tape.tab (nK k) fun e => Tape.tab (2 ^ ell k e) fun l =>
    AdaptiveDFT.AdaptiveLinearCover.walsh ((Sh k).maskOf (Bk k) (key k e)) (Shape.unpackLocal (ell k e) l) /
      (2 ^ ell k e : ℂ)

/-- The charged groups, in plan order. -/
def cgroups (k : ℕ) : List (Finset (Fin (Sh k).L) × (Sh k).Label) := (Sh k).chargedGroups
def nG (k : ℕ) : ℕ := (cgroups k).length
def group (k g : ℕ) : Finset (Fin (Sh k).L) × (Sh k).Label := (cgroups k).getD g (∅, fun _ => 0)
def members (k g : ℕ) : List (Sh k).Label := (Sh k).members (group k g)

/-- **Stage 10 (charged tables).** As `Multiscale.PlannerSpec.charged`. -/
def charged (k : ℕ) : TCharged.T :=
  (Tape.tab (nG k) fun g => ((members k g).length,
      ((Multiscale.ChargedMask.coeff (Sh k).r (Sh k).p₀ (group k g).1 : ℚ) : ℂ) /
        (2 : ℂ) ^ ((a k + 1) * f k),
      ofList 0 ((members k g).map (Sh k).labelCode)),
    Tape.tab (m k) (fun j => if h : j < m k then Shape.activeFlags (S := Sh k) ⟨j, h⟩ else Tape.empty _),
    (Sh k).chargedDirectory)

/-- **Stage 11 (charged charts per label).** As `Multiscale.PlannerSpec.labelCharts`. -/
def labelCharts (k : ℕ) : TLabel.T :=
  Tape.tab (W k) fun l =>
    (Tape.tab (m k) fun j => if h : j < m k then
        (Shape.dstChart (f := f k) (hL k) ((Sh k).labelOf l) ⟨j, h⟩).tape else Tape.empty _,
     Tape.tab (m k) fun j => if h : j < m k then
        ((Sh k).srcChartInv (m k) (f k) (hL k) ((Sh k).labelOf l) ⟨j, h⟩).tape else Tape.empty _)

/-- **Stage 12 (event tables).** The up and down tables of the three passes. -/
abbrev TEv : Ty := p (a Design.Ev) (a Design.Ev)

def events (k : ℕ) : TEv.T := PlanEvents.tables (m k)

/-- The complement tape of the readout: grade row `r ↦ 2^m - 1 - r` (mask of the complement). -/
def complTape (n : ℕ) : Tape ℕ := Tape.tab (2 ^ n) fun r => 2 ^ n - 1 - r
/-- The parity tape of the row signs `G`: grade row `r ↦ popcount r mod 2`. -/
def parityTape (n : ℕ) : Tape ℕ := Tape.tab (2 ^ n) fun r => PlanEvents.pcN r n % 2

/-- **Stage 13 (grade tables).** Complement and parity tapes. -/
abbrev TGrades : Ty := p (a w) (a w)

def grades (k : ℕ) : TGrades.T := (complTape (m k), parityTape (m k))

/-! ## The plan -/

/-- The cube plan type, `Cube.BankRAM.BPlan Cube.Edge.Plan`:
`((stage plan, (up table, down table)), ((e, parity), (P, G)))`. -/
abbrev CPlan : Ty :=
  p (p Edge.Plan (p (a Design.Ev) (a Design.Ev)))
    (p (p w (a w)) (p (a w) AdaptiveDFT.MiddleGaugeReadoutRAM.Gauge))

/-- **The plan value at width `k`.** -/
def Q (k : ℕ) : CPlan.T :=
  ((Edge.plan (banks k) (m k) (f k) (t k) (hL k), PlanEvents.tables (m k)),
    ((e k, parityTape (m k)),
      (complTape (m k), AdaptiveDFT.MiddleGaugeTableRAM.table (m k + a k) (f k))))

abbrev Prep : Ty := GenericStepRAM.Preparation CPlan

/-- The planner's target. -/
def target (k : ℕ) : Prep.T := TopLevel.preparationAt (Q k) k

/-! ## Benches -/

abbrev b0 : Bench false ℕ := Multiscale.PlanCanParams.env
abbrev b1 : Bench false ℕ := b0.extend Multiscale.PlanCanParams.Out params
abbrev b2 : Bench false ℕ := b1.extend TCodes codes
abbrev b3 : Bench false ℕ := b2.extend TKeys keyTab
abbrev b4 : Bench false ℕ := b3.extend TTrees trees
abbrev b5 : Bench false ℕ := b4.extend TRanks ranks
abbrev b6 : Bench false ℕ := b5.extend TVol vtapes
abbrev b7 : Bench false ℕ := b6.extend TEnds freeEnds
abbrev b8 : Bench false ℕ := b7.extend TRoutes freeRoutes
abbrev b9 : Bench false ℕ := b8.extend TSpec spectra
abbrev b10 : Bench false ℕ := b9.extend TCharged charged
abbrev b11 : Bench false ℕ := b10.extend TLabel labelCharts
abbrev b12 : Bench false ℕ := b11.extend TEv events
abbrev b13 : Bench false ℕ := b12.extend TGrades grades

/-! ## The stage obligations -/

/-- One judgment per stage. -/
structure Stages : Prop where
  params : b0.Dry id Multiscale.PlanCanParams.Out params
  codes : b1.Dry small TCodes codes
  keys : b2.Dry small TKeys keyTab
  trees : b3.Dry small TTrees trees
  ranks : b4.Dry small TRanks ranks
  vtapes : Lin b5 (fun _ => 2) TVol vtapes
  ends : Lin b6 nEnds TEnds freeEnds
  routes : Lin b7 nRoutes TRoutes freeRoutes
  spectra : b8.Dry small TSpec spectra
  charged : b9.Dry small TCharged charged
  labels : Lin b10 nLabel TLabel labelCharts
  events : b11.Dry small TEv events
  grades : b12.Dry small TGrades grades
  assemble : b13.Dry small Prep target

/-! ## Composition (proved) -/

theorem stage_params_lin (h : b0.Dry id Multiscale.PlanCanParams.Out params) :
    Lin b0 (fun _ => 0) Multiscale.PlanCanParams.Out params := by
  obtain ⟨D, h⟩ := h
  exact ⟨D, Can.mono h fun k => by
    simp only [zero_mul, zero_add]
    exact Nat.pow_le_pow_left (by have := le_small k; simp only [id]; omega) D⟩

/-- The whole planner as one `Lin` judgment on the input bench. -/
theorem chain (H : Stages) : Lin b0 chartCount Prep target := by
  have L13 := Lin.of_dry H.assemble
  have L12 := Lin.bind (Lin.of_dry H.grades) L13
  have L11 := Lin.bind (Lin.of_dry H.events) L12
  have L10 := Lin.bind H.labels L11
  have L9 := Lin.bind (Lin.of_dry H.charged) L10
  have L8 := Lin.bind (Lin.of_dry H.spectra) L9
  have L7 := Lin.bind H.routes L8
  have L6 := Lin.bind H.ends L7
  have L5 := Lin.bind H.vtapes L6
  have L4 := Lin.bind (Lin.of_dry H.ranks) L5
  have L3 := Lin.bind (Lin.of_dry H.trees) L4
  have L2 := Lin.bind (Lin.of_dry H.keys) L3
  have L1 := Lin.bind (Lin.of_dry H.codes) L2
  have L0 := Lin.bind (stage_params_lin H.params) L1
  exact L0.mono fun k => by unfold chartCount; omega

/-- **The planner OK theorem**, from the stage obligations (with `small_dom`). -/
theorem planner_of (H : Stages) :
    ∃ (prog : Prog false w Prep) (C D : ℕ), ∀ᶠ k in atTop,
      (run prog k).OK (target k) (C * (planSize k + 1)) ((2 ^ k + 2) ^ D) := by
  obtain ⟨E, hE⟩ := chain H
  obtain ⟨prog, C, D, h⟩ := Can.unfold_bound hE
  refine ⟨prog, C, D, ?_⟩
  filter_upwards [small_dom E] with k hk
  refine (h k).mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 1)) le_rfl
  unfold planSize
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add_left hk _

/-! ## The proved stages -/

/-- Every bench above `b0` reads `b0` for free. -/
theorem i11 : b11.Instant b0 id :=
  (Instant.extend _ _).next <| (Instant.extend _ _).next <| (Instant.extend _ _).next <|
  (Instant.extend _ _).next <| (Instant.extend _ _).next <| (Instant.extend _ _).next <|
  (Instant.extend _ _).next <| (Instant.extend _ _).next <| (Instant.extend _ _).next <|
  (Instant.extend _ _).next <| Instant.extend _ _

theorem i12 : b12.Instant b0 id := (Instant.extend _ _).next i11

theorem m_le_smallExp (k : ℕ) : m k ≤ smallExp k := by unfold smallExp; omega

theorem kMeasure_small : Small small PlanEvents.kMeasure :=
  ⟨1, fun k => by
    have : 2 ^ Policy.m k ≤ 2 ^ smallExp k := Nat.pow_le_pow_right (by norm_num) (m_le_smallExp k)
    unfold PlanEvents.kMeasure small; simp only [pow_one]; omega⟩

/-- **Stage 12** (from `PlanEvents.tables_dry_k`). -/
theorem stage_events : b11.Dry small TEv events :=
  PolyCan.weaken (PlanEvents.tables_dry_k.transfer i11) (Small.self _) kMeasure_small

/-- The grade tables on the input bench (`PlanEvents.Dim`, `pcG`). -/
theorem grades_dry_k : b0.Dry PlanEvents.kMeasure TGrades fun k =>
    (complTape (Policy.m k), parityTape (Policy.m k)) := by
  have h := PlanEvents.kBench_dim
  have hP := h.pow
  have hPs := h.sS
  have T1 := arrayG (t := w) hP hPs (fun k r => 2 ^ Policy.m k - 1 - r)
    (Multiscale.PlanCanParams.grain_sub
      (Multiscale.PlanCanParams.grain_sub (Multiscale.PlanCanParams.grain_lift hP) (Grain.wc 1))
      (chopG hP)).dry
  have T2 := arrayG (t := w) hP hPs (fun k r => PlanEvents.pcN r (Policy.m k) % 2)
    ((PlanEvents.pcG (h.scan _) (chopG hP) (h.scan _).grain (fun _ => le_rfl)).residue
      (Grain.wc 2)).dry
  exact T1.pair T2

/-- **Stage 13.** -/
theorem stage_grades : b12.Dry small TGrades grades :=
  PolyCan.weaken (grades_dry_k.transfer i12) (Small.self _) kMeasure_small

/-! ## The readout facts of the grade tables (consumed by the bank side, `BankSem.PlanOK`) -/

theorem complTape_len (n : ℕ) : (complTape n).len = 2 ^ n := by simp [complTape]

theorem mask_add_compl (n : ℕ) (S : Finset (Fin n)) :
    Schedule.mask n S + Schedule.mask n Sᶜ = 2 ^ n - 1 := by
  unfold Schedule.mask
  rw [Finset.sum_add_sum_compl, Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n]
  have h := Nat.geomSum_eq (le_refl 2) n
  simpa using h

theorem complTape_look (n : ℕ) (S : Finset (Fin n)) :
    (complTape n).look (Schedule.mask n S) 0 = Schedule.mask n Sᶜ := by
  have hS := PlanEvents.mask_lt S
  have h := mask_add_compl n S
  simp only [complTape, Tape.look_tab, hS, ite_true]
  omega

theorem parityTape_look (n : ℕ) (S : Finset (Fin n)) :
    (parityTape n).look (Schedule.mask n S) 0 = 0 ↔ Even S.card := by
  have hS := PlanEvents.mask_lt S
  simp only [parityTape, Tape.look_tab, hS, ite_true]
  rw [PlanEvents.pcN_mask S le_rfl, Finset.filter_true_of_mem (fun q _ => q.isLt),
    Nat.even_iff]

/-! ## The work items

Statements removed: the work items `stage_params` … `stage_assemble`, their bundle `stages`, and
the `Inputs` fields built from it (`prepare`, `prepareConst₀`, `prepareDegree`, `prepareWork`,
`prepare_ok`, `prepareK`, `prepareC`, `prepare_work_le`). The stages are proved in the
`Cube.PlanStage*` files and `Cube.PlanAssemble.stage_assemble'`, bundled as
`Cube.Final.stages_of`; the `Inputs` fields are `Cube.Final.toInputs` in
`Submission/Cube/Final.lean`. -/

open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort) in
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth) in
open AdaptiveDFT.PreparedRectangleInvoice (price) in
open AdaptiveDFT.MiddleGradeInjectionRAM (Data) in
/-- The bank fields of `Cube.TopLevel.Inputs` at the plan `CPlan`, `Q`. -/
structure BankFields where
  bank : GenericBatchRAM.BankProgram CPlan
  bankOrd : ℕ → ℕ
  bankCalls : ℕ → List ℕ
  bankDegree : ℕ
  bank_ok : ∀ᶠ k : ℕ in atTop, ∀ (h : Handler ChildPort) (p : ℕ → ℕ) (cap : ℕ),
    (2 ^ k + 2) ^ bankDegree ≤ cap → (∀ u ∈ bankCalls k, AtWidth h u (p u) cap) →
    ∀ v : Binary.Bits k → ℂ, ∀ b < groups k, ∃ Y : Data,
      TopLevel.BankWalsh k ((Binary.bits k).tape v) b Y ∧
      (bank.run h (Q k, TopLevel.packedAt k ((Binary.bits k).tape v) b)).OK Y
        (bankOrd k + price p (bankCalls k)) cap
  widthConst : ℕ
  width_le : ∀ᶠ k : ℕ in atTop, ∀ u ∈ bankCalls k, u ≤ widthConst * Policy.Q k * f k
  weightConst : ℕ
  weight_le : ∀ᶠ k : ℕ in atTop,
    (groups k : ℝ) * ((bankCalls k).map fun u =>
        AdaptiveDFT.AdaptiveRootFreeDriver.scale u / AdaptiveDFT.AdaptiveRootFreeDriver.scale k).sum ≤
      ((Policy.poly k : ℕ) : ℝ) ^ (weightConst * (Policy.d k + 1)) * (2 : ℝ) ^ Policy.beta k
  bankK : ℕ
  bankC : ℕ
  bank_work_le : ∀ᶠ k : ℕ in atTop,
    ((groups k * bankOrd k : ℕ) : ℝ) ≤ TopLevel.ordinaryForm bankK bankC k

/-! Statement removed (`BankFields.toInputs`); proved form: `Cube.Final.toInputs` in
`Submission/Cube/Final.lean`. -/

end
end Cube.PlannerSpec


