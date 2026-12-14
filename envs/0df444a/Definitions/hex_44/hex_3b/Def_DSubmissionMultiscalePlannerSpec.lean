-- Prove2me | Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
-- name    : DSubmissionMultiscalePlannerSpec
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:54:22.293892+00:00
-- url     : https://prove2.me/theorems/443b4aaf-2aa1-5efe-bb9e-897919bc1502
-- title:
--   D module Submission.Multiscale.PlannerSpec
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_89.hex_54.Def_DSubmissionMultiscaleTopLevel
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_52.hex_b0.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeDriver
import Definitions.hex_10.hex_6f.Def_DSubmissionAdaptiveNativeLinearMiddleOptimalEnvelope3
import Definitions.hex_11.hex_50.Def_DSubmissionAdaptiveNativeFlatMiddleSchedulerRAM
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_9d.hex_92.Def_DSubmissionMultiscaleWidthPlan
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit false

/-! # Planner specification: staged `Can` derivation of `preparationAt`

This file fixes the architecture of the multiscale planner RAM, the program behind the
`prepare`, `prepareWork`, `prepareDegree`, `prepare_ok` and `prepare_work_le` fields of
`Multiscale.TopLevel.Inputs`. It contains

* the **stage values**: Lean functions of the width `k` with RAM types (`stage_*` below);
* one **stage lemma** per stage (proved in the `PlanStage*` files), each a `Dry` judgment
  (cost `poly(small k)`) or a `Lin` judgment (cost `n k · V k + poly(small k)`, for the
  stages that output `n k` chart tapes of length `V k`);
* two **counting lemmas** (proved in `PlanCounting`): `small_dom` (`poly(small) ≤ V` eventually)
  and `plan_le_bank` (`planSize ≤ c · bankOrd` eventually);
* the **proved composition**: `planner_of : Stages → ∃ prog C D, ∀ᶠ k, (run prog k).OK
  (preparationAt k) (C·(planSize k+1)) ((2^k+2)^D)`, and `work_of_bank`, which turns
  `TopLevel.Inputs.bank_work_le` into `prepare_work_le` for `prepareWork k = C·(planSize k+1)`.
  `planner_fields` packages both.

## Architecture
Index `k : ℕ`, word bound `2^k`, input `k` (bench `PlanCanParams.env`). The bench grows by
one `Bench.extend` per stage, so stage `i` may read every earlier stage value for free
(`envNow` and `Moves.fst/snd`), and `Lin.bind` (a `Bench.caseM`) composes stages:

| bench | adds value | type | judgment | count |
|---|---|---|---|---|
| `b0` | input `k` | `w` | | |
| `b1` | `PlanCanParams.params` | `Out` | `Dry` (done: `PlanCanParams.dry`) | 0 |
| `b2` | `codes`: offsets, out offsets, banks as codes | `TCodes` | `Dry` | 0 |
| `b3` | `keyTab`: encoded keys, plain order | `TKeys` | `Dry` | 0 |
| `b4` | `trees`: tree levels/folds, leaf indices, free directory | `TTrees` | `Dry` | 0 |
| `b5` | `ranks`: all rank tapes, complement tape | `TRanks` | `Dry` | 0 |
| `b6` | `vtapes`: chirp chart, gauge table | `TVol` | `Lin` | `2` |
| `b7` | `freeEnds`: endpoint charts per key and local label | `TEnds` | `Lin` | `nEnds` |
| `b8` | `freeRoutes`: route charts per key, query, local label | `TRoutes` | `Lin` | `nRoutes` |
| `b9` | `spectra`: Walsh spectra of the key masks | `TSpec` | `Dry` | 0 |
| `b10` | `charged`: groups, flags, charged directory | `TCharged` | `Dry` | 0 |
| `b11` | `labelCharts`: charged charts per label and query | `TLabel` | `Lin` | `nLabel` |
| | `preparationAt` (assembly) | `Preparation Plan` | `Dry` | 0 |

Every chart tape is computed exactly once. The `(t+1)²` boundary plans of the assembly
only *reference* the shared tapes (`Can.look`, `O(1)` each), so the assembly is small.
Charged charts depend only on the member label and the query, so they are tabulated per
label (`labelCharts`, `2·m·W` tapes) and not per group.

The stage values are the Lean subterms of `boundaryPlan` themselves (or explicit numeric
encodings of plan objects for the tables `codes`, `keyTab`), so no separate decode lemma
is needed between stages; the read-back facts that several items use are stated here
(`maskCode_wbit`, proved in `PlanStageKeysPure`).

`small k = 2^(2(m+a) + 2·labelBits + 2L + 2t) + k` dominates every table size
(labels `W`, columns `2^{2H}`, keys `≤ W²`, local labels `2^ell ≤ W`, groups `≤ 2^L·W`,
bank candidates `≤ W·4^L`, grades `2^{2t}`, the parameter search `poly(k)`), and it is
`2^{O(k^{1/3})}` while `V k = 2^{f·2(m+a)} ≥ 2^{k - O(k^{1/3})}` (research note §1.2).
`planSize k = (chartCount k + 1) · V k` with `chartCount = 2 + nEnds + nRoutes + nLabel`.

## Proved helpers
`Lin.mono`, `Lin.of_dry`, `Lin.lift`, `Lin.bind`, `Lin.of_moves` (any `Moves` whose cost is
`≤ n·V + G` with `Small small G`), `can_of_prog` (a closed `Prog` with an `OK` bound and a
`Small` peak is a `Can`). Reading earlier values: `envNow bᵢ` then `Moves.fst`/`Moves.snd`;
e.g. on `b5` the parameter tuple is `Moves.snd (Moves.fst (Moves.fst (Moves.fst (Moves.fst
(envNow b5)))))` and `m` is its `.2.2.2.2.1` (`PlanCanParams.params_m`). This plumbing and
`can_of_prog` were checked on the gauge half of D1 (`MiddleGaugeTableRAM.compile_ok` piped
after `(m+a, f)`), see `scratch_ps/GaugeCheck.lean`.

## Work items (each in its own new file, importing only this file and its own helpers)
To fill item X: create the target file, `import Submission.Multiscale.PlannerSpec`, prove
the statement under a new name (e.g. `PlanStageCodes.stage_codes`), and never edit this
file; the final `Submission/Multiscale/PlannerAssembly.lean` imports all target files and
applies `planner_fields` to `⟨…⟩ : Stages`. Stage lemmas proved on a smaller bench lift
with `Lin.lift` / `Moves.transfer h (Instant.extend _ _)`. Costs: `Dry` means any fixed
polynomial of `small k`; quadratic list algorithms are fine (note §1.2, §3).

**Agent A (labels, banks, keys).**
* A1 `stage_codes` → `Submission/Multiscale/PlanStageCodes.lean` (3–5 d).
  Offsets/out offsets: prefix-sum loops over `r` (from `params`). Banks: transcribe
  `BanksGreedy.greedyBanks` (`Cover.greedy` over `Enum.allPi` candidates) as a loop whose
  state is the list of chosen codes; candidates and items are product ranges of letter
  codes (`PlanCanList.filter_dry`), `formCovers`/`flipCovers` are parity sums of codes.
  Main risk: matching `Cover.greedy`'s tie-breaking exactly (prove `ofList` of the RAM
  state = `ofList` of the Lean list by induction on the fuel).
* A2 `stage_keys` + `maskCode_wbit` → `PlanStageKeys.lean` (3–4 d).
  `freePairs` is a filter of `range (W·W)` (`flatMap_filter_map_range`), `sig` via
  `firstForm/firstFlip` searches (`find_dry`), `keyList` = `dedup` = filter by "no later
  equal" (`dedup_eq_filter_range`, `O(W⁴)` is fine), compare keys by their encodings
  (injective encoding lemma needed). Per-key fields: `ptOf/psOf` searches, `srcPos/dstPos/
  plainPos` filtered `finRange`s, `dOff` sums, `keyStates`, colouring codes.

**Agent B (free charts; ChartDigits + `PlannerPoC.lift_moves`).**
* B1 `stage_ends` → `PlanStageEnds.lean` (4–6 d). Per key `e` and local label `l`: decide
  red source / blue destination (`PlanFits.src_fits_exists` etc. and their converses, to
  prove: "fits exist ↔ the colour condition"; needs `∀ p ∈ D, ∃ blue/red letter`, from
  nonzero forms), then the column table `endTab … (srcMat/dstMat/plainMat …)`,
  `idTab` when absent (`ChartDigits.chartOf_*_tape`, `chartOf_*_none`), lifted by
  `lift_moves` (`O(V + f)`). Column tables cost `2^{2H}·poly(H)`, i.e. `poly(small)`.
* B2 `stage_routes` → `PlanStageRoutes.lean` (3–4 d). Same skeleton per query `j < m`:
  `ChartDigits.srcRouteOf_src_tape`, `dstRouteOf_dst_tape`, `*_plain_tape`, `*_none`, with
  `vl` the letter codes of `srcLabel σ (unpackLocal ell l)` / `dstLabel σ (unpackLocal ell l)`
  (coset coordinates: `CosetLetters.ins` at the key's pivots, codes in its header) and `bl = colourNat rr fc fl`
  (`blueOf_iff`). Shares the fits decision with B1 (copy the lemma or put it in a helper
  file `PlanFitsDecide.lean` owned by B).

**Agent C (charged side, spectra, ranks).**
* C1 `stage_ranks` → `PlanStageRanks.lean` (1 d). Reuse closed programs (`Bank.closed`:
  any `Prog` with an `OK` bound is a `Can`): `SparseMiddleGradesRAM.build_ok (2t)`,
  `QueryGradeDirectoryRAM.fromGrades_ok (2t) s d` (rows `j < 2t = m+1`, `strideTape`),
  `MiddleGaugeReadoutRAM.complement_ok`; all `O(2^{2t}·poly)`, `2^{2t} ≤ small`.
  Note `t ≥ 1` always; `fromGrades_ok` needs `0 < 2t`.
* C2 `stage_spectra` → `PlanStageSpectra.lean` (2–3 d). Decide `Kernel σ (diffLabel σ Δ)`
  (support test and `findIdx?` over the form codes of `codes`), mask value
  `-P(D) = -2^{-(L-1)}·Σ_U χ_U(D)` as an integer sum and a binary-doubling complex numeral
  (`natC` is too slow), naive `O(4^ell)` Walsh sums (`Can.sum` loops, `χ` = parity).
* C3 `stage_charged` → `PlanStageCharged.lean` (2–3 d). `chargedSets` (filter of
  `range 2^L` by `coeff ≠ 0`, decided by an integer sum), `chargedGroups` (product-range
  filter), `members` (filter of `range W`), the rational `coeff/2^((a+1)f)`,
  `activeFlags`, `chargedDirectory` (filterMap over groups + `idxOf`).
* C4 `stage_labels` → `PlanStageLabels.lean` (2 d). `ChartDigits.dstChart_tape` and
  `srcChartInv_tape` give the column tables `chargedDstNat/chirpNat` (a `tab`) and the
  `sow` of `chargedSrcNat`; lift by `lift_moves`; `vl` = letter codes of `labelOf l`.

**Agent D (shared tapes, trees, assembly, counting).**
* D1 `stage_vtapes` → `PlanStageVol.lean` (0.5 d). Chirp chart: `PlannerPoC`
  (`digitTab`, `lift_moves`, `chirpChart_tape`). Gauge table: the closed program
  `MiddleGaugeTableRAM.compile` with `compile_ok (m+a) f` (`1400·(V+1)`).
* D2 `stage_trees` → `PlanStageTrees.lean` (3–4 d). `states`, `level`, `parents` as
  product-range filters over encoded nodes `(labelCode, last state)` (`PlanCanList`),
  `flags` by a search for the out slot, `egressFold` children filters, `leafIndex` an
  `idxOf` search, `freeDirectory` a `filterMap` over keys with `Dst` and `pack ∘ localOf`.
* D3 `stage_assemble` → `PlanStageAssemble.lean` (2 d). Bind the free scale
  `(2^((a+1)f))⁻¹`; build `boundaryPlans` as `tab (t+1)` of `tab (t+1)` of references
  into the pool (`look`), chirp phases as `tab W` of `(l, chart)`; prove the reference
  form equal to `Shape.boundaryPlan` with `PlanCanList.tab_congr`/`Tape.look_tab`
  (`labelOf_labelCode` for the charged member lookups); then `preparationAt`.
* D4 `small_dom`, `plan_le_bank` → `PlanCounting.lean` (2 d). `small_dom`: copy
  `WidthPlan.beta_small` with `12·8^β ≤ k` strengthened to `D·8^β ≤ k`, plus
  `2^z ≤ (k+1)^{1/3}` and `low ≥ k - reserve - labelBits - 2(m+a)`. `plan_le_bank`:
  `bankOrd ≥ boundaryWork (t-1) t`; its `freeWork` has, per key, `2^ell·Rs·rowWork V H ≥
  2^ell·V` and `FreeQueryMixingRAM.Work ell (2^ell) V Rd m ≥ 2·m·2^ell·V`; its
  `chargedWork` has `350·(Rd+1)·(V+1)·W` with `Rd = C(2t,t) ≥ t+1 > m/2`; `chirpWork ≥ V`.

Total ≈ 27–37 agent-days; the critical path is B1/B2 (endpoint and route charts) and A1
(banks). Every other item is routine `PolyCan` plumbing. -/

namespace Multiscale.PlannerSpec
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty OAI.PowerSaving.Binary
open Finset Filter Bench
open Multiscale.WidthPlan
open Multiscale.PlanCanList (ofList)
noncomputable section

/-! ## Sizes -/

abbrev Sh (k : ℕ) : Shape := shape k
abbrev Bk (k : ℕ) : (Sh k).Banks := banks k

/-- The chart volume `2^{f·2(m+a)}` (length of every chart tape). -/
def V (k : ℕ) : ℕ := 2 ^ (f k * (2 * (m k + a k)))

/-- Exponent of the small measure. -/
def smallExp (k : ℕ) : ℕ := 2 * (m k + a k) + 2 * labelBits k + 2 * Policy.L k + 2 * t k

/-- The small measure: dominates every non-chart table, `2^{O(k^{1/3})}`. -/
def small (k : ℕ) : ℕ := 2 ^ smallExp k + k

theorem le_small (k : ℕ) : k ≤ small k := Nat.le_add_left _ _

/-! ## The `Lin` layer: `n` chart tapes of length `V` plus a polynomial of `small` -/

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

/-- Any closed program with an `OK` bound is a `Can` witness (reuse of hand-written RAMs). -/
theorem can_of_prog {ι : Type} {s t : Ty} (B : ι → ℕ) (x : ι → T s) (y : ι → T t) (W P : ι → ℕ)
    (prog : Prog false s t) (C : ℕ) (hP : Small B P)
    (h : ∀ i, (run prog (x i)).OK (y i) (C * (W i + 1)) (P i)) : Can false B s t x y W := by
  obtain ⟨d, hd⟩ := hP
  exact ⟨prog, C, d, fun i => (h i).mono (by simp) ((hd i).trans (le_max_left _ _))⟩

/-! ## Common objects -/

/-- Tape of a function on `Fin n` (zero outside). -/
def finTab (n : ℕ) (g : Fin n → ℕ) : Tape ℕ := Tape.tab n fun i => if h : i < n then g ⟨i, h⟩ else 0

/-- Bit mask of a position set. -/
def maskCode {L : ℕ} (D : Finset (Fin L)) : ℕ := ∑ p ∈ D, 2 ^ p.val

/-- Bit mask of a flip string. -/
def flipCode {L : ℕ} (φ : Fin L → ZMod 2) : ℕ := ∑ p : Fin L, (φ p).val * 2 ^ p.val

/-- The realized keys, in plan order. -/
def keys (k : ℕ) : List (Sh k).Key := (Sh k).keyList (Bk k)
def nK (k : ℕ) : ℕ := (keys k).length
/-- Key `e` (with the default of `Shape.freePrepared`). -/
def key (k e : ℕ) : (Sh k).Key := (keys k).getD e ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0⟩
/-- Local label bits of key `e`. -/
def ell (k e : ℕ) : ℕ := (Sh k).ell (key k e)
/-- The red source of local label `l` of key `e` (coset coordinates, `Shape.srcLabel`). -/
def srcLoc (k e l : ℕ) : (Sh k).Label := (Sh k).srcLabel (Bk k) (key k e) (Shape.unpackLocal (ell k e) l)
/-- The blue destination of local label `l` of key `e` (`Shape.dstLabel`). -/
def dstLoc (k e l : ℕ) : (Sh k).Label := (Sh k).dstLabel (Bk k) (key k e) (Shape.unpackLocal (ell k e) l)
def srcE (k e l : ℕ) := (Sh k).srcHalvesOf (Bk k) (key k e) (srcLoc k e l)
def dstE (k e l : ℕ) := (Sh k).dstHalvesOf (Bk k) (key k e) (dstLoc k e l)

/-- The charged groups, in plan order. -/
def cgroups (k : ℕ) : List (Finset (Fin (Sh k).L) × (Sh k).Label) := (Sh k).chargedGroups
def nG (k : ℕ) : ℕ := (cgroups k).length
def group (k g : ℕ) : Finset (Fin (Sh k).L) × (Sh k).Label := (cgroups k).getD g (∅, fun _ => 0)
def members (k g : ℕ) : List (Sh k).Label := (Sh k).members (group k g)

abbrev Cell : Ty := p w w

/-! ## Stage values -/

/-- **Stage 2 (codes).** Offsets `off p`, out offsets `outOffset p` (length `L`), and the
banks: entry `[i][s]` (`i < d`, `s ≤ size i`) holds the label codes of the forms and the bit
masks of the flips of `greedyBanks`. -/
abbrev TBank : Ty := p (a w) (a w)
abbrev TCodes : Ty := p (p (a w) (a w)) (a (a TBank))

def codes (k : ℕ) : TCodes.T :=
  ((finTab (Sh k).L (Sh k).off, finTab (Sh k).L (Sh k).outOffset),
    Tape.tab (Sh k).d fun i => Tape.tab ((Sh k).size i + 1) fun s =>
      (ofList 0 (((Bk k).forms i s).map (Sh k).labelCode),
        ofList 0 (((Bk k).flips i s).map flipCode)))

/-- **Stage 3 (keys).** Per key: `(mask D, code of common, ell)`, the block states
`keyStates`, `(pt, ps, hs, hd)`, the orders `(srcPos, dstPos, dOff)` and the colouring
codes `(form code, flip bit)` per position (the `fc`, `fl` of `ChartDigits.colourNat`).
Global: the plain order `plainPos`. -/
abbrev TState : Ty := p w (p w w)
abbrev KeyEnc : Ty :=
  p (p w (p w w)) (p (a TState) (p (p w (p w (p w w))) (p (p (a w) (p (a w) (a w))) (p (a w) (a w)))))
abbrev TKeys : Ty := p (a KeyEnc) (a w)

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

/-- **Stage 4 (trees).** Ingress levels `0..d-1`, egress levels and folds in plan order
(plan level `i` is tree level `d-1-i`), the leaf index of every local label of every key,
and the free directory. -/
abbrev Desc : Ty := TreeBundleRAM.Descriptor
abbrev Dir : Ty := AdaptiveDFT.RectangleBankAccumulationRAM.Directory
abbrev TTrees : Ty := p (p (a (a Desc)) (p (a (a Desc)) (a Dir))) (p (a (a w)) Dir)

def trees (k : ℕ) : TTrees.T :=
  ((Tape.tab (Sh k).d fun i => (Sh k).ingressLevel (Bk k) (m k) i,
    Tape.tab (Sh k).d fun i => (Sh k).egressLevel (Bk k) (m k) ((Sh k).d - 1 - i),
    Tape.tab (Sh k).d fun i => (Sh k).egressFold (Bk k) ((Sh k).d - 1 - i)),
   (Tape.tab (nK k) fun e => Tape.tab (2 ^ ell k e) fun l => (Sh k).leafIndex (Bk k) (key k e) (srcLoc k e l),
    (Sh k).freeDirectory (Bk k)))

/-- **Stage 5 (ranks).** `rankTape t j s d` for `s, d ≤ t`, `j ≤ m` (index order `[s][d][j]`;
`j = m` is the padding query of `chargedPrepared`), and the complement tape. -/
abbrev TRanks : Ty := p (a (a (a (a w)))) (a w)

def ranks (k : ℕ) : TRanks.T :=
  (Tape.tab (t k + 1) fun s => Tape.tab (t k + 1) fun d => Tape.tab (m k + 1) fun j =>
      Shape.rankTape (t k) j s d,
    TopLevel.complementTape k)

/-- **Stage 6 (volume tapes).** The chirp chart and the gauge table, both of length `V`. -/
abbrev TVol : Ty := p (a Cell) (a Cell)

def vtapes (k : ℕ) : TVol.T := (((Sh k).chirpChart (m k) (f k)).tape, TopLevel.gaugeTable k)

/-- **Stage 7 (endpoint charts).** Per key `e`: the source and destination endpoint chart of
every local label, exactly as in `Shape.freePlan`. -/
abbrev TEnds : Ty := a (p (a (a Cell)) (a (a Cell)))

def freeEnds (k : ℕ) : TEnds.T :=
  Tape.tab (nK k) fun e =>
    (Tape.tab (2 ^ ell k e) fun l => ((Sh k).chartOf (m k) (f k) (srcE k e l)).tape,
     Tape.tab (2 ^ ell k e) fun l => ((Sh k).chartOf (m k) (f k) (dstE k e l)).tape)

def nEnds (k : ℕ) : ℕ := ∑ e ∈ range (nK k), 2 * 2 ^ ell k e

/-- **Stage 8 (route charts).** Per key: the source and destination route banks of
`Shape.freePlan` (index order `[j][l]`). -/
abbrev TRoutes : Ty := a (p (a (a (a Cell))) (a (a (a Cell))))

def freeRoutes (k : ℕ) : TRoutes.T :=
  Tape.tab (nK k) fun e =>
    (Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l =>
        if h : j < m k then ((Sh k).srcRouteOf (m k) (f k) (srcE k e l) ⟨j, h⟩).tape else Tape.empty _,
     Tape.tab (m k) fun j => Tape.tab (2 ^ ell k e) fun l =>
        if h : j < m k then ((Sh k).dstRouteOf (m k) (f k) (dstE k e l) ⟨j, h⟩).tape else Tape.empty _)

def nRoutes (k : ℕ) : ℕ := ∑ e ∈ range (nK k), 2 * m k * 2 ^ ell k e

/-- **Stage 9 (spectra).** Per key: the normalized Walsh spectrum of the free mask. -/
abbrev TSpec : Ty := a (a sc)

def spectra (k : ℕ) : TSpec.T :=
  Tape.tab (nK k) fun e => Tape.tab (2 ^ ell k e) fun l =>
    AdaptiveDFT.AdaptiveLinearCover.walsh ((Sh k).maskOf (Bk k) (key k e)) (Shape.unpackLocal (ell k e) l) /
      (2 ^ ell k e : ℂ)

/-- **Stage 10 (charged tables).** Per group: `(member count, scaled coefficient, member
label codes)`; the active flags of every real query; the charged directory. -/
abbrev TGroup : Ty := p w (p sc (a w))
abbrev TCharged : Ty := p (a TGroup) (p (a (a w)) Dir)

def charged (k : ℕ) : TCharged.T :=
  (Tape.tab (nG k) fun g => ((members k g).length,
      ((ChargedMask.coeff (Sh k).r (Sh k).p₀ (group k g).1 : ℚ) : ℂ) / (2 : ℂ) ^ ((a k + 1) * f k),
      ofList 0 ((members k g).map (Sh k).labelCode)),
    Tape.tab (m k) (fun j => if h : j < m k then Shape.activeFlags (S := Sh k) ⟨j, h⟩ else Tape.empty _),
    (Sh k).chargedDirectory)

/-- **Stage 11 (charged charts per label).** For label code `l < W` and query `j < m`: the
charged destination chart and the inverse charged source chart. -/
abbrev TLabel : Ty := a (p (a (a Cell)) (a (a Cell)))

def labelCharts (k : ℕ) : TLabel.T :=
  Tape.tab (W k) fun l =>
    (Tape.tab (m k) fun j => if h : j < m k then
        (Shape.dstChart (f := f k) (hL k) ((Sh k).labelOf l) ⟨j, h⟩).tape else Tape.empty _,
     Tape.tab (m k) fun j => if h : j < m k then
        ((Sh k).srcChartInv (m k) (f k) (hL k) ((Sh k).labelOf l) ⟨j, h⟩).tape else Tape.empty _)

def nLabel (k : ℕ) : ℕ := 2 * m k * W k

/-- Number of chart tapes of length `V` the planner writes. -/
def chartCount (k : ℕ) : ℕ := 2 + nEnds k + nRoutes k + nLabel k

/-- The plan size measure: `(chartCount + 1)` tapes of length `V`. -/
def planSize (k : ℕ) : ℕ := (chartCount k + 1) * V k

/-! ## Benches -/

abbrev b0 : Bench false ℕ := PlanCanParams.env
abbrev b1 : Bench false ℕ := b0.extend PlanCanParams.Out PlanCanParams.params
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

abbrev Prep : Ty := GenericStepRAM.Preparation BoundaryRAM.Plan

/-! ## The stage obligations -/

/-- Everything the composition needs: one judgment per stage and two counting facts. -/
structure Stages : Prop where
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
  assemble : b11.Dry small Prep TopLevel.preparationAt
  dom : ∀ D : ℕ, ∀ᶠ k in atTop, (small k + 2) ^ D ≤ V k
  bank : ∃ c : ℕ, ∀ᶠ k in atTop, planSize k ≤ c * TopLevel.bankOrd k

/-! ## Composition (proved) -/

theorem stage_params : Lin b0 (fun _ => 0) PlanCanParams.Out PlanCanParams.params := by
  obtain ⟨D, h⟩ := PlanCanParams.dry
  exact ⟨D, Can.mono h fun k => by
    simp only [zero_mul, zero_add]
    exact Nat.pow_le_pow_left (by have := le_small k; simp only [id]; omega) D⟩

/-- The whole planner as one `Lin` judgment on the input bench. -/
theorem chain (H : Stages) : Lin b0 chartCount Prep TopLevel.preparationAt := by
  have L11 := Lin.of_dry H.assemble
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
  have L0 := Lin.bind stage_params L1
  exact L0.mono fun k => by unfold chartCount; omega

/-- **The planner OK theorem**, from the stage obligations. -/
theorem planner_of (H : Stages) :
    ∃ (prog : Prog false w Prep) (C D : ℕ), ∀ᶠ k in atTop,
      (run prog k).OK (TopLevel.preparationAt k) (C * (planSize k + 1)) ((2 ^ k + 2) ^ D) := by
  obtain ⟨E, hE⟩ := chain H
  obtain ⟨prog, C, D, h⟩ := Can.unfold_bound hE
  refine ⟨prog, C, D, ?_⟩
  filter_upwards [H.dom E] with k hk
  refine (h k).mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 1)) le_rfl
  unfold planSize
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add_left hk _

open AdaptiveDFT.AdaptiveRootFreeDriver (scale) in
open AdaptiveDFT.FlatMiddleSchedulerRAM (chunks) in
/-- **The work field from the bank field.** If `planSize ≤ c·bankOrd` eventually, then
`bank_work_le` (constant `bc`) gives `prepare_work_le` for `prepareWork = C·(planSize+1)`
with constant `bc + C·(c+1)`. -/
theorem work_of_bank (C c bc : ℕ)
    (hplan : ∀ᶠ k in atTop, planSize k ≤ c * TopLevel.bankOrd k)
    (hbank : ∀ᶠ k : ℕ in atTop,
      ((groups k * chunks (R k) (slots k) * TopLevel.bankOrd k : ℕ) : ℝ) ≤
        scale k * ((64 : ℝ) ^ Policy.L k * TopLevel.poly k ^ (bc * (Policy.d k + 1)))) :
    ∀ᶠ k : ℕ in atTop, ((C * (planSize k + 1) : ℕ) : ℝ) ≤
      scale k * ((64 : ℝ) ^ Policy.L k *
        TopLevel.poly k ^ ((bc + C * (c + 1)) * (Policy.d k + 1))) := by
  filter_upwards [hplan, hbank] with k hp hb
  set X : ℝ := scale k * ((64 : ℝ) ^ Policy.L k * TopLevel.poly k ^ (bc * (Policy.d k + 1)))
  have hpoly : (4 : ℝ) ≤ TopLevel.poly k := by
    unfold TopLevel.poly
    have : (4 : ℕ) ≤ Policy.L k + 2 * Policy.beta k + 4 := by omega
    exact_mod_cast this
  have hscale : (1 : ℝ) ≤ scale k := by
    unfold scale
    have h1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have h2 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
      have h0 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      have := Real.sqrt_le_sqrt h0
      rwa [Real.sqrt_one] at this
    nlinarith
  have h64 : (1 : ℝ) ≤ (64 : ℝ) ^ Policy.L k := one_le_pow₀ (by norm_num)
  have hP : (1 : ℝ) ≤ TopLevel.poly k ^ (bc * (Policy.d k + 1)) := one_le_pow₀ (by linarith)
  have hX : (1 : ℝ) ≤ X := by
    have : (1 : ℝ) ≤ (64 : ℝ) ^ Policy.L k * TopLevel.poly k ^ (bc * (Policy.d k + 1)) :=
      one_le_mul_of_one_le_of_one_le h64 hP
    exact one_le_mul_of_one_le_of_one_le hscale this
  -- bankOrd ≤ X
  have hgc : 1 ≤ groups k * chunks (R k) (slots k) := TopLevel.groups_pos k
  have hbo : (TopLevel.bankOrd k : ℝ) ≤ X := by
    refine le_trans ?_ hb
    have : TopLevel.bankOrd k ≤ groups k * chunks (R k) (slots k) * TopLevel.bankOrd k :=
      Nat.le_mul_of_pos_left _ hgc
    exact_mod_cast this
  -- C·(planSize+1) ≤ C·(c+1)·X
  have hps : ((C * (planSize k + 1) : ℕ) : ℝ) ≤ ((C * (c + 1) : ℕ) : ℝ) * X := by
    have h1 : (planSize k : ℝ) ≤ (c : ℝ) * X := by
      have : (planSize k : ℝ) ≤ (c : ℝ) * (TopLevel.bankOrd k : ℝ) := by exact_mod_cast hp
      exact this.trans (mul_le_mul_of_nonneg_left hbo (Nat.cast_nonneg c))
    push_cast
    have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    nlinarith
  -- the extra polynomial factor absorbs the constant
  set E := C * (c + 1)
  have hE : ((E : ℕ) : ℝ) ≤ TopLevel.poly k ^ (E * (Policy.d k + 1)) := by
    have h2 : ((E : ℕ) : ℝ) ≤ (2 : ℝ) ^ E := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 : (2 : ℝ) ^ E ≤ TopLevel.poly k ^ E := pow_le_pow_left₀ (by norm_num) (by linarith) E
    have h4 : TopLevel.poly k ^ E ≤ TopLevel.poly k ^ (E * (Policy.d k + 1)) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    exact h2.trans (h3.trans h4)
  have hsplit : TopLevel.poly k ^ ((bc + E) * (Policy.d k + 1)) =
      TopLevel.poly k ^ (bc * (Policy.d k + 1)) * TopLevel.poly k ^ (E * (Policy.d k + 1)) := by
    rw [← pow_add, Nat.add_mul]
  rw [hsplit]
  have hX0 : (0 : ℝ) ≤ X := by linarith
  calc ((C * (planSize k + 1) : ℕ) : ℝ) ≤ ((E : ℕ) : ℝ) * X := hps
    _ ≤ TopLevel.poly k ^ (E * (Policy.d k + 1)) * X := mul_le_mul_of_nonneg_right hE hX0
    _ = scale k * ((64 : ℝ) ^ Policy.L k * (TopLevel.poly k ^ (bc * (Policy.d k + 1)) *
          TopLevel.poly k ^ (E * (Policy.d k + 1)))) := by simp only [X]; ring

open AdaptiveDFT.AdaptiveRootFreeDriver (scale) in
open AdaptiveDFT.FlatMiddleSchedulerRAM (chunks) in
/-- **The planner fields of `Inputs`**: one program, its OK bound with
`prepareWork k = C·(planSize k + 1)` and cap `(2^k+2)^D`, and the reduction of
`prepare_work_le` to `bank_work_le` with constant `bc + E`. -/
theorem planner_fields (H : Stages) :
    ∃ (prog : Prog false w Prep) (C D E : ℕ),
      (∀ᶠ k in atTop,
        (run prog k).OK (TopLevel.preparationAt k) (C * (planSize k + 1)) ((2 ^ k + 2) ^ D)) ∧
      ∀ bc : ℕ, (∀ᶠ k : ℕ in atTop,
        ((groups k * chunks (R k) (slots k) * TopLevel.bankOrd k : ℕ) : ℝ) ≤
          scale k * ((64 : ℝ) ^ Policy.L k * TopLevel.poly k ^ (bc * (Policy.d k + 1)))) →
        ∀ᶠ k : ℕ in atTop, ((C * (planSize k + 1) : ℕ) : ℝ) ≤
          scale k * ((64 : ℝ) ^ Policy.L k * TopLevel.poly k ^ ((bc + E) * (Policy.d k + 1))) := by
  obtain ⟨prog, C, D, h⟩ := planner_of H
  obtain ⟨c, hc⟩ := H.bank
  exact ⟨prog, C, D, C * (c + 1), h, fun bc hb => work_of_bank C c bc hc hb⟩

/-! ## The work items

Statements removed: the work items `maskCode_wbit`, `maskCode_lt`, `stage_codes` …
`stage_assemble`, `small_dom`, `plan_le_bank`, their bundle `stages`, and the `Inputs` fields
built from it (`prepare`, `prepareConst₀`, `prepareDegree`, `prepareExtra`, `prepareWork`,
`prepare_ok`, `prepare_work_le`) of this obsolete multiscale planner. Proved stage lemmas are in
the `Multiscale.PlanStage*` files (e.g. `Multiscale.PlanStageSpectra.maskCode_lt'`); `small_dom`
and `plan_le_bank` are proved in `Submission/Multiscale/PlanCounting.lean`. The cube planner
(`Cube.PlannerSpec`, `Cube.Final`) supersedes this composition. -/

end
end Multiscale.PlannerSpec


