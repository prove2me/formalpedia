-- Prove2me | Definitions.hex_88.hex_55.Def_DSubmissionCubeEdgeRAMMix
-- name    : DSubmissionCubeEdgeRAMMix
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:07:02.995648+00:00
-- url     : https://prove2.me/theorems/8855b4f8-da63-599b-b6d3-4ada2ccffd0f
-- title:
--   D module Submission.Cube.EdgeRAMMix
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_e1.hex_d1.Def_DSubmissionCubeEdgeRAMPrep
import Definitions.hex_72.hex_e4.Def_DSubmissionMultiscaleBoundaryExecCharged
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_ec.hex_20.Def_DSubmissionAdaptiveNativeWidthRectanglePlansRAM2
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_b8.hex_e0.Def_DSubmissionMultiscaleSignature3
import Definitions.hex_64.hex_9f.Def_DSubmissionMultiscaleTreeValue
import Definitions.hex_95.hex_19.Def_DSubmissionMultiscaleBoundaryExecFree
import Definitions.hex_7b.hex_92.Def_DSubmissionMultiscaleEndpointHalves2
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # Stage RAM of one cube edge: the query part `mix` and the accumulate step `add`

* `mix`: `((plan, j), (U, [A_σ])) ↦ (C, [B_σ])`. The charged part runs
  `PreparedGradeBoundaryRAM.execute` on the one-query charged plan of query `j`
  (`Cube.Edge.chargedPrepared1`, read from the edge plan's charged tape at `j`); the free
  part runs, per key, the closed `FreeQueryMixingRAM.execute` on the one-query mix plan
  (read from the edge plan's mix tape at `(j, k)`). For `j ≥ m` both tapes read blank
  (the program is total); `mixN` is the value function indexed by `ℕ`, equal to `mixV`
  below `m`. The charged pieces follow `Multiscale.Shape.piece_ok`
  (`BoundaryExecCharged`) with the one-entry query tape; `charged_run1` is
  `Cube.Edge.ChargedRun1` read off the piece bills.
* `add`: `(u, v) ↦ addV u v`, one `MiddleGradeInjectionRAM.inject` per part.

Ordinary work: `mixWork` (no factor `m`: one query per tape) and `addWork`. Callbacks of
`mix`: `edgeCalls` (per charged group, `2^(f·2(m-1))` calls of width `f·2(a+1)`); `add`
is closed. -/

namespace Cube.EdgeRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Bank Data Rectangular)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open AdaptiveDFT.PreparedRectangleInvoice (price)
open AdaptiveDFT.RectangleBankAccumulationRAM (incidenceCount)
open Multiscale Multiscale.Shape
noncomputable section

variable {S : Shape} (B : S.Banks) (m f t : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

/-! ## Programs -/

abbrev MixIn := p (p Edge.Plan w) Edge.Cache

/-- The mix plans of query `j` (one per key slot). -/
def mixPlansP : Program MixIn (a FreeRectangleBoundaryRAM.MixPlan) :=
  getP (fstP (sndP (fstP (.atom .fst)))) (sndP (.atom .fst))

/-- The charged prepared plan of query `j`. -/
def chargedPlanP : Program MixIn PreparedGradeBoundaryRAM.Plan :=
  getP (sndP (sndP (fstP (.atom .fst)))) (sndP (.atom .fst))

/-- The charged image of query `j` on the cached source row. -/
def chargedP : Program MixIn (Bank .left) :=
  (Code.fork chargedPlanP (fstP (.atom .snd))).comp PreparedGradeBoundaryRAM.execute

def mixPlanK : Program (p MixIn w) FreeRectangleBoundaryRAM.MixPlan :=
  getP (Code.comp (.atom .fst) mixPlansP) (.atom .snd)

def cacheK : Program (p MixIn w) (Bank .left) :=
  getP (sndP (sndP (.atom .fst))) (.atom .snd)

/-- The one-query mixing of key slot `k`. -/
def mixKey : Program (p MixIn w) (Bank .left) :=
  (Code.fork (fstP mixPlanK) (Code.fork (fstP (sndP mixPlanK)) (Code.fork (sndP (sndP mixPlanK)) cacheK))).comp
    (.importClosed FreeQueryMixingRAM.execute)

/-- **mix**: `((plan, j), (U, [A_σ])) ↦ (charged image of U, [mix_j A_σ])`. -/
def mix : Program MixIn Edge.Acc := .fork chargedP (.tab (lenP mixPlansP) mixKey)

/-- The contribution of query `j`, indexed by `ℕ` (`mixV` below `m`, `0` contribution
values otherwise are never used). -/
def mixN (j : ℕ) (c : Edge.Cache.T) : Edge.Acc.T :=
  if hj : j < m then Edge.mixV B m f t hL h ⟨j, hj⟩ c else Edge.Acc.blank

theorem mixN_eq (j : Fin m) (c : Edge.Cache.T) : mixN B m f t hL h j.val c = Edge.mixV B m f t hL h j c := by
  simp only [mixN, j.isLt, dite_true]

/-! ## Callbacks and work -/

/-- The calls of one charged group with the one-query tape. -/
def chargedGroupCalls : List ℕ :=
  List.replicate (2 ^ (f * (2 * (m - 1)))) (f * (2 * (S.auxDim + 1)))

/-- **Callbacks of `mix`**: one block per charged group. -/
def edgeCalls : List ℕ := (S.chargedGroups).flatMap fun _ => chargedGroupCalls (S := S) m f

/-- One charged group with `M` members and the one-query tape, without callbacks. -/
def chargedGroupWork1 (M : ℕ) : ℕ :=
  30 * (1 + 1) + 600 * (M + 1) * ((2 * t).choose 0 + 1) * (Vol S m f + 1) * (1 + 1) + 120 +
    (440 * (1 + 1) * (Vol S m f + 1) * (M + 1) + 1500 * (1 + 1) * (Vol S m f + 1) + 40) + 18

/-- The charged prepared plan of one query, without callbacks. -/
def chargedEdgeWork : ℕ :=
  36 * ((S.chargedGroups).length + 1) + 96 * (2 ^ S.labelBits + 1) * (0 + 1) + 12 * (Vol S m f + 1) +
    350 * ((2 * t).choose 0 + 1) * (Vol S m f + 1) *
      (2 ^ S.labelBits + incidenceCount (S.chargedDirectory) + 1) + 60 +
    ((S.chargedGroups).map fun g => chargedGroupWork1 (S := S) m f t (S.members g).length).sum

/-- One key's one-query mixing. -/
def mixKeyWork (σ : S.Key) : ℕ :=
  FreeQueryMixingRAM.Work (S.ell σ) (2 ^ S.ell σ) (Vol S m f) ((2 * t).choose 0) 1 + 100

/-- **Ordinary work of `mix`**. -/
def mixWork : ℕ :=
  chargedEdgeWork (S := S) m f t + ((S.keyList B).map fun σ => mixKeyWork m f t σ).sum +
    4 * Edge.nKeys B + 300

/-! ## The charged part -/

omit B in
theorem activeFlags_len' (j : Fin m) : (activeFlags (S := S) j).len = 2 * (m + S.auxDim) := by
  simp [activeFlags]

omit B in
theorem look_prepared1 (j : Fin m) (k : ℕ) (hk : k < (S.chargedGroups).length) :
    (Edge.chargedPrepared1 m f t hL j).2.2.2.look k PreparedGradeBoundaryRAM.Rect.blank =
      (0, Edge.chargedPlan1 m f t hL ((S.chargedGroups).getD k (∅, fun _ => 0)) j,
        FreeRectangleBoundaryRAM.Plan.blank) := by
  simp only [Edge.chargedPrepared1, Tape.look_tab, if_pos hk]

omit B in
theorem atQuery_plan1 (g : Finset (Fin S.L) × S.Label) (j : Fin m) (i : ℕ) (hi : i < 1) :
    ChargedRectangleQueriesRAM.atQuery (Edge.chargedPlan1 m f t hL g j).2 i = Edge.cq1 m f hL (S.members g) j := by
  simp only [ChargedRectangleQueriesRAM.atQuery, Edge.chargedPlan1, ChargedRectangleBoundaryRAM.plan,
    Tape.look_tab, if_pos hi]

omit B in
theorem widths1 (hm0 : 0 < m) (hf : 0 < f) (g : Finset (Fin S.L) × S.Label) (j : Fin m) :
    PreparedRectangleInvoice.Charged.widths f (Edge.chargedPlan1 m f t hL g j) = chargedGroupCalls (S := S) m f := by
  unfold PreparedRectangleInvoice.Charged.widths
  have hlen : (Edge.chargedPlan1 m f t hL g j).2.len = 1 := by
    simp [Edge.chargedPlan1, ChargedRectangleBoundaryRAM.plan]
  rw [hlen, List.range_one, List.flatMap_singleton, atQuery_plan1 m f t hL g j 0 Nat.one_pos]
  have hax := axes_active (S := S) j
  have hlenF := activeFlags_len' m j (S := S)
  have hw : f * (2 * (S.auxDim + 1)) ≠ 0 := Nat.mul_ne_zero hf.ne' (by omega)
  have hmatch : (ChargedRectangleQueriesRAM.matched Edge.oneRank).card = 1 := by
    unfold ChargedRectangleQueriesRAM.matched Edge.oneRank
    simp [Tape.look_tab]
    rfl
  simp only [PreparedRectangleInvoice.Charged.queryWidths, RectangleCallbackLedgerRAM.Charged.visits,
    RectangleCallbackLedgerRAM.Charged.width, Edge.cq1, LinearBundleRAM.childCount, hax, hlenF, hw,
    ↓reduceIte, hmatch, one_mul]
  unfold chargedGroupCalls
  rw [show 2 * (m + S.auxDim) - 2 * (S.auxDim + 1) = 2 * (m - 1) by omega]

omit B in
theorem localWork1 (g : Finset (Fin S.L) × S.Label) (j : Fin m) :
    ChargedRectangleBoundaryRAM.localWork (S.members g).length ((2 * t).choose 0) (Vol S m f)
        (Edge.chargedPlan1 m f t hL g j).2 + 18 =
      chargedGroupWork1 (S := S) m f t (S.members g).length := by
  have hlen : (Edge.chargedPlan1 m f t hL g j).2.len = 1 := by
    simp [Edge.chargedPlan1, ChargedRectangleBoundaryRAM.plan]
  unfold ChargedRectangleBoundaryRAM.localWork chargedGroupWork1
  rw [hlen, Finset.sum_range_one, atQuery_plan1 m f t hL g j 0 Nat.one_pos]
  simp only [ChargedRectangleQueriesRAM.localWork, Edge.cq1, Edge.oneRank, Tape.len_tab]

theorem members_le (k : ℕ) (hk : k < (S.chargedGroups).length) :
    (S.members ((S.chargedGroups).getD k (∅, fun _ => 0))).length ≤
      ((S.chargedGroups).map fun g => (S.members g).length).sum := by
  rw [← Multiscale.Shape.sum_range_getD__gc38a73 (S.chargedGroups) (∅, fun _ => 0)]
  exact single_le_sum (f := fun i => (S.members ((S.chargedGroups).getD i (∅, fun _ => 0))).length)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)

/-- One charged group of query `j`. -/
theorem piece1_ok (hf : 0 < f) (hm0 : 0 < m) (j : Fin m) (U : Data) (pr : ℕ → ℕ) (cap : ℕ)
    (hcap : boundaryCap B m f t 0 0 ≤ cap) (k : ℕ) (hk : k < (S.chargedGroups).length)
    (hcall : 0 < (S.chargedGroups).length → ∀ u ∈ chargedGroupCalls (S := S) m f, AtWidth h u (pr u) cap) :
    (PreparedGradeBoundaryRAM.piece h (Edge.chargedPrepared1 m f t hL j).2.2.2 U k).OK
      (ChargedRectangleBoundaryRAM.image h f
        (S.members ((S.chargedGroups).getD k (∅, fun _ => 0))).length ((2 * t).choose 0) (Vol S m f)
        (((ChargedMask.coeff S.r S.p₀ ((S.chargedGroups).getD k (∅, fun _ => 0)).1 : ℚ) : ℂ) /
          (2 : ℂ) ^ ((S.auxDim + 1) * f))
        ((Edge.chargedPlan1 m f t hL ((S.chargedGroups).getD k (∅, fun _ => 0)) j).1.2.2)
        ((Edge.chargedPlan1 m f t hL ((S.chargedGroups).getD k (∅, fun _ => 0)) j).2) U)
      (chargedGroupWork1 (S := S) m f t (S.members ((S.chargedGroups).getD k (∅, fun _ => 0))).length +
        price pr (chargedGroupCalls (S := S) m f)) cap := by
  set g := (S.chargedGroups).getD k (∅, fun _ => 0) with hg
  have hM := members_le k hk (S := S)
  rw [← hg] at hM
  unfold PreparedGradeBoundaryRAM.piece
  rw [look_prepared1 m f t hL j k hk]
  have hQ : (Edge.chargedPlan1 m f t hL g j).2.len = 1 := by
    simp [Edge.chargedPlan1, ChargedRectangleBoundaryRAM.plan]
  have hc := hcap
  unfold boundaryCap at hc
  dsimp only at hc
  have hfits : ∀ i < (Edge.chargedPlan1 m f t hL g j).2.len,
      ChargedRectangleQueriesRAM.IndexFits f (Vol S m f) ((2 * t).choose 0) cap
        (ChargedRectangleQueriesRAM.atQuery (Edge.chargedPlan1 m f t hL g j).2 i) := by
    intro i hi
    rw [hQ] at hi
    rw [atQuery_plan1 m f t hL g j i hi]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 0 < (activeFlags (S := S) j).len
      rw [activeFlags_len']; omega
    · show (activeFlags (S := S) j).len ≤ cap
      rw [activeFlags_len']
      generalize (2 : ℕ) ^ S.labelBits = A at hc
      generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc
      omega
    · show f * (2 * (m + S.auxDim)) = f * (activeFlags (S := S) j).len
      rw [activeFlags_len']
    · show 2 ^ (f * (2 * (m + S.auxDim))) = 2 ^ (f * (activeFlags (S := S) j).len)
      rw [activeFlags_len']
    · show 2 ^ (f * (2 * (m + S.auxDim))) + (2 * t).choose 0 + Edge.oneRank.len +
        (Tape.tab (S.members g).length _).len + 8 ≤ cap
      rw [Tape.len_tab, show Edge.oneRank.len = 1 from rfl]
      generalize (2 : ℕ) ^ S.labelBits = A at hc
      generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc ⊢
      omega
    · intro r hr
      have hr0 : r = 0 := by
        have : r < 1 := hr
        omega
      subst hr0
      show Edge.oneRank.look 0 0 ≤ (2 * t).choose 0
      unfold Edge.oneRank
      rw [Tape.look_tab, if_pos Nat.one_pos, Nat.choose_zero_right]
  have hchild : ∀ u ∈ PreparedRectangleInvoice.Charged.widths f (Edge.chargedPlan1 m f t hL g j),
      AtWidth h u (pr u) cap := by
    rw [widths1 m f t hL hm0 hf g j]
    exact hcall (by omega)
  have hbill : (ChargedRectangleBoundaryRAM.execute.run h (Edge.chargedPlan1 m f t hL g j, U)).OK _
      (_ + price pr (PreparedRectangleInvoice.Charged.widths f (Edge.chargedPlan1 m f t hL g j))) cap :=
    (PreparedRectangleInvoice.Charged.bill h f (S.members g).length ((2 * t).choose 0)
    (Vol S m f) ((2 * t).choose 0) cap
    (((ChargedMask.coeff S.r S.p₀ g.1 : ℚ) : ℂ) / (2 : ℂ) ^ ((S.auxDim + 1) * f))
    (Edge.chargedPlan1 m f t hL g j).1.2.2 (Edge.chargedPlan1 m f t hL g j).2 U pr
    (by
      rw [hQ]; unfold Vol
      generalize (2 : ℕ) ^ S.labelBits = A at hc
      generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc ⊢
      omega) hfits hchild)
  have hb := PreparedGradeBoundaryRAM.charged_branch_ok h (Edge.chargedPlan1 m f t hL g j)
    FreeRectangleBoundaryRAM.Plan.blank U _ _ cap hbill
  refine hb.mono ?_ le_rfl
  rw [← localWork1 m f t hL g j, widths1 m f t hL hm0 hf g j]
  exact (Nat.add_right_comm _ _ _).le

/-- **ChargedRun1** from the callback contract and the cap. -/
theorem charged_run1 (hf : 0 < f) (hm0 : 0 < m) (j : Fin m) (U : Data) (pr : ℕ → ℕ) (cap : ℕ)
    (hcap : boundaryCap B m f t 0 0 ≤ cap)
    (hcall : ∀ u ∈ edgeCalls (S := S) m f, AtWidth h u (pr u) cap) :
    Edge.ChargedRun1 t hL h (f := f) j U := by
  intro k hk
  refine (piece1_ok B m f t hL h hf hm0 j U pr cap hcap k hk ?_).result
  intro hpos u hu
  apply hcall
  obtain ⟨g, hg⟩ : ∃ g, g ∈ S.chargedGroups := ⟨_, List.getElem_mem hpos⟩
  exact List.mem_flatMap.mpr ⟨g, hg, hu⟩

theorem price_edgeCalls (pr : ℕ → ℕ) :
    price pr (edgeCalls (S := S) m f) =
      ((S.chargedGroups).map fun _ => price pr (chargedGroupCalls (S := S) m f)).sum := by
  unfold edgeCalls
  rw [price_flatMap]

/-- The charged image of query `j`. -/
theorem charged_edge_ok (hf : 0 < f) (hm0 : 0 < m) (j : Fin m) (U : Data) (hUl : U.len = 2 ^ S.labelBits)
    (pr : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t 0 0 ≤ cap)
    (hcall : ∀ u ∈ edgeCalls (S := S) m f, AtWidth h u (pr u) cap) :
    let P := Edge.chargedPrepared1 m f t hL j
    (PreparedGradeBoundaryRAM.execute.run h (P, U)).OK (Edge.chargedOut m f t hL h j U)
      (chargedEdgeWork (S := S) m f t + price pr (edgeCalls (S := S) m f)) cap := by
  intro P
  have hPlen : P.2.2.2.len = (S.chargedGroups).length := Tape.len_tab _ _
  have hc := hcap
  unfold boundaryCap at hc
  dsimp only at hc
  have hcall' : 0 < (S.chargedGroups).length → ∀ u ∈ chargedGroupCalls (S := S) m f, AtWidth h u (pr u) cap := by
    intro hpos u hu
    apply hcall
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hpos, hu⟩
  have hrun := PreparedGradeBoundaryRAM.execute_bound_ok h ((2 * t).choose 0) (Vol S m f)
    ((2 * t).choose 0) cap (Tape.tab 0 fun _ => 0) (S.chargedDirectory) P.2.2.2 U
    (fun k => chargedGroupWork1 (S := S) m f t (S.members ((S.chargedGroups).getD k (∅, fun _ => 0))).length)
    (fun _ => price pr (chargedGroupCalls (S := S) m f))
    (by
      rw [hPlen]
      generalize (2 : ℕ) ^ S.labelBits = A at hc
      generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc
      omega)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
    (by
      rw [Tape.len_tab, hUl]; unfold Vol
      generalize (2 : ℕ) ^ S.labelBits = A at hc ⊢
      generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc ⊢
      omega)
    (by
      have : (S.chargedDirectory).len = 2 ^ S.labelBits := Tape.len_tab _ _
      rw [this]; unfold Vol
      generalize (2 : ℕ) ^ S.labelBits = A at hc ⊢
      generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc ⊢
      omega)
    (fun k hk => by
      rw [hPlen] at hk
      have hp := piece1_ok B m f t hL h hf hm0 j U pr cap hcap k hk hcall'
      rw [hp.result]
      exact hp)
  refine hrun.mono (le_of_eq ?_) le_rfl
  have hdir : (S.chargedDirectory).len = 2 ^ S.labelBits := Tape.len_tab _ _
  have e1 : ∑ i ∈ range (S.chargedGroups).length,
      chargedGroupWork1 (S := S) m f t (S.members ((S.chargedGroups).getD i (∅, fun _ => 0))).length =
      ((S.chargedGroups).map fun g => chargedGroupWork1 (S := S) m f t (S.members g).length).sum :=
    Multiscale.Shape.sum_range_getD__gc38a73 (S.chargedGroups) (∅, fun _ => 0)
      (fun g => chargedGroupWork1 (S := S) m f t (S.members g).length)
  have e2 : ∑ i ∈ range (S.chargedGroups).length, price pr (chargedGroupCalls (S := S) m f) =
      ((S.chargedGroups).map fun _ => price pr (chargedGroupCalls (S := S) m f)).sum :=
    Multiscale.Shape.sum_range_getD__gc38a73 (S.chargedGroups) (∅, fun _ => 0) (fun _ => price pr (chargedGroupCalls (S := S) m f))
  rw [hPlen, hUl, hdir, Tape.len_tab, e1, e2, price_edgeCalls]
  unfold chargedEdgeWork
  ring

/-! ## The free mixing and `mix_ok` -/

omit B in
theorem chart_entry' (C : S.PChart m f) (x : ℕ) (hx : x < Vol S m f) :
    (C.tape.look x (0, 0)).1 < Vol S m f := by
  have := (C.bounded x (by rw [C.length]; exact hx)).1
  rwa [C.length] at this

theorem edgeQueries_valid (σ : S.Key) (j : Fin m) :
    FreeQueryMixingRAM.Valid (Edge.spectrum B σ).len (Vol S m f) ((2 * t).choose 0) ((2 * t).choose 0)
      (Edge.edgeQueries B m f σ j) := by
  intro i hi
  have hi0 : i = 0 := by
    have : i < 1 := hi
    omega
  subst hi0
  have hq : FreeQueryMixingRAM.queryAt (Edge.edgeQueries B m f σ j) 0 =
      (Edge.oneRank, Edge.srcRoutes B m f σ j, Edge.dstRoutes B m f σ j) := by
    simp only [FreeQueryMixingRAM.queryAt, Edge.edgeQueries, Tape.look_tab, if_pos Nat.one_pos]
  have hsl : (Edge.spectrum B σ).len = 2 ^ S.ell σ := Tape.len_tab _ _
  rw [hq, hsl]
  refine ⟨fun l hl x hx => ?_, fun l hl x hx => ?_, fun r hr => ?_⟩
  · simp only [FreeQueryMixingRAM.chartAt, Edge.srcRoutes, Tape.look_tab, if_pos hl]
    exact chart_entry' m f _ x hx
  · simp only [FreeQueryMixingRAM.chartAt, Edge.dstRoutes, Tape.look_tab, if_pos hl]
    exact chart_entry' m f _ x hx
  · have hr0 : r = 0 := by rw [Nat.choose_zero_right] at hr; omega
    subst hr0
    show Edge.oneRank.look 0 0 ≤ _
    unfold Edge.oneRank
    rw [Tape.look_tab, if_pos Nat.one_pos, Nat.choose_zero_right]

theorem plan_mix_len (j : Fin m) :
    ((Edge.plan B m f t hL).2.1.look j.val (Tape.empty _)).len = Edge.nKeys B := by
  simp only [Edge.plan, Tape.look_tab, j.isLt, ite_true, Tape.len_tab]

theorem mixKey_ok (j : Fin m) (c : Edge.Cache.T) (cap : ℕ) (hcap : boundaryCap B m f t 0 0 ≤ cap)
    (k : ℕ) (hk : k < Edge.nKeys B) :
    (mixKey.run h (((Edge.plan B m f t hL, j.val), c), k)).OK
      (Edge.mixFree B m f t (Edge.keyAt B k) j (c.2.look k (Tape.empty _)))
      (mixKeyWork m f t (Edge.keyAt B k)) cap := by
  set σ := Edge.keyAt B k with hσdef
  have hσ : σ ∈ S.keyList B := keyAt_mem B k hk
  let x : MixIn.T := ((Edge.plan B m f t hL, j.val), c)
  have hP0 : ((mixPlansP : Program MixIn _).run h x).OK
      ((Edge.plan B m f t hL).2.1.look j.val (Tape.empty _)) 13 cap := by
    have := get_ok (fst_ok (snd_ok (fst_ok (afst_ok (h := h) x cap)))) (snd_ok (afst_ok (h := h) x cap))
    exact this.mono (by norm_num) le_rfl
  have hPk : ((mixPlanK : Program (p MixIn w) _).run h (x, k)).OK (Edge.mixPlan B m f t σ j) 19 cap := by
    have := get_ok (up_ok (u := Ty.w) (x := (x, k)) hP0) (asnd_ok (h := h) (s := MixIn) (t := Ty.w) (x, k) cap)
    rw [Edge.plan_mix B m f t hL j k hk] at this
    exact this.mono (by norm_num) le_rfl
  have hC : ((cacheK : Program (p MixIn w) _).run h (x, k)).OK (c.2.look k (Tape.empty _)) 9 cap := by
    have := get_ok (snd_ok (snd_ok (afst_ok (h := h) (s := MixIn) (t := Ty.w) (x, k) cap)))
      (asnd_ok (h := h) (s := MixIn) (t := Ty.w) (x, k) cap)
    exact this.mono (by norm_num) le_rfl
  have hin := fork_ok (fst_ok hPk) (fork_ok (fst_ok (snd_ok hPk)) (fork_ok (snd_ok (snd_ok hPk)) hC))
  have hkc := key_cap0 B m f t σ hσ cap hcap
  have hex := FreeQueryMixingRAM.execute_ok (S.ell σ) (Vol S m f) ((2 * t).choose 0) ((2 * t).choose 0) cap
    (Edge.spectrum B σ) (Edge.edgeQueries B m f σ j) (c.2.look k (Tape.empty _))
    (edgeQueries_valid B m f t σ j)
    (by
      unfold FreeQueryMixingRAM.Enough
      rw [show (Edge.spectrum B σ).len = 2 ^ S.ell σ from Tape.len_tab _ _,
        show (Edge.edgeQueries B m f σ j).len = 1 from rfl, Nat.mul_comm (Vol S m f) (2 ^ S.ell σ)]
      rw [Nat.choose_zero_right] at hkc ⊢
      generalize Vol S m f = V at hkc ⊢
      generalize (2 : ℕ) ^ S.ell σ = E at hkc ⊢
      omega)
  have hrun := comp_ok hin (import_ok (h := h) hex)
  unfold mixKey
  refine hrun.mono ?_ le_rfl
  unfold mixKeyWork
  rw [show (Edge.spectrum B σ).len = 2 ^ S.ell σ from Tape.len_tab _ _,
    show (Edge.edgeQueries B m f σ j).len = 1 from rfl]
  generalize FreeQueryMixingRAM.Work (S.ell σ) (2 ^ S.ell σ) (Vol S m f) ((2 * t).choose 0) 1 = MW
  omega

theorem mix_ok (hf : 0 < f) (hm0 : 0 < m) (j : Fin m) (c : Edge.Cache.T) (hc : c.1.len = 2 ^ S.labelBits)
    (pr : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t 0 0 ≤ cap)
    (hcall : ∀ u ∈ edgeCalls (S := S) m f, AtWidth h u (pr u) cap) :
    (mix.run h ((Edge.plan B m f t hL, j.val), c)).OK (Edge.mixV B m f t hL h j c)
      (mixWork B m f t + price pr (edgeCalls (S := S) m f)) cap := by
  let x : MixIn.T := ((Edge.plan B m f t hL, j.val), c)
  have hCP : ((chargedPlanP : Program MixIn _).run h x).OK (Edge.chargedPrepared1 m f t hL j) 13 cap := by
    have := get_ok (snd_ok (snd_ok (fst_ok (afst_ok (h := h) x cap)))) (snd_ok (afst_ok (h := h) x cap))
    rw [Edge.plan_charged B m f t hL j] at this
    exact this.mono (by norm_num) le_rfl
  have hch := comp_ok (fork_ok hCP (fst_ok (asnd_ok (h := h) x cap)))
    (charged_edge_ok B m f t hL h hf hm0 j c.1 hc pr cap hcap hcall)
  have hP0 : ((mixPlansP : Program MixIn _).run h x).OK
      ((Edge.plan B m f t hL).2.1.look j.val (Tape.empty _)) 13 cap := by
    have := get_ok (fst_ok (snd_ok (fst_ok (afst_ok (h := h) x cap)))) (snd_ok (afst_ok (h := h) x cap))
    exact this.mono (by norm_num) le_rfl
  have hN : Edge.nKeys B ≤ cap := by
    have hc' := hcap
    unfold boundaryCap at hc'; dsimp only at hc'; unfold Edge.nKeys
    generalize (2 : ℕ) ^ S.labelBits = A at hc'
    generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc'
    omega
  have hn := len_ok hP0 (by rw [plan_mix_len]; exact hN)
  rw [plan_mix_len] at hn
  have hT := tab_ok' (h := h) (body := mixKey) (x := x)
    (v := fun k => Edge.mixFree B m f t (Edge.keyAt B k) j (c.2.look k (Tape.empty _)))
    (fun k => mixKeyWork m f t (Edge.keyAt B k)) hn hN
    (fun k hk => mixKey_ok B m f t hL h j c cap hcap k hk)
  have hall := fork_ok hch hT
  unfold mix
  refine hall.mono ?_ le_rfl
  have e1 : ∑ k ∈ range (Edge.nKeys B), (mixKeyWork m f t (Edge.keyAt B k) + 3) =
      ((S.keyList B).map fun σ => mixKeyWork m f t σ).sum + 3 * Edge.nKeys B := by
    rw [Finset.sum_add_distrib, sum_keys B (fun σ => mixKeyWork m f t σ)]
    simp [Nat.mul_comm]
  rw [e1]
  unfold mixWork
  generalize ((S.keyList B).map fun σ => mixKeyWork m f t σ).sum = SW
  generalize chargedEdgeWork (S := S) m f t = CW
  generalize price pr (edgeCalls (S := S) m f) = CP
  omega

/-! ## add -/

abbrev AddIn := p Edge.Acc Edge.Acc

def addKey : Program (p AddIn w) (Bank .left) :=
  (Code.fork (.atom .cone) (Code.fork (getP (sndP (fstP (.atom .fst))) (.atom .snd))
    (getP (sndP (sndP (.atom .fst))) (.atom .snd)))).comp
    (.importClosed (MiddleGradeInjectionRAM.inject .left))

/-- **add**: `(u, v) ↦ addV u v`. -/
def add : Program AddIn Edge.Acc :=
  .fork ((Code.fork (.atom .cone) (Code.fork (fstP (.atom .fst)) (fstP (.atom .snd)))).comp
      (.importClosed (MiddleGradeInjectionRAM.inject .left)))
    (.tab (lenP (sndP (.atom .fst))) addKey)

/-- One key's injection. -/
def addKeyWork (σ : S.Key) : ℕ :=
  150 * (2 ^ S.ell σ + 1) * ((2 * t).choose 0 + 1) * (Vol S m f + 1) + 100

/-- **Ordinary work of `add`** (closed). -/
def addWork : ℕ :=
  150 * (2 ^ S.labelBits + 1) * ((2 * t).choose 0 + 1) * (Vol S m f + 1) +
    ((S.keyList B).map fun σ => addKeyWork m f t σ).sum + 4 * Edge.nKeys B + 100

theorem add_ok (u v : Edge.Acc.T) (hu : Edge.AccShape B m f t u) (cap : ℕ)
    (hcap : boundaryCap B m f t 0 0 ≤ cap) :
    (add.run h (u, v)).OK (Edge.addV u v) (addWork B m f t) cap := by
  let x : AddIn.T := (u, v)
  have hc := hcap
  unfold boundaryCap at hc; dsimp only at hc
  have h1 := MiddleGradeInjectionRAM.inject_ok .left 1 u.1 v.1 (2 ^ S.labelBits) ((2 * t).choose 0)
    (Vol S m f) cap hu.1 (by
      unfold Vol
      generalize (2 : ℕ) ^ S.labelBits = A at hc ⊢
      generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc ⊢
      omega)
  have hrow := comp_ok (fork_ok (acone_ok (h := h) x cap) (fork_ok (fst_ok (afst_ok (h := h) x cap))
    (fst_ok (asnd_ok (h := h) x cap)))) (import_ok (h := h) h1)
  have hN : u.2.len ≤ cap := by
    rw [hu.2.1]; unfold Edge.nKeys
    generalize (2 : ℕ) ^ S.labelBits = A at hc
    generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc
    omega
  have hn := len_ok (snd_ok (afst_ok (h := h) x cap)) hN
  have hT := tab_ok' (h := h) (body := addKey) (x := x)
    (v := fun k => MiddleGradeInjectionRAM.addBank 1 (u.2.look k (Tape.empty _)) (v.2.look k (Tape.empty _)))
    (fun k => addKeyWork m f t (Edge.keyAt B k) - 4) hn hN (by
      intro k hk
      rw [hu.2.1] at hk
      have hσ := keyAt_mem B k hk
      have hkc := key_cap0 B m f t _ hσ cap hcap
      have hi := MiddleGradeInjectionRAM.inject_ok .left 1 (u.2.look k (Tape.empty _)) (v.2.look k (Tape.empty _))
        (2 ^ S.ell (Edge.keyAt B k)) ((2 * t).choose 0) (Vol S m f) cap (hu.2.2 k hk) (by
          generalize Vol S m f = V at hkc ⊢
          generalize (2 : ℕ) ^ S.ell (Edge.keyAt B k) = E at hkc ⊢
          omega)
      let y : (p AddIn w).T := (x, k)
      have hgu := get_ok (snd_ok (fst_ok (afst_ok (h := h) y cap))) (asnd_ok (h := h) y cap)
      have hgv := get_ok (snd_ok (snd_ok (afst_ok (h := h) y cap))) (asnd_ok (h := h) y cap)
      have hk' := comp_ok (fork_ok (acone_ok (h := h) y cap) (fork_ok hgu hgv)) (import_ok (h := h) hi)
      unfold addKey
      refine hk'.mono ?_ le_rfl
      unfold addKeyWork
      generalize 150 * (2 ^ S.ell (Edge.keyAt B k) + 1) * ((2 * t).choose 0 + 1) * (Vol S m f + 1) = Q
      omega)
  have hall := fork_ok hrow hT
  unfold add
  refine hall.mono ?_ le_rfl
  rw [hu.2.1]
  have e1 : ∑ k ∈ range (Edge.nKeys B), (addKeyWork m f t (Edge.keyAt B k) - 4 + 3) ≤
      ((S.keyList B).map fun σ => addKeyWork m f t σ).sum := by
    rw [← sum_keys B (fun σ => addKeyWork m f t σ)]
    exact Finset.sum_le_sum fun k _ => by unfold addKeyWork; omega
  unfold addWork
  generalize ((S.keyList B).map fun σ => addKeyWork m f t σ).sum = SW at e1 ⊢
  generalize ∑ k ∈ range (Edge.nKeys B), (addKeyWork m f t (Edge.keyAt B k) - 4 + 3) = SK at e1 ⊢
  generalize 150 * (2 ^ S.labelBits + 1) * ((2 * t).choose 0 + 1) * (Vol S m f + 1) = Q
  omega

end
end Cube.EdgeRAM


