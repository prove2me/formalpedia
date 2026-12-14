-- Prove2me | Definitions.hex_af.hex_b1.Def_DSubmissionCubeEdgeRAMContracts
-- name    : DSubmissionCubeEdgeRAMContracts
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:09:02.918923+00:00
-- url     : https://prove2.me/theorems/afb129b7-d688-582b-bade-5ebde74b9cb4
-- title:
--   D module Submission.Cube.EdgeRAMContracts
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_e7.hex_2c.Def_DSubmissionCubeEdgeRAMFin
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

/-! # Stage contracts of one cube edge, in the form the event loop consumes

The four stage programs `prep`, `mix`, `add`, `fin` (`Cube.EdgeRAM`) run on the edge plan
`Cube.Edge.plan B m f t hL` with the value functions (`Pl.T → …`, the plan argument is the
edge plan and otherwise ignored)
* `prepF _ U = prepV U`, `mixF _ j c = mixN j c` (`= mixV ⟨j, _⟩ c` for `j < m`),
  `addF = addV`, `finF _ row u = finV row u`,

and are OK with `work = ordinary + price pr calls`:
* `prep`: `prepWork + price pr srcCalls`, for every row-shaped `U`;
* `mix`: `mixWork + price pr edgeCalls`, for every `j < m` and every cache whose row has
  `2^labelBits` labels (true of `prepV U`, `cache_len`);
* `add`: `addWork` (closed), for every first accumulator of `AccShape`;
* `fin`: `finWork + price pr dstCalls`, for every row-shaped row and `AccShape` accumulator.

Hypotheses (`EdgeSetup`): `0 < f`, `2t = m + 1`, `0 < m`, the word cap
`edgeCap = boundaryCap B m f t 0 0 ≤ cap`, and the callback contract `AtWidth h u (pr u) cap`
on every width of `allCalls = srcCalls ++ edgeCalls ++ dstCalls ++ sentinelCallbacks B f`
(the sentinels, as in `Multiscale.Shape.boundaryCallbacks`, quote width `0`, the charged
width and both endpoint widths of every key once; they are needed only by the value side).

From the same hypotheses: every fact `Cube.Edge.edge_rows` and `Cube.Edge.finish_add`
take (`tree_widths_of`, `endpoint_widths_of`, `charged_width_of`, `key_caps_of`,
`charged_run_of`), and their conclusions (`edge_rows_of`, `finish_add_of`). -/

namespace Cube.EdgeRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Bank Data Rectangular)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open AdaptiveDFT.PreparedRectangleInvoice (price)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
open Multiscale Multiscale.Shape
noncomputable section

variable {S : Shape} (B : S.Banks) (m f t : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

/-! ## Shapes, caps, callbacks -/

/-- A row bank: `2^labelBits` labels, one grade row, `V` coordinates. -/
def RowShape (S : Shape) (m f t : ℕ) (U : Data) : Prop :=
  Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (Vol S m f) U

/-- The word cap of the edge stages. -/
def edgeCap : ℕ := boundaryCap B m f t 0 0

/-- Every callback width the stages and the value proofs quote. -/
def allCalls : List ℕ :=
  srcCalls B m f t ++ edgeCalls (S := S) m f ++ dstCalls B m f t ++ sentinelCallbacks B f

/-- The hypotheses of the stage contracts. -/
structure EdgeSetup (pr : ℕ → ℕ) (cap : ℕ) : Prop where
  f_pos : 0 < f
  half : 2 * t = m + 1
  m_pos : 0 < m
  cap_le : edgeCap B m f t ≤ cap
  calls : ∀ u ∈ allCalls B m f t, AtWidth h u (pr u) cap

theorem cache_len (U : Data) (hU : RowShape S m f t U) :
    (Edge.prepV B m f t hL h U).1.len = 2 ^ S.labelBits := hU.1

theorem cache_row (U : Data) : (Edge.prepV B m f t hL h U).1 = U := rfl

section Setup
variable {B m f t h} {pr : ℕ → ℕ} {cap : ℕ} (hE : EdgeSetup B m f t h pr cap)
include hE

theorem EdgeSetup.src : ∀ u ∈ srcCalls B m f t, AtWidth h u (pr u) cap := fun u hu =>
  hE.calls u (by unfold allCalls; simp [hu])

theorem EdgeSetup.edge : ∀ u ∈ edgeCalls (S := S) m f, AtWidth h u (pr u) cap := fun u hu =>
  hE.calls u (by unfold allCalls; simp [hu])

theorem EdgeSetup.dst : ∀ u ∈ dstCalls B m f t, AtWidth h u (pr u) cap := fun u hu =>
  hE.calls u (by unfold allCalls; simp [hu])

theorem EdgeSetup.sentinel : ∀ u ∈ sentinelCallbacks B f, AtWidth h u (pr u) cap := fun u hu =>
  hE.calls u (by unfold allCalls; simp [hu])

end Setup

/-! ## The stage contracts -/

/-- The value functions in the event-loop form. -/
def prepF : Edge.Plan.T → Data → Edge.Cache.T := fun _ U => Edge.prepV B m f t hL h U
def mixF : Edge.Plan.T → ℕ → Edge.Cache.T → Edge.Acc.T := fun _ j c => mixN B m f t hL h j c
def addF : Edge.Acc.T → Edge.Acc.T → Edge.Acc.T := Edge.addV
def finF : Edge.Plan.T → Data → Edge.Acc.T → Data := fun _ row u => Edge.finV B m f t hL h row u

variable {B m f t h} {pr : ℕ → ℕ} {cap : ℕ}

theorem prep_contract (hE : EdgeSetup B m f t h pr cap) :
    ∀ U, RowShape S m f t U →
      (prep.run h (Edge.plan B m f t hL, U)).OK (prepF B m f t hL h (Edge.plan B m f t hL) U)
        (prepWork B m f t + price pr (srcCalls B m f t)) cap := fun U hU =>
  prep_ok B m f t hL h hE.f_pos hE.half hE.m_pos U hU pr cap hE.cap_le hE.src

theorem mix_contract (hE : EdgeSetup B m f t h pr cap) :
    ∀ j < m, ∀ c : Edge.Cache.T, c.1.len = 2 ^ S.labelBits →
      (mix.run h ((Edge.plan B m f t hL, j), c)).OK (mixF B m f t hL h (Edge.plan B m f t hL) j c)
        (mixWork B m f t + price pr (edgeCalls (S := S) m f)) cap := by
  intro j hj c hc
  have := mix_ok B m f t hL h hE.f_pos hE.m_pos ⟨j, hj⟩ c hc pr cap hE.cap_le hE.edge
  unfold mixF
  rw [mixN_eq B m f t hL h ⟨j, hj⟩ c]
  exact this

theorem add_contract (hE : EdgeSetup B m f t h pr cap) :
    ∀ u v : Edge.Acc.T, Edge.AccShape B m f t u →
      (add.run h (u, v)).OK (addF u v) (addWork B m f t) cap := fun u v hu =>
  add_ok B m f t h u v hu cap hE.cap_le

theorem fin_contract (hE : EdgeSetup B m f t h pr cap) :
    ∀ row (u : Edge.Acc.T), RowShape S m f t row → Edge.AccShape B m f t u →
      (fin.run h (Edge.plan B m f t hL, (row, u))).OK (finF B m f t hL h (Edge.plan B m f t hL) row u)
        (finWork B m f t + price pr (dstCalls B m f t)) cap := fun row u hrow hu =>
  fin_ok B m f t hL h hE.f_pos hE.half hE.m_pos row hrow u hu pr cap hE.cap_le hE.dst

/-- The stages keep the shapes the contracts ask for. -/
theorem stage_shapes (_hE : EdgeSetup B m f t h pr cap) :
    (∀ U, RowShape S m f t U → (prepF B m f t hL h (Edge.plan B m f t hL) U).1.len = 2 ^ S.labelBits) ∧
    (∀ j < m, ∀ c, Edge.AccShape B m f t (mixF B m f t hL h (Edge.plan B m f t hL) j c)) ∧
    (∀ u v, Edge.AccShape B m f t u → Edge.AccShape B m f t (addF u v)) ∧
    (∀ row u, RowShape S m f t row → RowShape S m f t (finF B m f t hL h (Edge.plan B m f t hL) row u)) := by
  refine ⟨fun U hU => hU.1, fun j hj c => ?_, fun u v hu => Edge.addV_shape B m f t u v hu,
    fun row u hrow => Edge.finV_rect B m f t hL h row hrow u⟩
  unfold mixF
  rw [mixN_eq B m f t hL h ⟨j, hj⟩ c]
  exact Edge.mixV_shape B m f t hL h ⟨j, hj⟩ c

/-! ## The value-side hypotheses of `edge_rows` -/

variable (B m f) in
/-- The tree tariff of `Multiscale.Shape.tree_widths_all`. -/
def treePrice (pr : ℕ → ℕ) : ℕ → ℕ → ℕ := fun n e =>
  pr (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt
    (if n < S.d then S.ingressLevel B m n else S.egressLevel B m (n - S.d)) e)).card)

variable (B f) in
/-- One price that bounds every endpoint and the charged contract. -/
def sentinelPrice (pr : ℕ → ℕ) : ℕ := price pr (sentinelCallbacks B f)

theorem tree_widths_of (hE : EdgeSetup B m f t h pr cap) :
    TreeWidths B m f h (treePrice B m f pr) cap := by
  have h0 : AtWidth h 0 (pr 0) cap := hE.sentinel 0 (by simp [sentinelCallbacks])
  have key : ∀ (R : ℕ) (D : Tape TreeBundleRAM.Descriptor.T) (e : ℕ), 0 < R → e < D.len →
      (∀ u ∈ treeCallbacks f R D, AtWidth h u (pr u) cap) →
      AtWidth h (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card)
        (pr (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card)) cap := by
    intro R D e hR he hD
    rcases Nat.eq_zero_or_pos (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card) with hu | hu
    · rw [hu]; exact h0
    · apply hD
      unfold treeCallbacks
      refine List.mem_flatMap.mpr ⟨e, List.mem_range.mpr he, List.mem_replicate.mpr ⟨?_, rfl⟩⟩
      unfold LinearBundleRAM.childCount
      simp only [hu.ne', ↓reduceIte]
      exact Nat.mul_ne_zero hR.ne' (by positivity)
  have hR : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  constructor
  · intro n hn e he
    simp only [treePrice, hn, ↓reduceIte]
    exact key _ _ e hR he (fun u hu => hE.src u (List.mem_append_left _
      (List.mem_flatMap.2 ⟨n, List.mem_range.2 hn, hu⟩)))
  · intro n hn e he
    simp only [treePrice, show ¬ (S.d + n < S.d) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    refine key _ _ e hR he (fun u hu => hE.dst u (List.mem_append_right _
      (List.mem_flatMap.2 ⟨S.d - 1 - n, List.mem_range.2 (by omega), ?_⟩)))
    rw [show S.d - 1 - (S.d - 1 - n) = n by omega]
    exact hu

theorem endpoint_widths_of (hE : EdgeSetup B m f t h pr cap) :
    ∀ σ ∈ S.keyList B, AtWidth h (f * (2 * S.hsOf σ)) (sentinelPrice B f pr) cap ∧
      AtWidth h (f * (2 * S.hdOf σ)) (sentinelPrice B f pr) cap := by
  intro σ hσ
  have hs : f * (2 * S.hsOf σ) ∈ sentinelCallbacks B f := by
    simp only [sentinelCallbacks, List.mem_cons, List.mem_flatMap]
    exact Or.inr (Or.inr ⟨σ, hσ, by simp⟩)
  have hd : f * (2 * S.hdOf σ) ∈ sentinelCallbacks B f := by
    simp only [sentinelCallbacks, List.mem_cons, List.mem_flatMap]
    exact Or.inr (Or.inr ⟨σ, hσ, by simp⟩)
  exact ⟨atWidth_mono (hE.sentinel _ hs) (le_price hs), atWidth_mono (hE.sentinel _ hd) (le_price hd)⟩

theorem charged_width_of (hE : EdgeSetup B m f t h pr cap) :
    AtWidth h (f * (2 * (S.auxDim + 1))) (sentinelPrice B f pr) cap := by
  have hc : f * (2 * (S.auxDim + 1)) ∈ sentinelCallbacks B f := by simp [sentinelCallbacks]
  exact atWidth_mono (hE.sentinel _ hc) (le_price hc)

theorem key_caps_of (hE : EdgeSetup B m f t h pr cap) :
    ∀ σ ∈ S.keyList B, 2 ^ S.ell σ + 2 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) +
      2 ^ (f * (2 * (m + S.auxDim))) * 2 ^ S.ell σ + (2 * t).choose 0 + S.ell σ + 5 ≤ cap := by
  intro σ hσ
  have := key_cap0 B m f t σ hσ cap hE.cap_le
  unfold Vol at this
  rw [Nat.mul_comm (2 ^ (f * (2 * (m + S.auxDim)))) (2 ^ S.ell σ)]
  generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at this ⊢
  generalize (2 : ℕ) ^ S.ell σ = E at this ⊢
  omega

theorem charged_run_of (hE : EdgeSetup B m f t h pr cap) (j : Fin m) (U : Data) :
    Edge.ChargedRun1 t hL h (f := f) j U :=
  charged_run1 B m f t hL h hE.f_pos hE.m_pos j U pr cap hE.cap_le hE.edge

/-- **`edge_rows` from the stage hypotheses.** -/
theorem edge_rows_of (hE : EdgeSetup B m f t h pr cap) (hlab : LabelFacts S)
    (hcov : ∀ v w : S.Label, Odd (S.diff v w).card → B.Covered v w)
    (U row0 : Data) (hU : RowShape S m f t U) (hrow : RowShape S m f t row0)
    (j : Fin m) (l : ℕ) (hl : l < 2 ^ S.labelBits) :
    (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) =>
      cell (Edge.finV B m f t hL h row0 (Edge.mixV B m f t hL h j (Edge.prepV B m f t hL h U))) l 0 x.val) =
      (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell row0 l 0 x.val) +
        Cube.Design.cubeQuery S.auxDim f hE.half j •
          (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell U l 0 x.val) :=
  Edge.edge_rows B m f t hL h hlab hE.f_pos hE.half hE.m_pos hcov U row0 hU hrow (treePrice B m f pr) cap
    (tree_widths_of hE) (sentinelPrice B f pr) (endpoint_widths_of hE) (key_caps_of hE)
    (charged_width_of hE) j (charged_run_of hL hE j U) l hl

/-- **`finish_add` from the stage hypotheses.** -/
theorem finish_add_of (hE : EdgeSetup B m f t h pr cap) (hlab : LabelFacts S)
    (u v : Edge.Acc.T) (hu : Edge.AccShape B m f t u) (hv : Edge.AccShape B m f t v)
    (l : ℕ) (hl : l < 2 ^ S.labelBits) :
    (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell (Edge.finishV B m f t hL h (Edge.addV u v)) l 0 x.val) =
      (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell (Edge.finishV B m f t hL h u) l 0 x.val) +
        (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell (Edge.finishV B m f t hL h v) l 0 x.val) :=
  Edge.finish_add B m f t hL h hlab hE.f_pos (by have := hE.m_pos; omega) (treePrice B m f pr) cap
    (tree_widths_of hE) (sentinelPrice B f pr) (fun σ hσ => (endpoint_widths_of hE σ hσ).2) u v hu hv l hl

/-- The finished row is the old row plus the destination side (no hypotheses beyond the
row shape). -/
theorem finF_rows (row0 : Data) (hrow : RowShape S m f t row0) (u : Edge.Acc.T) (l : ℕ)
    (hl : l < 2 ^ S.labelBits) :
    (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell (finF B m f t hL h (Edge.plan B m f t hL) row0 u) l 0 x.val) =
      (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell row0 l 0 x.val) +
        (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) => cell (Edge.finishV B m f t hL h u) l 0 x.val) :=
  Edge.finV_rows B m f t hL h row0 hrow u l hl

end
end Cube.EdgeRAM


